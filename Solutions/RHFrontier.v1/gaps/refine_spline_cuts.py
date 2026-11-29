#!/usr/bin/env python3
"""Continuous-sign cutting-plane proposals, followed by an independent certifier.

All root finding, gradients, LP results and convergence estimates here are
UNVERIFIED NATIVE SCOUTS. No result is installed in Lean or called source-first
PV. The separate exact-root/Arb checker decides the continuum comparison.
"""
from __future__ import annotations
import argparse
import ast
from fractions import Fraction
import hashlib
import json
from math import comb, factorial
from pathlib import Path
import re
import time
import numpy as np
import scipy
from scipy.optimize import linprog, minimize


def need(c, text):
    if not c:
        raise ValueError(text)


def main():
    p = argparse.ArgumentParser(allow_abbrev=False)
    p.add_argument('--source', type=Path, required=True)
    p.add_argument('--seed', type=Path, required=True)
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--iterations', type=int, default=600)
    p.add_argument('--trust', type=float, default=0.1)
    p.add_argument('--bfgs-first', action='store_true')
    a = p.parse_args()
    need(not a.out.exists(), 'Fresh scout directory required')
    a.out.mkdir(parents=True)
    data = json.loads(a.seed.read_text())
    order = int(data['parameters']['order'])
    mesh = int(data['parameters']['mesh'])
    degree = len(data['normalized_integer_coefficients']) - 1
    need(order == 8 and mesh == 14 and degree == 47, 'Locked B8 geometry required')
    original = ast.literal_eval(re.search(r'def coefficients : List ℤ :=\s*(\[[^]]+\])',
                                         a.source.read_text())[1])
    base = np.asarray(original, dtype=float) / 1e9
    seed = np.asarray(data['normalized_integer_coefficients'], dtype=float) / data['coefficient_scale']
    nb = degree + 1
    half = order // 2
    edge = degree + half
    # Each matrix row is a polynomial coefficient in one exact unit cell;
    # combinatorics are integral, with conversion to binary64 only at the end.
    cells = []
    for index in range(mesh, edge):
        coeff = [[Fraction(0) for _ in range(nb)] for _ in range(order)]
        for j in range(index - half + 1, index + half + 1):
            if abs(j) > degree:
                continue
            for k in range(index - j + half + 1):
                for i in range(order):
                    coeff[i][abs(j)] += Fraction((-1)**k * comb(order, k) * comb(order-1, i)
                        * (index-j+half-k)**(order-1-i), factorial(order-1))
        cells.append(np.asarray(coeff, dtype=float))
    f0 = np.asarray([1] + [2] * degree) / mesh
    weights = np.asarray([float(Fraction(sum((-1)**k * comb(order,k)
        * max(j+half-k,0)**(order-1) for k in range(order+1)), factorial(order-1)))
        for j in range(half)])

    def trig_integral(k, left, right):
        return right-left if k == 0 else (np.sin(k*right)-np.sin(k*left))/k

    def continuous(b):
        cheb = b.copy()
        cheb[1:] *= 2
        roots = np.polynomial.chebyshev.chebroots(cheb)
        roots = sorted(float(z.real) for z in roots if abs(z.imag) < 1e-7
                       and -1+1e-12 < z.real < 1-1e-12)
        angles = sorted([0.0, np.pi] + [float(np.arccos(z)) for z in roots])
        gM = np.zeros(nb)
        for lo, hi in zip(angles, angles[1:]):
            if hi-lo < 1e-10:
                continue
            sign = np.sign(np.polynomial.chebyshev.chebval(np.cos((lo+hi)/2), cheb))
            for j in range(nb):
                integral = weights[0]*trig_integral(j,lo,hi)
                for k in range(1,half):
                    integral += weights[k]*(trig_integral(j+k,lo,hi)+trig_integral(j-k,lo,hi))
                gM[j] += sign*(1 if j == 0 else 2)*integral/np.pi
        gT = np.zeros(nb)
        tail_roots = 0
        for matrix in cells:
            poly = matrix @ b
            trimmed = np.trim_zeros(poly, 'b')
            if len(trimmed) <= 1:
                roots = []
            else:
                roots = sorted(float(z.real) for z in np.polynomial.polynomial.polyroots(trimmed)
                    if abs(z.imag) < 1e-7 and 1e-10 < z.real < 1-1e-10)
            cuts = [0.0]
            for root in roots:
                if root-cuts[-1] > 1e-8:
                    cuts.append(root)
            cuts.append(1.0)
            tail_roots += len(cuts)-2
            for lo,hi in zip(cuts,cuts[1:]):
                if np.polynomial.polynomial.polyval((lo+hi)/2,poly) > 0:
                    primitive = np.asarray([(hi**(i+1)-lo**(i+1))/(i+1)
                                            for i in range(order)])
                    gT += 2/mesh*(primitive @ matrix)
        M,T = float(gM @ b),float(gT @ b)
        D = float(f0 @ b)-4*T
        need(M > 0 and D > 0, 'Native candidate has no positive denominator')
        return M/D, gM, gT, {'M':M,'T':T,'F0':float(f0@b),'D':D,
                            'Fourier_real_roots':len(angles)-2,'wing_real_roots':tail_roots}

    start = time.monotonic()
    history = []
    best = seed.copy()
    bestvalue = continuous(best)[0]
    # Optional local continuous root-gradient search supplies an additional cut;
    # it remains an unverified proposal just like the LP itself.
    bfgs = None
    if a.bfgs_first:
        def fun(x):
            b = np.r_[1.0,x]
            v,gM,gT,r = continuous(b)
            grad = (gM*r['D']-r['M']*(f0-4*gT))/r['D']**2
            return v,grad[1:]
        result = minimize(fun, seed[1:]/seed[0], jac=True, method='BFGS',
                          options={'gtol':1e-12,'maxiter':1000})
        candidate = np.r_[1.0,result.x]
        value = continuous(candidate)[0]
        bfgs = {'message':str(result.message),'success':bool(result.success),
                'native_ratio':value,'iterations':int(result.nit)}
        if value < bestvalue:
            best,bestvalue = candidate,value
    # b, M, T, |b|, |forward differences|, |second differences|.
    mvar,tvar = nb,nb+1
    avar,dvar,ddvar = nb+2,2*nb+2,3*nb+2
    dim = 4*nb+3
    rows,rhs = [],[]
    def add(parts, bound=0):
        row = np.zeros(dim)
        for index,value in parts.items():
            row[index] += value
        rows.append(row);rhs.append(bound)
    for j in range(nb):
        for sign in [-1,1]:
            add({j:sign,avar+j:-1})
            parts={j:sign};parts[0]=parts.get(0,0)-1;add(parts)
            parts={j:sign};parts[0]=parts.get(0,0)-sign*base[j]-a.trust;add(parts)
    difference = np.zeros((nb,nb)); second=np.zeros((nb+1,nb))
    for j in range(nb):
        difference[j,j]=-1
        if j+1<nb:difference[j,j+1]=1
    second[0,:2]=[-2,2]
    for j in range(1,nb):
        second[j,j-1]=1;second[j,j]=-2
        if j+1<nb:second[j,j+1]=1
    second[nb,nb-1]=1
    for matrix,offset in [(difference,dvar),(second,ddvar)]:
        for j,line in enumerate(matrix):
            for sign in [-1,1]:
                add(dict([(k,sign*line[k]) for k in np.flatnonzero(line)]+[(offset+j,-1)]))
    for offset,coefficients,cap in [(avar,np.r_[1, np.full(nb-1,2)]/mesh,1.6),
        (dvar,np.full(nb,2),3),(ddvar,np.r_[mesh,np.full(nb,2*mesh)],7)]:
        add(dict([(offset+j,v) for j,v in enumerate(coefficients)]+[(0,-cap)]))
    def add_cuts(b):
        value,gM,gT,r = continuous(b)
        add(dict([(j,float(v)) for j,v in enumerate(gM)]+[(mvar,-1)]))
        add(dict([(j,float(v)) for j,v in enumerate(gT)]+[(tvar,-1)]))
        return value,r
    add_cuts(base);add_cuts(seed);add_cuts(best)
    normalization=np.zeros((1,dim));normalization[0,:nb]=f0;normalization[0,tvar]=-4
    objective=np.zeros(dim);objective[mvar]=1
    bounds=[(None,None)]*nb+[(0,None)]*(dim-nb);bounds[0]=(1e-9,None)
    stopped='iteration_limit'
    for iteration in range(a.iterations):
        result=linprog(objective,A_ub=np.asarray(rows),b_ub=np.asarray(rhs),
            A_eq=normalization,b_eq=[1],bounds=bounds,method='highs',options={
                'dual_feasibility_tolerance':1e-10,'primal_feasibility_tolerance':1e-10})
        need(result.success,'Native LP failure: '+result.message)
        candidate=result.x[:nb]
        value,stats=add_cuts(candidate)
        if value < bestvalue:
            best,bestvalue=candidate.copy(),value
        native_gap=value-float(result.fun)
        history.append({'iteration':iteration,'native_ratio':value,'native_LP_objective':float(result.fun),
                        'native_gap_not_a_certified_bound':native_gap,'best_native_ratio':bestvalue,
                        'statistics':stats})
        if iteration%20==0:print(json.dumps(history[-1]),flush=True)
        if native_gap < 2e-11:
            stopped='native_gap_tolerance_not_optimality';break
    scale=10**12
    integer=np.rint(best/best[0]*scale).astype(np.int64)
    record={'status':'NATIVE_CONTINUOUS_SIGN_CUT_PROPOSAL_ONLY_NOT_VERIFIED_NOT_PV',
        'success':True,'parameters':{'order':order,'mesh':mesh,'degree':degree,
            'iterations':a.iterations,'trust':a.trust,'mass_cap':1.6,'variation_cap':3,'second_cap':7},
        'native_objective':bestvalue,'normalized_integer_coefficients':integer.tolist(),
        'coefficient_scale':scale,'raw_coefficients':best.tolist(),'stopped':stopped,'bfgs':bfgs,
        'native_rounded_statistics':continuous(integer/scale)[3],
        'seconds':time.monotonic()-start,'history':history,
        'program_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'source_sha256':hashlib.sha256(a.source.read_bytes()).hexdigest(),
        'seed_sha256':hashlib.sha256(a.seed.read_bytes()).hexdigest(),
        'versions':{'numpy':np.__version__,'scipy':scipy.__version__}}
    (a.out/'CANDIDATE.json').write_text(json.dumps(record,indent=2)+'\n')
    print(json.dumps({k:v for k,v in record.items() if k not in
        ['raw_coefficients','normalized_integer_coefficients','history']},indent=2),flush=True)

if __name__=='__main__':
    main()
