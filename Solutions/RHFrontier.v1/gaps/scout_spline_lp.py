#!/usr/bin/env python3
"""Native proposal search in compact B-spline Fourier families.

Every quadrature, maximum and LP in this file is exploratory. No output is a
continuum certificate, Lean proof, source-first PV result or installed theorem.
The source family is the one in Malko, Zenodo 24545692, Section 2; the objective
is changed explicitly for population or finite explicit-formula workloads.
"""
from __future__ import annotations
import argparse
import ast
import hashlib
import json
from pathlib import Path
import re
import time
import numpy as np
import scipy
from scipy import sparse
from scipy.interpolate import BSpline
from scipy.optimize import linprog


def need(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument('--source', required=True, type=Path)
    parser.add_argument('--out', required=True, type=Path)
    parser.add_argument('--mode', choices=['uniform', 'population', 'finite'], required=True)
    parser.add_argument('--order', type=int, default=8)
    parser.add_argument('--mesh', type=int, default=14)
    parser.add_argument('--degree', type=int, default=47)
    parser.add_argument('--theta', type=int, default=4096)
    parser.add_argument('--tail-gauss', type=int, default=16)
    parser.add_argument('--amplitude-grid', type=int, default=2049)
    parser.add_argument('--alpha', type=float, default=1.0)
    parser.add_argument('--log-x', type=float, default=204.0)
    parser.add_argument('--c', type=float, default=0.8)
    parser.add_argument('--mass-cap', type=float, default=4.0)
    parser.add_argument('--variation-cap', type=float, default=20.0)
    parser.add_argument('--second-cap', type=float, default=100.0)
    parser.add_argument('--trust', type=float)
    args = parser.parse_args()
    need(not args.out.exists(), 'Fresh output required')
    need(args.order >= 2 and args.order % 2 == 0 and args.mesh > 0
         and args.degree >= args.mesh and args.theta > 2 * args.degree
         and args.tail_gauss > 0 and args.amplitude_grid >= 2,
         'Invalid finite spline search parameters')
    need(args.alpha >= 0 and args.log_x > 0 and args.c > 0,
         'Positive mathematical objective parameters required')
    raw = args.source.read_bytes()
    original = ast.literal_eval(re.search(
        r'def coefficients : List ℤ :=\s*(\[[^]]+\])', raw.decode())[1])
    need(len(original) == 48, 'Original Malko coefficient identity differs')
    baseline = np.zeros(args.degree + 1)
    baseline[:min(len(original), len(baseline))] = (
        np.asarray(original[:len(baseline)]) / 1e9)
    nb = args.degree + 1
    half_order = args.order // 2
    edge = args.degree + half_order
    spline = BSpline.basis_element(np.arange(args.order + 1) - half_order,
                                  extrapolate=False)

    def box(values):
        return np.nan_to_num(spline(values), nan=0.0)

    def window_matrix(values):
        values = np.asarray(values)[:, None]
        indices = np.arange(nb)[None, :]
        result = box(values - indices) + box(values + indices)
        result[:, 0] *= 0.5
        return sparse.csr_matrix(result)

    theta = (np.arange(args.theta) + 0.5) * np.pi / args.theta
    cosine = np.cos(theta[:, None] * np.arange(nb)[None, :])
    cosine[:, 1:] *= 2
    period = box(np.array([0.0]))[0] + 2 * sum(
        box(np.array([float(k)]))[0] * np.cos(k * theta)
        for k in range(1, half_order))
    need(np.all(period > 0), 'Numerical periodization weights not positive')
    gauss_x, gauss_w = np.polynomial.legendre.leggauss(args.tail_gauss)
    cells = np.arange(args.mesh, edge)
    tail_x = (cells[:, None] + (gauss_x[None, :] + 1) / 2).ravel()
    tail_weights = np.tile(gauss_w / args.mesh, len(cells))
    wing = window_matrix(tail_x)
    amplitude = window_matrix(np.linspace(0, edge, args.amplitude_grid))
    dimensions = {'b': nb, 'u': args.theta, 'v': len(tail_x), 'h': 1,
                  'a': nb, 'd': nb, 'dd': nb + 1}
    keys = list(dimensions)
    offsets = {}
    offset = 0
    for key, size in dimensions.items():
        offsets[key] = offset
        offset += size
    matrices, bounds = [], []

    def add(parts, rhs):
        row_count = len(rhs)
        matrices.append(sparse.hstack([
            sparse.csr_matrix(parts[key]) if key in parts else
            sparse.csr_matrix((row_count, dimensions[key])) for key in keys],
            format='csr'))
        bounds.extend(rhs)

    add({'b': cosine, 'u': -sparse.eye(args.theta)}, np.zeros(args.theta))
    add({'b': -cosine, 'u': -sparse.eye(args.theta)}, np.zeros(args.theta))
    add({'b': wing, 'v': -sparse.eye(len(tail_x))}, np.zeros(len(tail_x)))
    add({'b': amplitude, 'h': -np.ones((args.amplitude_grid, 1))},
        np.zeros(args.amplitude_grid))
    add({'b': -amplitude, 'h': -np.ones((args.amplitude_grid, 1))},
        np.zeros(args.amplitude_grid))
    identity = sparse.eye(nb)
    add({'b': identity, 'a': -identity}, np.zeros(nb))
    add({'b': -identity, 'a': -identity}, np.zeros(nb))
    difference = np.zeros((nb, nb))
    second = np.zeros((nb + 1, nb))
    for j in range(nb):
        difference[j, j] = -1
        if j + 1 < nb:
            difference[j, j + 1] = 1
    second[0, :2] = [-2, 2]
    for j in range(1, nb):
        second[j, j - 1] = 1
        second[j, j] = -2
        if j + 1 < nb:
            second[j, j + 1] = 1
    second[nb, nb - 1] = 1
    for matrix, key in [(difference, 'd'), (second, 'dd')]:
        add({'b': matrix, key: -sparse.eye(matrix.shape[0])},
            np.zeros(matrix.shape[0]))
        add({'b': -matrix, key: -sparse.eye(matrix.shape[0])},
            np.zeros(matrix.shape[0]))
    # b0 is the maximum absolute coefficient, so rescaling by b0 gives |W| <= 1.
    for sign in [1, -1]:
        matrix = sign * np.eye(nb)
        matrix[:, 0] -= 1
        add({'b': matrix}, np.zeros(nb))
    mass = np.full((1, nb), 2.0 / args.mesh)
    mass[0, 0] *= 0.5
    for key, row, cap in [
            ('a', mass, args.mass_cap),
            ('d', np.full((1, nb), 2.0), args.variation_cap),
            ('dd', np.array([[args.mesh] + [2 * args.mesh] * nb]), args.second_cap)]:
        bpart = np.zeros((1, nb))
        bpart[0, 0] = -cap
        add({'b': bpart, key: row}, [0.0])
    if args.trust is not None:
        need(args.trust > 0, 'Positive relative coefficient trust radius required')
        for sign in [1, -1]:
            matrix = sign * np.eye(nb)
            matrix[:, 0] -= sign * baseline + args.trust
            add({'b': matrix}, np.zeros(nb))
    normalization = np.zeros((1, offset))
    normalization[0, :nb] = np.array([1] + [2] * (nb - 1)) / args.mesh
    if args.mode != 'finite':
        normalization[0, offsets['v']:offsets['v'] + len(tail_x)] = -4 * tail_weights
    objective = np.zeros(offset)
    objective[offsets['u']:offsets['u'] + args.theta] = period / args.theta
    if args.mode == 'population':
        objective[offsets['h']] = 2 * args.alpha
    if args.mode == 'finite':
        objective[offsets['u']:offsets['u'] + args.theta] *= (
            args.log_x / 2 - np.log(args.c * args.log_x / 2))
        objective[offsets['v']:offsets['v'] + len(tail_x)] = (
            2 * args.c * args.log_x * tail_weights)
    variable_bounds = [(None, None)] * nb + [(0, None)] * (offset - nb)
    variable_bounds[0] = (1e-9, None)
    start = time.monotonic()
    result = linprog(objective, A_ub=sparse.vstack(matrices, format='csr'),
                     b_ub=np.asarray(bounds), A_eq=normalization, b_eq=[1.0],
                     bounds=variable_bounds, method='highs', options={
                         'dual_feasibility_tolerance': 1e-9,
                         'primal_feasibility_tolerance': 1e-9})
    record = {'status': 'NATIVE_LP_PROPOSAL_ONLY_NO_CONTINUUM_OR_PV_ACCEPTANCE',
              'success': bool(result.success), 'solver_message': result.message,
              'seconds': time.monotonic() - start, 'source_sha256': hashlib.sha256(raw).hexdigest(),
              'program_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'parameters': {key: str(value) if isinstance(value, Path) else value
                             for key, value in vars(args).items()},
              'versions': {'numpy': np.__version__, 'scipy': scipy.__version__},
              'variables': offset, 'inequality_rows': len(bounds)}
    if result.success:
        b = result.x[:nb]
        integer = np.rint(b / b[0] * 1e9).astype(np.int64)
        record.update(native_objective=float(result.fun),
                      raw_coefficients=b.tolist(), normalized_integer_coefficients=integer.tolist(),
                      coefficient_scale=10**9, iterations=int(result.nit),
                      native_H_aux=float(result.x[offsets['h']]),
                      objective_definition=('M/(F0-4T)' if args.mode == 'uniform' else
                          '(M+2*alpha*H)/(F0-4T)' if args.mode == 'population' else
                          '(L/2-log(cL/2))*M+2*c*L*T at F0=1'))
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(record, indent=2, allow_nan=False) + '\n')
    print(json.dumps({key: value for key, value in record.items()
                      if key not in ['raw_coefficients', 'normalized_integer_coefficients']}, indent=2))


if __name__ == '__main__':
    main()
