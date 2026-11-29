#!/usr/bin/env python3
"""Independent external exact-root/Arb spline candidate audit.

The Fourier periodization and primitive are the B-spline identities stated in
Malko, Zenodo 24545692, Section 2, with explicit even-order generalization.
This program is not Lean verification and is not source-first PV.
"""
from __future__ import annotations
import argparse
from fractions import Fraction as Q
import hashlib
import json
from math import comb, factorial
from pathlib import Path
import time
import sympy as sp
from flint import arb, fmpq, ctx


def need(condition, message):
    if not condition:
        raise ValueError(message)


def ball(value):
    value = Q(value)
    return arb(fmpq(value.numerator, value.denominator))


def rounded(value, places=24):
    scale = 10 ** places
    lower = int((value * scale).lower().floor().unique_fmpz())
    upper = int((value * scale).upper().ceil().unique_fmpz())
    return {'lower': str(Q(lower, scale)), 'upper': str(Q(upper, scale)),
            'Arb_enclosure': str(value)}


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument('--candidate', required=True, type=Path)
    parser.add_argument('--out', required=True, type=Path)
    args = parser.parse_args()
    need(not args.out.exists(), 'Fresh certificate output required')
    raw = args.candidate.read_bytes()
    proposal = json.loads(raw)
    data = proposal['normalized_integer_coefficients']
    scale = proposal['coefficient_scale']
    order = proposal['parameters']['order']
    mesh = proposal['parameters']['mesh']
    degree = len(data) - 1
    need(order >= 4 and order % 2 == 0 and mesh > 0 and scale > 0,
         'Supported even spline order/positive mesh required')
    ctx.prec = 320
    started = time.monotonic()
    half = order // 2
    edge = degree + half
    x = sp.Symbol('x')

    def b(index):
        return Q(data[abs(index)], scale) if abs(index) <= degree else Q(0)

    def spline_integer(index):
        return Q(sum((-1) ** k * comb(order, k)
                     * max(index + half - k, 0) ** (order - 1)
                     for k in range(order + 1)), factorial(order - 1))

    def cuts(poly, lower=0, upper=1):
        if poly.is_zero or poly.degree() <= 0:
            return [(Q(lower), Q(lower)), (Q(upper), Q(upper))]
        intervals = poly.intervals(eps=sp.Rational(1, 10 ** 45), inf=lower, sup=upper)
        result = [(Q(lower), Q(lower))]
        for (left, right), multiplicity in intervals:
            if left == right and left in (lower, upper):
                continue
            need(lower < left <= right < upper and result[-1][1] < left,
                 'Root intervals not disjoint/interior')
            result.append((Q(left), Q(right)))
        result.append((Q(upper), Q(upper)))
        return result

    def enclosure(pair):
        return ball(pair[0]).union(ball(pair[1]))

    def at(poly, value):
        total = arb(0)
        for coefficient in poly.all_coeffs():
            total = total * value + ball(coefficient)
        return total

    def cell(index):
        coefficients = [sum(
            b(j) * (-1) ** k * comb(order, k) * comb(order - 1, i)
            * (index - j + half - k) ** (order - 1 - i)
            for j in range(index - half + 1, index + half + 1)
            for k in range(index - j + half + 1)) / factorial(order - 1)
            for i in range(order)]
        return sp.Poly.from_list(coefficients[::-1], x, domain=sp.QQ)

    def integrate_piece(poly, positive_only=False):
        if poly.is_zero:
            return arb(0)
        barriers = cuts(poly)
        primitive = poly.integrate()
        total = arb(0)
        for left, right in zip(barriers, barriers[1:]):
            sign = int(sp.sign(poly.eval((left[1] + right[0]) / 2)))
            need(sign != 0, 'Unresolved polynomial sign')
            if not positive_only or sign > 0:
                value = at(primitive, enclosure(right)) - at(primitive, enclosure(left))
                total += value if positive_only else sign * value
        return total

    pi = arb.pi()
    P = sp.Poly(b(0) + 2 * sum(b(j) * sp.chebyshevt(j, x)
                                for j in range(1, degree + 1)), x)
    barriers = cuts(P, -1, 1)
    a = [sum(spline_integer(h) * b(j - h) for h in range(1 - half, half))
         for j in range(degree + half)]

    def primitive(pair):
        angle = enclosure(pair).acos()
        return (ball(a[0]) * angle + 2 * sum(
            ball(a[k] / k) * (k * angle).sin() for k in range(1, len(a)))) / pi

    values = [primitive(pair) for pair in barriers]
    M = arb(0)
    for index, (left, right) in enumerate(zip(barriers, barriers[1:])):
        sign = int(sp.sign(P.eval((left[1] + right[0]) / 2)))
        need(sign != 0, 'Unresolved trigonometric-polynomial sign')
        M += sign * (values[index] - values[index + 1])
    T = arb(0)
    mass = arb(0)
    variation = arb(0)
    second_variation = arb(0)
    half_rise = arb(0)
    amplitude_values = [arb(0)]
    polynomials = [cell(index) for index in range(edge)]
    for index, poly in enumerate(polynomials):
        mass += 2 * integrate_piece(poly) / mesh
        variation += 2 * integrate_piece(poly.diff())
        second_variation += 2 * mesh * integrate_piece(poly.diff((x, 2)))
        if index >= mesh:
            T += 2 * integrate_piece(poly, True) / mesh
            half_rise += integrate_piece(poly.diff(), True)
        for pair in cuts(poly.diff()):
            amplitude_values.append(abs(at(poly, enclosure(pair))))
    # The maximum of interval upper endpoints is rounded then checked against
    # EVERY critical-value ball, so float conversion never establishes a bound.
    guess = max(float(value.upper()) for value in amplitude_values)
    h_upper = Q(int(guess * 10 ** 18) + 4, 10 ** 18)
    while not all(value <= ball(h_upper) for value in amplitude_values):
        h_upper += Q(1, 10 ** 18)
    h_lower = max(Q(rounded(value)['lower']) for value in amplitude_values)
    H = ball(h_lower).union(ball(h_upper))
    F0 = sum(b(j) for j in range(-degree, degree + 1)) / mesh
    W0 = sum(b(j) * spline_integer(j) for j in range(1 - half, half))
    W1 = Q(polynomials[mesh].eval(0))
    wing_height = ball(max(W1, Q(0))) + half_rise
    uniform_m2 = Q(order, 12)
    uniform_m4 = Q(order, 80) + Q(order * (order - 1), 48)
    uniform_m6 = (Q(order, 448) + Q(order * (order - 1), 64)
                  + Q(5 * order * (order - 1) * (order - 2), 576))
    signed_m2 = sum(b(j) * (j ** 2 + uniform_m2)
                    for j in range(-degree, degree + 1)) / mesh ** 3
    signed_m4 = sum(b(j) * (j ** 4 + 6 * j ** 2 * uniform_m2 + uniform_m4)
                    for j in range(-degree, degree + 1)) / mesh ** 5
    absolute_m6 = sum(abs(b(j)) * (j ** 6 + 15 * j ** 4 * uniform_m2
                         + 15 * j ** 2 * uniform_m4 + uniform_m6)
                      for j in range(-degree, degree + 1)) / mesh ** 7
    log2 = arb(2).log()
    S = (second_variation / (2 * pi ** 2) - ball(F0) * (1 + log2)
         + pi ** 2 * ball(signed_m2) / 2 * (log2 / 3 + ball(Q(1, 9)))
         - pi ** 4 * ball(signed_m4) / 24 * (log2 / 5 + ball(Q(1, 25)))
         + pi ** 6 * ball(absolute_m6) / 720 * (log2 / 7 + ball(Q(1, 49))))
    curves = {}
    for label, penalty in [('explicit4', Q(4)), ('CMS36_11', Q(36, 11))]:
        denominator = ball(F0) - ball(penalty) * T
        need(denominator > 0, 'No positive functional denominator')
        curves[label] = {'denominator': rounded(denominator),
                         'one_prime': rounded(M / denominator),
                         'density_one': rounded((M + 2 * H) / denominator),
                         'density_slope': rounded(2 * H / denominator)}
    penalty = ball(Q(400001, 100000))
    q16 = 1 - 2 * arb(16).log() / 42
    finite = {}
    for label, coefficient, end in [('08_204', Q(4, 5), 204),
                                     ('08_179', Q(4, 5), 179)]:
        c = ball(coefficient)
        K = S + penalty * T * c * arb(16).log() / q16 + 2 * penalty * wing_height / (16 * q16) + ball(Q(3, 2500))
        denominator = ball(F0) - penalty * T
        residual = ((c * denominator - M) * end / 2
                    + M * (c * end / 2).log() - K)
        finite[label] = {'S_half_Taylor_upper': rounded(S),
                         'K': rounded(K), 'residual': rounded(residual)}
    record = {'status': 'EXTERNAL_EXACT_ROOT_ARB_CONTINUUM_SPLINE_AUDIT_NOT_LEAN_NOT_SOURCE_FIRST_PV',
              'candidate_sha256': hashlib.sha256(raw).hexdigest(),
              'program_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'order': order, 'mesh': mesh, 'degree': degree,
              'Fourier_internal_roots': len(barriers) - 2,
              'F0_exact': str(F0), 'W0_exact': str(W0),
              'M': rounded(M), 'T': rounded(T), 'sup_abs_W': rounded(H),
              'mass_abs_W': rounded(mass), 'variation_L1': rounded(variation),
              'second_variation_L1': rounded(second_variation),
              'half_wing_component_height': rounded(wing_height),
              'signed_m2_exact': str(signed_m2), 'signed_m4_exact': str(signed_m4),
              'absolute_m6_envelope_upper_exact': str(absolute_m6),
              'functional_curves': curves, 'finite_budget_scout': finite,
              'finite_ANT_applicability_not_yet_formalized_for_spline': True,
              'seconds': time.monotonic() - started}
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(record, indent=2) + '\n')
    print(json.dumps({'status': record['status'], 'M': record['M'],
                      'T': record['T'], 'sup_abs_W': record['sup_abs_W'],
                      'curves': curves, 'finite_budget_scout': finite,
                      'seconds': record['seconds']}, indent=2))


if __name__ == '__main__':
    main()
