#!/usr/bin/env python3
"""Exact affine moments and Arb evaluation of a Taylor signed-log majorant.

This is an external interval computation, not Lean verification or source-first PV.
The numerical output requires the separately stated Fourier/Taylor transfer lemma.
"""
from __future__ import annotations
import argparse
import ast
from fractions import Fraction as Q
import hashlib
import json
from math import factorial
from pathlib import Path
import re
import sys
import time
from flint import arb, ctx, fmpq


def need(condition, message):
    if not condition:
        raise ValueError(message)


def ball(value):
    value = Q(value)
    return arb(fmpq(value.numerator, value.denominator))


def moment(nodes, mesh, degree, absolute):
    total = Q(0)
    for index, (left, right) in enumerate(zip(nodes, nodes[1:])):
        lower, upper = Q(index, mesh), Q(index + 1, mesh)
        slope = (right - left) * mesh
        intercept = left - slope * lower
        cuts = [lower, upper]
        if absolute and left * right < 0:
            cuts.insert(1, -intercept / slope)
        for a, b in zip(cuts, cuts[1:]):
            value = (intercept * (b ** (degree + 1) - a ** (degree + 1))
                     / (degree + 1)
                     + slope * (b ** (degree + 2) - a ** (degree + 2))
                     / (degree + 2))
            total += 2 * (abs(value) if absolute else value)
    return total


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument('--input', required=True, type=Path)
    parser.add_argument('--out', required=True, type=Path)
    args = parser.parse_args()
    need(not args.out.exists(), 'Fresh output required')
    raw = args.input.read_bytes()
    source = raw.decode()
    encoded = ast.literal_eval(re.search(
        r'def encoded : List Nat :=\s*(\[[^]]+\])', source)[1])
    scale = int(re.search(r'def scale : Nat := (\d+)', source)[1])
    mesh = int(re.search(r'def mesh : Nat := (\d+)', source)[1])
    need(len(encoded) == 400 and scale == 10 ** 16 and mesh == 80,
         'Fixed original Fap identity differs')
    nodes = [Q(value - scale, scale) for value in encoded] + [Q(0)]
    ctx.prec = 300
    start = time.monotonic()
    signed = [moment(nodes, mesh, 2 * k, False) for k in range(22)]
    absolute = [moment(nodes, mesh, 2 * k, True) for k in range(22)]
    pi = arb.pi()
    variation = Q(507714, 125000)
    rows = []
    for degree in [2, 4, 6, 8, 10, 12, 16, 20]:
        best = None
        for numerator in range(35, 76):
            radius = Q(numerator, 100)
            r = ball(radius)
            log_r = r.log()

            def integral(k):
                exponent = 2 * k + 1
                return r ** exponent * (log_r / exponent - ball(Q(1, exponent ** 2)))

            estimate = ball(variation) / (2 * pi ** 2)
            for k in range(degree + 1):
                coefficient = ((-1) ** k * (2 * pi) ** (2 * k)
                               * ball(signed[k]) / factorial(2 * k))
                estimate += 2 * coefficient * integral(k)
            coefficient = ((2 * pi) ** (2 * degree + 2)
                           * ball(absolute[degree + 1]) / factorial(2 * degree + 2))
            estimate -= 2 * coefficient * integral(degree + 1)
            upper = float(estimate.upper())
            row = {'degree_index': degree, 'radius': str(radius),
                   'Arb_enclosure': str(estimate), 'upper_approximation': upper}
            if best is None or upper < best['upper_approximation']:
                best = row
        rows.append(best)
    result = {
        'status': 'EXTERNAL_ARB_SIGNED_LOG_MAJORANT_SCOUT_NOT_LEAN_NOT_PV',
        'input_sha256': hashlib.sha256(raw).hexdigest(),
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'input_encoded_count': len(encoded), 'mesh': mesh, 'scale': scale,
        'precision_bits': ctx.prec, 'python': sys.version,
        'variation_upper': str(variation),
        'signed_even_moments': [str(x) for x in signed],
        'absolute_even_moments': [str(x) for x in absolute],
        'best_per_degree': rows,
        'analytic_transfer_lemma_formalized': False,
        'source_first_PV': False,
        'seconds': time.monotonic() - start,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2, allow_nan=False) + '\n')
    print(json.dumps({'status': result['status'], 'best_per_degree': rows,
                      'seconds': result['seconds']}, indent=2))


if __name__ == '__main__':
    main()
