#!/usr/bin/env python3
"""Project a changed B-spline population witness onto the existing affine grid.

All projected nodes and spatial budgets are exact rational arithmetic. The FFT
norms are exploratory, not enclosures, Lean proofs or source-first PV outputs.
"""
from __future__ import annotations
import argparse
from fractions import Fraction as Q
import hashlib
import json
from math import comb, factorial
from pathlib import Path
import time
import numpy as np


def need(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument('--candidate', required=True, type=Path)
    parser.add_argument('--out', required=True, type=Path)
    parser.add_argument('--fft-log', type=int, default=20)
    args = parser.parse_args()
    need(not args.out.exists(), 'Fresh output required')
    need(12 <= args.fft_log <= 24, 'Bounded FFT resolution required')
    raw = args.candidate.read_bytes()
    candidate = json.loads(raw)
    order = candidate['parameters']['order']
    mesh = candidate['parameters']['mesh']
    coefficients = candidate['normalized_integer_coefficients']
    denominator = candidate['coefficient_scale']
    need(order >= 2 and order % 2 == 0 and mesh > 0 and denominator > 0,
         'Unsupported spline parameters')
    started = time.monotonic()
    half = order // 2
    degree = len(coefficients) - 1
    target_mesh, target_scale = 80, 10**12

    def spline(x):
        return sum(((-1)**k * comb(order, k) * max(x + half - k, 0)**(order-1)
                    for k in range(order+1)), Q(0)) / factorial(order-1)

    def window(v):
        location = mesh*v
        low = max(-degree, location.numerator // location.denominator - half)
        high = min(degree, location.numerator // location.denominator + half)
        return sum((Q(coefficients[abs(j)], denominator)*spline(location-j)
                    for j in range(low, high+1)), Q(0))

    nodes = [round(window(Q(j, target_mesh))*target_scale) for j in range(400)]
    need(all(abs(a) <= target_scale for a in nodes), 'Node exceeds source encoding')
    need(Q(degree+half, mesh) < Q(399, target_mesh), 'Support exceeds 400-node grid')
    a = [Q(value, target_scale) for value in nodes] + [Q(0)]
    f0 = (a[0]+2*sum(a[1:], Q(0))) / target_mesh
    tail = Q(0)
    for left, right in zip(a[target_mesh:-1], a[target_mesh+1:]):
        if min(left, right) >= 0:
            tail += (left+right)/target_mesh
        elif left > 0:
            tail += left*left / (target_mesh*(left-right))
        elif right > 0:
            tail += right*right / (target_mesh*(right-left))
    height = max(map(abs, a))
    half_wing_height = max(a[target_mesh], 0) + sum(
        (max(max(right, 0)-max(left, 0), 0)
         for left, right in zip(a[target_mesh:-1], a[target_mesh+1:])), Q(0))
    diffs = [a[j+1]-a[j] for j in range(400)]
    variation = 2*target_mesh*(abs(diffs[0])+sum(
        (abs(diffs[j]-diffs[j-1]) for j in range(1, 400)), Q(0))+abs(diffs[-1]))
    denominator4 = f0 - 4*tail
    need(denominator4 > 0, 'Nonpositive population denominator')
    estimates = []
    for logn in [args.fft_log-1, args.fft_log]:
        n = 2**logn
        spectrum = np.zeros(n)
        spectrum[:400] = np.array(nodes)/target_scale
        spectrum[-399:] = spectrum[399:0:-1]
        norm = float(np.abs(np.fft.rfft(spectrum)).sum()*2/n
                     - abs(spectrum.sum())/n
                     - abs(np.fft.rfft(spectrum)[-1])/n)
        estimates.append({'cells': n, 'native_fft_norm_NOT_ENCLOSURE': norm,
                          'population_alpha1': (norm+2*float(height))/float(denominator4),
                          'one_prime': norm/float(denominator4)})
    args.out.mkdir()
    witness = {'m': target_mesh, 'scale': target_scale, 'A': '4',
               'threshold': '1', 'coefficients': nodes}
    witness_path = args.out/'witness-population-affine.json'
    witness_path.write_text(json.dumps(witness, indent=2)+'\n')
    result = {
        'status': 'EXACT_AFFINE_PROJECTION_WITH_EXPLORATORY_FFT_NOT_PV_NOT_THEOREM',
        'source_candidate_sha256': hashlib.sha256(raw).hexdigest(),
        'program_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'projected_witness_sha256': hashlib.sha256(witness_path.read_bytes()).hexdigest(),
        'target_mesh': target_mesh, 'target_scale': target_scale,
        'F0_exact': str(f0), 'full_positive_wing_exact': str(tail),
        'sup_abs_window_exact': str(height), 'derivative_variation_exact': str(variation),
        'half_wing_component_height_exact': str(half_wing_height),
        'denominator_A4_exact': str(denominator4),
        'native_estimates_NOT_ENCLOSURES': estimates,
        'population_target': {'alpha': 1, 'proposed_width': '2.065',
                              'old_recorded_width': '2.107635'},
        'seconds': time.monotonic()-started,
    }
    (args.out/'RESULT.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k: result[k] for k in ('status', 'native_estimates_NOT_ENCLOSURES',
                                            'seconds')}, indent=2))


if __name__ == '__main__':
    main()
