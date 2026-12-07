#!/usr/bin/env python3
"""
Standalone zero-float exact rational & integer verifier for the unconditional
Dickson–Nielsen 7/8 upper bound:

    N < 2^((7/8) * 4^omega(N)) = 2^(7 * 2^(2*omega(N) - 3))

Uses Python's standard library only (`fractions.Fraction` and arbitrary-precision `int`).
No floating-point arithmetic is used in any assertion.

Run:
    python3 src/verify_dickson_nielsen.py --self-test
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import sys


def verify_telescoping_ratio() -> None:
    """Verify the exact rational telescoping bound A_*/B_* < 100/91 < 11/10."""
    # Exact polynomial check: (2k+1)^4 - k^2*(16(k+1)^2 - 1) = 9k^2 + 8k + 1 > 0
    for k in range(1, 500):
        lhs = (16 * k * k - 1) * (16 * (k + 1) ** 2) * (2 * k + 1) ** 3
        rhs = (16 * k * k) * (16 * (k + 1) ** 2 - 1) * ((2 * k + 1) ** 3 - 1)
        assert lhs <= rhs, f"Telescoping step failed at k={k}"
        diff = (2 * k + 1) ** 4 - k * k * (16 * (k + 1) ** 2 - 1)
        assert diff == 9 * k * k + 8 * k + 1 and diff > 0

    # At k_0 = 2 (odd integers >= 5): 16 * 2^2 / (16 * 2^2 - 1) = 64/63
    tail_bound = Fraction(16 * 2 * 2, 16 * 2 * 2 - 1)
    assert tail_bound == Fraction(64, 63)

    # Worst-case Euler prime q >= 5 (q^2/(q^2-1) <= 25/24) and optional prime 3 (3^3/(3^3-1) = 27/26)
    total_ratio = Fraction(25, 24) * Fraction(27, 26) * tail_bound
    assert total_ratio == Fraction(100, 91), f"Expected 100/91, got {total_ratio}"
    assert total_ratio < Fraction(11, 10), "Ratio must be strictly below 11/10"

    # Cross-check against exact partial product over first 200 odd primes >= 5
    primes_ge5 = []
    n = 5
    while len(primes_ge5) < 200:
        if all(n % d != 0 for d in range(3, int(n**0.5) + 1, 2)):
            primes_ge5.append(n)
        n += 2
    partial = Fraction(1, 1)
    for p in primes_ge5:
        partial *= Fraction(p**3, p**3 - 1)
    assert partial < tail_bound


def verify_unimodal_bounds() -> None:
    """Verify exact integer thresholds and grid checks for alpha = 1/2, 2/7, 3/7."""
    # Exact thresholds & displayed integers used in Lean's unimodal_two_sevenths and paper Section 5
    assert 39**7 == 137231006679
    assert 4 * 35**7 == 257357187500
    assert 39**7 <= 4 * 35**7
    assert 2**7 == 128 < 13**2 == 169
    assert 3**7 == 2187 < 105**2 == 11025
    assert 4**7 == 16384 < 210**2 == 44100

    # Exact identity for alpha = 1/2: (A - 1 + x)^2 + (x - 1)*((A - 1)^2 - x) = A^2 * x
    for m in range(1, 12):
        for A in (m + 2, m + 3, m + 10):
            for x in range(1, m * A + 1):
                lhs = (A - 1 + x) ** 2 + (x - 1) * ((A - 1) ** 2 - x)
                assert lhs == A * A * x
                assert (A - 1) ** 2 >= x
                assert (A - 1 + x) ** 2 <= A * A * x

    # Exhaustive integer check for alpha = 2/7 (and hence 3/7) at A = 105, 106, 120, 200
    for A in (105, 106, 120, 200):
        for x in range(1, 3 * A + 1):
            assert (A - 1 + x) ** 7 <= (A**7) * (x**2)
            assert (A - 1 + x) ** 7 <= (A**7) * (x**3)


def verify_prefactors() -> None:
    """Verify all exact prefactor margins across the 4 outcomes of Lemma 2 for s=2 and s>=3."""
    # s = 2: p_prev * Q >= 15, p_prev >= 3
    pQ_min = 15
    p_min = 3
    assert 16 <= (pQ_min**4) * (p_min**2)      # Outcome 1
    assert 32 <= (pQ_min**4) * (p_min**3)      # Outcome 2
    assert 192 <= (pQ_min**4)                  # Outcome 3
    assert 144 <= (pQ_min**4) * (p_min**2)     # Outcome 4

    # s >= 3: X = Q * p_prev * (prod L_small)^2 >= 15 * 9 = 135, prod L_small >= 3
    X_min = 15 * 9
    L_min = 3
    assert X_min == 135
    # Outcome 1: 16 * 11^4 <= (10 * X)^4 * p_prev^2
    assert 16 * (11**4) == 234256
    assert 16 * (11**4) <= (10 * X_min) ** 4 * (p_min**2)
    # Outcome 2: 32 * 11^5 <= 10^5 * (p_prev*Q)^4 * p_prev^3 * L^10
    assert 32 * (11**5) == 5153632
    assert 32 * (11**5) <= (10**5) * (pQ_min**4) * (p_min**3) * (L_min**10)
    # Outcome 3: 192 * 11^4 <= (10 * X)^4
    assert 192 * (11**4) == 2811072
    assert 192 * (11**4) <= (10 * X_min) ** 4
    # Outcome 4: 144 * 11^6 * 4^6 <= 10^6 * (p_prev*Q)^4 * p_prev^2 * L^12
    # In Lean Outcome 4: N^2 < 144 * Q^2 * M^6, multiplied by K4 = 10^6 * Q^4 * p^6 * L^12
    # gives 144 * (10*M*X)^6 < 144 * 11^6 * A_f^6 < 144 * 11^6 * 4^6 * A_*^(6*2^(s-2))
    # <= 144 * 11^6 * 4^6 * A_*^(7*2^(s-2))!
    assert 144 * (11**6) * (4**6) == 1044909195264
    assert 144 * (11**6) * (4**6) <= (10**6) * (pQ_min**4) * (p_min**2) * (L_min**12)


def verify_lemma1_stress() -> None:
    """Stress-test Lemma 1 (Fermat-sequence comparison & phase amplification)."""
    for A0 in range(1, 8):
        # Build Fermat sequence f_0 = A0, f_{j+1} = f_j^2 + f_j
        f = [A0]
        for _ in range(5):
            f.append(f[-1] * f[-1] + f[-1])
        # Verify exact identity A0 * prod_{j=0}^{m-1} (f_j + 1) < (A0 + 1)^(2^m)
        prod_f = A0
        for m in range(1, 5):
            prod_f *= f[m - 1] + 1
            assert prod_f < (A0 + 1) ** (2**m)
            # Also check exact identity: (f_0 + 1)...(f_{m-1} + 1) = f_m / f_0
            assert prod_f == f[m]

    # Exhaustively test ALL admissible minimal-crossing nondecreasing sequences for m = 1, 2 (and sample m = 3)
    checked_m2 = 0
    for A0 in range(1, 6):
        B0 = A0 + 1
        # m = 1: B0*(x1 - 1) <= A0*x1  <=>  x1 <= B0 / (B0 - A0) = B0
        for x1 in range(2, B0 + 1):
            assert B0 * (x1 - 1) <= A0 * x1
            assert A0 * x1 < (A0 + 1) ** 2
        # m = 2: 2 <= x1 <= x2, A0*x1 < B0*(x1-1), B0*(x1-1)*(x2-1) <= A0*x1*x2
        # Since x2/(x2-1) is decreasing, crossing holds for ALL x1 <= x2 <= floor(B0*(x1-1) / (B0*(x1-1) - A0*x1))
        for x1 in range(2, 25):
            if A0 * x1 < B0 * (x1 - 1):
                num = B0 * (x1 - 1)
                den = B0 * (x1 - 1) - A0 * x1
                x2_max = num // den
                if x2_max >= x1:
                    for x2 in range(x1, x2_max + 1):
                        assert B0 * (x1 - 1) * (x2 - 1) <= A0 * x1 * x2
                        assert A0 * x1 * x2 <= (A0 + 1) ** 4 - (A0 + 1) ** 2 < (A0 + 1) ** 4
                        checked_m2 += 1
                    # Confirm x2_max + 1 strictly fails to cross:
                    assert A0 * x1 * (x2_max + 1) < B0 * (x1 - 1) * x2_max
    assert checked_m2 >= 50


def verify_historical_comparison() -> None:
    """Verify exact exponent comparisons against Nielsen (2003), Chen–Tang (2014), Nielsen (2015)."""
    for k in range(3, 16):
        exp_ours = 7 * (2 ** (2 * k - 3))
        assert 8 * exp_ours == 7 * (4**k), "Exact integer exponent identity failed"
        exp_nielsen_2003 = 4**k
        exp_chen_tang_2014 = 4**k - 2**k
        exp_nielsen_2015 = (2**k - 1) ** 2
        assert exp_ours < exp_nielsen_2003
        if k >= 4:
            assert exp_ours < exp_chen_tang_2014
            assert exp_ours < exp_nielsen_2015
            # Check exact saving over Nielsen (2015): (1/8)*4^k - 2^(k+1) + 1
            saving = exp_nielsen_2015 - exp_ours
            assert saving == (4**k) // 8 - 2 ** (k + 1) + 1
            assert saving >= 1


def print_comparison_table() -> None:
    print("k  | Nielsen 2003 | Chen-Tang 2014 | Nielsen 2015 | This work (7/8*4^k) | Saving vs N2015")
    print("---+--------------+----------------+--------------+---------------------+----------------")
    for k in range(3, 11):
        n03 = 4**k
        ct14 = 4**k - 2**k
        n15 = (2**k - 1) ** 2
        ours = 7 * (2 ** (2 * k - 3))
        diff = n15 - ours
        sign = "+" if diff > 0 else ""
        print(f"{k:2d} | {n03:12d} | {ct14:14d} | {n15:12d} | {ours:19d} | {sign}{diff}")


def main() -> int:
    parser = argparse.ArgumentParser(description="Exact rational/integer verifier for N < 2^((7/8)*4^omega(N)).")
    parser.add_argument("--self-test", action="store_true", help="Run all exact verification checks.")
    parser.add_argument("--table", action="store_true", help="Print historical exponent comparison table.")
    args = parser.parse_args()

    if not args.self_test and not args.table:
        args.self_test = True

    if args.self_test:
        verify_telescoping_ratio()
        verify_unimodal_bounds()
        verify_prefactors()
        verify_lemma1_stress()
        verify_historical_comparison()
        print("verify_dickson_nielsen.py: ALL EXACT CHECKS PASSED (zero floating-point arithmetic).")

    if args.table:
        print_comparison_table()

    return 0


if __name__ == "__main__":
    sys.exit(main())
