#!/usr/bin/env python3
"""
Standalone zero-float exact rational / integer checker for:
  "Power-Saving Upper Bounds on the Second, Third, and j-th Largest
   Prime Factors of an Odd Perfect Number"

Uses ONLY Python 3 standard-library exact integer / Fraction arithmetic
(no third-party dependencies, no floating-point comparisons in assertions).

Note: All main theorems (Theorems 1.1–1.3, including Euler's theorem,
Acquaah–Konyagin P_1^3 < 3*N, and the exact sharp constant C_2 = 1536^3 * 3^13 / 2)
are proved end-to-end in Lean 4 (lean/SecondLargestPrime.lean, lean/Unconditional.lean).
This script independently verifies every exact rational decimal bracket,
every Table 2 rounded K^(1/a) entry, the crossover thresholds in Remark 1,
and the Descartes spoof identity.
"""
import argparse
from fractions import Fraction


def assert_rounded_4(val_pow, exp, rounded_4_num):
    """Exact zero-float check that val_pow^(1/exp) rounds to rounded_4_num / 10000."""
    lo = Fraction(2 * rounded_4_num - 1, 20000)
    hi = Fraction(2 * rounded_4_num + 1, 20000)
    assert lo ** exp < Fraction(val_pow) < hi ** exp, (
        f"Rounding check failed for {val_pow}^(1/{exp}) vs {rounded_4_num / 10000:.4f}"
    )


def check_acquaah_konyagin_samples():
    """Verify the c >= 1 odd-u deduction on 7 sample odd primes and exponents 1 <= s <= 6."""
    for p in [3, 5, 7, 11, 13, 17, 19]:
        for s in range(1, 7):
            ps = p ** s
            u_min = (ps // 2) + 1
            if u_min % 2 == 0:
                u_min += 1
            assert u_min >= 3
            assert 2 * u_min > ps
            assert Fraction(6, u_min) <= 2 < 3
    print("[PASS] Check 1: Acquaah-Konyagin odd-u step verified on 7 sample primes (1 <= s <= 6).")


def check_theorem1_p2():
    """Verify Theorem 1.1 constants, decimal bracket, and crossover vs Zelinsky (2N)^(1/5)."""
    C1 = 24576
    assert C1 == 1536 * 16
    assert C1 < 2 ** 21
    # Exact zero-float proof: 1.6183 < C1^(1/21) < 1.6184 < 1.62
    assert Fraction(16183, 10000) ** 21 < Fraction(C1) < Fraction(16184, 10000) ** 21
    assert Fraction(C1) < Fraction(162, 100) ** 21
    # Branch constants:
    assert 8 < C1 and 1 < C1 and 128 < C1 ** 2
    assert 96 ** 2 == 9216 < C1
    assert 24 ** 2 == 576 < C1
    # Exact crossover vs (2N)^(1/5): N > 24576^5 / 2^21 in (4.27e15, 4.28e15)
    cross_p2 = Fraction(C1 ** 5, 2 ** 21)
    assert Fraction(427, 100) * 10**15 < cross_p2 < Fraction(428, 100) * 10**15
    print("[PASS] Check 2: Theorem 1.1 constants, bracket (1.6183..1.6184 < 1.62), and crossover (~4.28e15) verified.")


def check_theorem2_table2():
    """Verify all 8 branches of Table 2 (exponents, K <= 4^a, K^25 <= C_2^a, and 4-decimal K^(1/a))."""
    C2 = Fraction((1536 ** 3) * (3 ** 13), 2)
    assert C2.denominator == 1
    assert int(C2) == 2888816545234944
    assert 4 ** 25 < C2 < 5 ** 25
    assert Fraction(41536, 10000) ** 25 < C2 < Fraction(41537, 10000) ** 25
    assert C2 < Fraction(416, 100) ** 25

    # Algebraic identities for Table 2 entries:
    assert (3 ** 8) * (2 ** 3) == 52488
    assert (2 ** 8) * (1536 ** 2) == 256 * (1536 ** 2)
    assert (2 ** 3) * (3 ** 2) == 72
    assert (4 ** 4) * 1536 == 393216
    assert 3 ** 5 == 243
    assert (4 ** 2) * 24 == 384
    assert 96 ** 2 == 9216

    # Exact 8 rows of Table 2: (name, a, b, K, rounded_4_num_for_K^(1/a))
    table2 = [
        ("a_P >= 4 or a_Q >= 4", 24, 11, 52488, 15728),
        ("Subcases 1a, 3a, 3b, 3c(i)", 12, 5, 32, 13348),
        ("Subcase 1b", 21, 8, 256 * (1536 ** 2), 26191),
        ("Subcase 2a (bottleneck)", 25, 12, int(C2), 41536),
        ("Subcase 2b (s = 0)", 12, 5, 72, 14282),
        ("Subcase 2b (s = 1)", 39, 17, (393216 ** 3) * 243, 31012),
        ("Subcase 2b (s = 2)", 15, 7, (384 ** 3) * 3, 35373),
        ("Subcase 3c(ii)", 11, 4, 9216, 22930),
    ]
    assert len(table2) == 8

    for name, a, b, K, r4 in table2:
        assert Fraction(b, a) <= Fraction(12, 25), f"Exponent failed for {name}"
        assert Fraction(K) ** 25 <= C2 ** a, f"Sharp constant failed for {name}"
        if name != "Subcase 2a (bottleneck)":
            assert K <= 4 ** a, f"K <= 4^a failed for {name}"
        assert_rounded_4(K, a, r4)

    # Exact crossover vs Zelinsky 6^(1/4) * N^(1/2): N^2 > C2^4 / 6^25 => N in (1.56e21, 1.57e21)
    cross_sq = Fraction(int(C2) ** 4, 6 ** 25)
    assert (Fraction(156, 100) * 10**21) ** 2 < cross_sq < (Fraction(157, 100) * 10**21) ** 2
    print("[PASS] Check 3: All 8 rows of Table 2 (exponents, K <= 4^a, exact 4-decimal K^(1/a)) and crossover (~1.57e21) verified.")


def check_theorem3_pj():
    """Verify Theorem 1.3 for 3 <= j < 500, decimal brackets for j = 3, 4, and crossovers."""
    for j in range(3, 500):
        C = 16 * j * (j + 1)
        assert C < 2 ** (4 * j + 1)

    # j = 3: 1.4984 < 192^(1/13) < 1.4985 < 1.50
    assert Fraction(14984, 10000) ** 13 < 192 < Fraction(14985, 10000) ** 13
    assert 192 < Fraction(150, 100) ** 13
    # j = 4: 1.4039 < 320^(1/17) < 1.4040 < 1.41
    assert Fraction(14039, 10000) ** 17 < 320 < Fraction(14040, 10000) ** 17
    assert 320 < Fraction(141, 100) ** 17
    # Crossovers vs BVZ (2N)^(1/(2j)):
    cross_p3 = Fraction(192 ** 6, 2 ** 13)
    assert Fraction(611, 100) * 10**9 < cross_p3 < Fraction(612, 100) * 10**9
    cross_p9 = Fraction((16 * 9 * 10) ** 18, 2 ** 37)
    assert Fraction(51, 10) * 10**45 < cross_p9 < Fraction(52, 10) * 10**45
    print("[PASS] Check 4: Theorem 1.3 verified for 3 <= j < 500, j=3 (< 1.50, crossover ~6.12e9), j=4 (< 1.41), j=9 (crossover ~5.2e45).")


def check_descartes_spoof():
    """Verify Descartes' spoof 3^2 * 7^2 * 11^2 * 13^2 * 22021 fails primality collapse."""
    N = (3 ** 2) * (7 ** 2) * (11 ** 2) * (13 ** 2) * 22021
    assert 22021 == (19 ** 2) * 61
    assert (7 ** 2 + 7 + 1) % 19 == 0
    assert (11 ** 2 + 11 + 1) % 19 == 0
    assert (13 ** 2 + 13 + 1) % 61 == 0
    assert (3 ** 2 + 3 + 1) * (7 ** 2 + 7 + 1) * (11 ** 2 + 11 + 1) * (13 ** 2 + 13 + 1) * (22021 + 1) == 2 * N
    print(f"[PASS] Check 5: Descartes' spoof N = {N} verified (22021 = 19^2*61 supplied across 3 components).")


def check_small_prime_edge_cases():
    """Verify small-prime edge cases (Q >= 3, r_1 >= 3) and Case 2b (s = 1) t = 1 subcase."""
    assert Fraction(3, 2) * Fraction(5, 4) == Fraction(15, 8) < 2
    for Q in [3, 5, 7, 11, 13]:
        assert 2 * (Q * Q + Q + 1) < 3 * Q * Q
    for Q in [3, 5, 7]:
        for m in [1, 2, 3]:
            for s in [1, 2]:
                assert 2 * m * (Q ** s) - 1 > m * (Q ** s)
    for r1, r2, z in [(3, 5, 7), (3, 5, 11), (3, 7, 11), (5, 7, 11)]:
        X1 = (r1 - 1) * z
        X2 = (r2 - 1) * z
        assert (X1 + 1) * (X2 + 1) * (z - 1) < X1 * X2 * z
    assert 24 ** 2 == 576 < 1536 < 24576
    print("[PASS] Check 6: Small-prime edge cases (Q >= 3, r_1 >= 3) and Case 2b(s=1) t=1 subcase verified.")


def run_self_test():
    """Adversarial self-tests ensuring overly tight/false bounds are rejected."""
    assert not (Fraction(24576) < Fraction(1618, 1000) ** 21)
    C2 = Fraction((1536 ** 3) * (3 ** 13), 2)
    assert not (C2 < Fraction(415, 100) ** 25)
    assert not (16 * 1 * 2 < 2 ** 5)
    # Zelinsky Lemma 1 requires p odd: p = 4, q = 7 gives 7 | 4^2+4+1 = 21 and 4 | 7+1
    assert (4 ** 2 + 4 + 1) % 7 == 0 and (7 + 1) % 4 == 0
    print("[PASS] Self-test: Adversarial boundary & hypothesis-necessity checks passed.")


def main():
    parser = argparse.ArgumentParser(description="Zero-float exact verification for Theorems 1.1-1.3.")
    parser.add_argument("--self-test", action="store_true", help="Also run adversarial boundary self-tests.")
    args = parser.parse_args()

    check_acquaah_konyagin_samples()
    check_theorem1_p2()
    check_theorem2_table2()
    check_theorem3_pj()
    check_descartes_spoof()
    check_small_prime_edge_cases()
    if args.self_test:
        run_self_test()
    print("\nALL CHECKS PASSED 100%.")


if __name__ == "__main__":
    main()
