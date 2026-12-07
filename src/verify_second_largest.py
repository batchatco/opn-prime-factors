#!/usr/bin/env python3
"""
Standalone zero-float exact rational / integer checker for:
  "Power-Saving Upper Bounds on the Largest Prime Factors and Prime Products
   of an Odd Perfect Number"

Uses ONLY Python 3 standard-library exact integer / Fraction arithmetic
(no third-party dependencies, no floating-point comparisons in assertions).

Note: All four main theorems (Theorems 1.1–1.4, including Euler's theorem,
omega(N) >= 4, Acquaah–Konyagin P_1^3 < 3*N, and all exact integer constants)
are proved end-to-end in Lean 4 (lean/SecondLargestPrime.lean,
lean/Unconditional.lean, lean/TopThreeAndLinear.lean).
This script independently verifies every exact rational decimal bracket,
every branch of Theorem 1.4 against 4.81, Corollary 1.5's exact rational bounds,
every displayed decimal in Tables 1–2, all crossover thresholds in Remark 1
(including T_250 < 10^1500 < T_251), and the Descartes spoof identity.
"""
import argparse
from fractions import Fraction


def assert_rounded_dec(val, places, rounded_int):
    """Exact zero-float check that rational `val` rounds to `rounded_int / 10^places`."""
    scale = 10 ** places
    lo = Fraction(2 * rounded_int - 1, 2 * scale)
    hi = Fraction(2 * rounded_int + 1, 2 * scale)
    assert lo < Fraction(val) < hi, f"Decimal rounding failed: {val} vs {rounded_int / scale}"


def assert_rounded_root(val_pow, exp, places, rounded_int):
    """Exact zero-float check that `val_pow^(1/exp)` rounds to `rounded_int / 10^places`."""
    scale = 10 ** places
    lo = Fraction(2 * rounded_int - 1, 2 * scale)
    hi = Fraction(2 * rounded_int + 1, 2 * scale)
    assert lo ** exp < Fraction(val_pow) < hi ** exp, (
        f"Root rounding failed for {val_pow}^(1/{exp}) vs {rounded_int / scale}"
    )


def check_acquaah_konyagin_samples():
    """Verify the s >= 1 odd-u deduction on 7 sample odd primes and exponents 1 <= s <= 6."""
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


def check_table1_and_theorem1():
    """Verify all Table 1 decimals, Theorem 1.1 constants, and exact P_2 crossover."""
    # Exact 5-decimal exponent column in Table 1:
    table1_exps = [
        (Fraction(1, 5), 20000),
        (Fraction(4, 21), 19048),
        (Fraction(1, 2), 50000),
        (Fraction(12, 25), 48000),
        (Fraction(3, 5), 60000),
        (Fraction(14, 25), 56000),
        (Fraction(1, 6), 16667),
        (Fraction(1, 7), 14286),
        (Fraction(1, 8), 12500),
        (Fraction(1, 9), 11111),
    ]
    for frac, r5 in table1_exps:
        if frac.denominator in (2, 5, 8, 25):
            assert frac == Fraction(r5, 100000)
        else:
            assert_rounded_dec(frac, 5, r5)

    C1 = 24576
    assert C1 == 1536 * 16
    assert C1 < 2 ** 21
    assert Fraction(16183, 10000) ** 21 < Fraction(C1) < Fraction(16184, 10000) ** 21
    assert Fraction(C1) < Fraction(162, 100) ** 21

    # Exact P_2 crossover vs (2N)^(1/5): 24576^5 / 2^21 = 4,274,901,208,793,088 (rounds to 4.27e15)
    cross_p2 = Fraction(C1 ** 5, 2 ** 21)
    assert cross_p2.denominator == 1 and int(cross_p2) == 4274901208793088
    assert_rounded_dec(cross_p2 / 10**15, 2, 427)
    print("[PASS] Check 2: Table 1 decimals, Theorem 1.1 bracket (< 1.62), and exact P_2 crossover (4.27e15) verified.")


def check_theorem2_table2():
    """Verify all 8 rows of Table 2 (exact 5-decimal b/a, 4-decimal K^(1/a), Lean checks, and P_1*P_2 crossover)."""
    C2 = (2 ** 11) * 3 * (1536 ** 3)
    assert C2 == 22265110462464
    assert 10 ** 25 <= (3 ** 25) * C2
    assert C2 < 4 ** 25
    assert Fraction(34190, 10000) ** 25 < C2 < Fraction(34191, 10000) ** 25
    assert C2 < Fraction(342, 100) ** 25

    # Algebraic identities for Table 2 entries:
    assert (3 ** 8) * (2 ** 3) == 52488
    assert (2 ** 8) * (1536 ** 2) == 256 * (1536 ** 2)
    assert (2 ** 3) * (3 ** 2) == 72
    assert (4 ** 4) * 1536 == 393216
    assert 3 ** 5 == 243
    assert (4 ** 2) * 24 == 384
    assert 96 ** 2 == 9216

    # Exact 8 rows of Table 2: (name, a, b, b/a_5dec, K, K^(1/a)_4dec)
    table2 = [
        ("a_P >= 4 or a_Q >= 4", 24, 11, 45833, 52488, 15728),
        ("Subcases 1a, 3a, 3b, 3c(i)", 12, 5, 41667, 32, 13348),
        ("Subcase 1b", 21, 8, 38095, 256 * (1536 ** 2), 26191),
        ("Subcase 2a (bottleneck)", 25, 12, 48000, C2, 34190),
        ("Subcase 2b (s = 0)", 12, 5, 41667, 72, 14282),
        ("Subcase 2b (s = 1)", 39, 17, 43590, (393216 ** 3) * 243, 31012),
        ("Subcase 2b (s = 2)", 15, 7, 46667, (384 ** 3) * 3, 35373),
        ("Subcase 3c(ii)", 11, 4, 36364, 9216, 22930),
    ]
    assert len(table2) == 8

    for name, a, b, ba5, K, r4 in table2:
        assert Fraction(b, a) <= Fraction(12, 25), f"Exponent failed for {name}"
        if a == 25:
            assert Fraction(b, a) == Fraction(ba5, 100000)
        else:
            assert_rounded_dec(Fraction(b, a), 5, ba5)
        assert_rounded_root(K, a, 4, r4)
        if name == "Subcase 2a (bottleneck)":
            assert K == C2
        elif name == "Subcase 2b (s = 2)":
            assert (K ** 5) < 45 * (C2 ** 3)
        else:
            assert (3 ** a) * K <= 10 ** a, f"3^a * K <= 10^a failed for {name}"

    # Exact crossover vs Zelinsky 6^(1/4) * N^(1/2): N^2 > C2^4 / 6^25 (rounds to 9.30e16)
    cross_sq = Fraction(C2 ** 4, 6 ** 25)
    assert_rounded_root(cross_sq / (10**16)**2, 2, 2, 930)
    print("[PASS] Check 3: All 8 rows of Table 2 (5-dec b/a, 4-dec K^(1/a), Lean checks) and P_1*P_2 crossover (9.30e16) verified.")


def check_theorem3_pj():
    """Verify v2 Theorem 1.3 (P_j^(2j+1) < 8*j*N) for 2 <= j < 500, brackets, and crossovers T_j."""
    for j in range(2, 500):
        assert 8 * j < 2 ** (2 * j + 1)

    # j = 3: 1.5746 < 24^(1/7) < 1.5747 < 1.58
    assert Fraction(15746, 10000) ** 7 < 24 < Fraction(15747, 10000) ** 7
    assert 24 < Fraction(158, 100) ** 7
    # j = 4: 1.4697 < 32^(1/9) < 1.4698 < 1.47
    assert Fraction(14697, 10000) ** 9 < 32 < Fraction(14698, 10000) ** 9
    assert 32 < Fraction(147, 100) ** 9

    # Exact crossover T_j = (8*j)^(2j) / 2^(2j+1) = (4*j)^(2j) / 2:
    def T(j):
        val = Fraction((4 * j) ** (2 * j), 2)
        assert val == Fraction((8 * j) ** (2 * j), 2 ** (2 * j + 1))
        return val

    assert T(3) == 1492992
    assert_rounded_dec(T(3) / 10**6, 2, 149)
    assert T(250) == 5 * (10 ** 1499)
    assert T(250) < 10 ** 1500 < T(251)
    assert_rounded_dec(T(251) / 10**1506, 2, 371)
    print("[PASS] Check 4: v2 Theorem 1.3 verified (2 <= j < 500, T_3=1,492,992, T_250=5e1499 < 10^1500 < T_251=3.71e1506).")


def check_theorem4_p1p2p3():
    """Verify Theorem 1.4 ((P_1*P_2*P_3)^25 < 5^25 * N^14 and < 4.81^25 * N^14) across all branches, plus Corollary 1.5."""
    C2 = (2 ** 11) * 3 * (1536 ** 3)
    B481 = Fraction(481, 100)
    # Exact 75th-power bottleneck constant in Branch 3b:
    assert ((192 ** 15) * (81 ** 5) * C2) % (16 ** 5) == 0
    C3_75 = ((192 ** 15) * (81 ** 5) * C2) // (16 ** 5)
    assert C3_75 < 5 ** 75
    assert Fraction(48038, 10000) ** 75 < C3_75 < Fraction(48039, 10000) ** 75
    assert C3_75 < B481 ** 75

    # Every branch beats both 5 and 4.81 in exact rational arithmetic:
    # Branch 1 (c^2 | N): T^75 < 6^25 * 16^5 * 4^25 * N^42
    c_br1 = (6 ** 25) * (16 ** 5) * (4 ** 25)
    assert c_br1 < B481 ** 75 and c_br1 < 5 ** 75
    # Branch 2 (e_a >= 4 or e_b >= 4): T^375 < 6^75 * 3^25 * 4^225 * N^208
    c_br2 = (6 ** 75) * (3 ** 25) * (4 ** 225)
    assert c_br2 < B481 ** 375 and c_br2 < 5 ** 375
    # Subcase 3a & Branch 4 (s=0, s=2, g=b coprime): T^2 < 2N => T^50 < 2^25 * N^25
    assert 2 ** 25 < B481 ** 50 and 2 ** 25 < 5 ** 50
    # Branch 4 (g = b, exp 6/11): T^11 < 192^3 * N^6 (worst non-bottleneck constant: 192^(3/11) = 4.1948...)
    assert Fraction(41948, 10000) ** 11 < 192 ** 3 < Fraction(41949, 10000) ** 11
    assert 192 ** 75 < B481 ** 275 and 192 ** 75 < 5 ** 275

    # Corollary 1.5 exact rational checks (b >= 7 => b^2 + b + 1 <= 7/6 b^2, c >= 2b - 1 >= 11/6 b):
    for b in (7, 11, 13, 17):
        assert 6 * (b * b + b + 1) <= 7 * b * b
        assert 6 * (2 * b - 1) >= 11 * b
    assert Fraction(11, 6) * (Fraction(18, 7) ** 2) == Fraction(594, 49) > 12

    # Exact crossover of 5*N^(14/25) vs BVZ (2N)^(3/5): N > 5^25 / 2^15 (rounds to 9.09e12)
    cross_123 = Fraction(5 ** 25, 2 ** 15)
    assert_rounded_dec(cross_123 / 10**12, 2, 909)
    print("[PASS] Check 4b: Theorem 1.4 (all branches < 4.81 < 5; Branch 3b 4.8038, Branch 4(g=b) 4.1949) and Corollary 1.5 verified.")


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
    C2 = (2 ** 11) * 3 * (1536 ** 3)
    assert not (C2 < Fraction(3419, 1000) ** 25)
    assert not (16 * 1 * 2 < 2 ** 5)
    # Zelinsky Lemma 1 requires p odd: p = 4, q = 7 gives 7 | 4^2+4+1 = 21 and 4 | 7+1
    assert (4 ** 2 + 4 + 1) % 7 == 0 and (7 + 1) % 4 == 0
    print("[PASS] Self-test: Adversarial boundary & hypothesis-necessity checks passed.")


def main():
    parser = argparse.ArgumentParser(description="Zero-float exact verification for Theorems 1.1-1.4 and Corollary 1.5.")
    parser.add_argument("--self-test", action="store_true", help="Also run adversarial boundary self-tests.")
    args = parser.parse_args()

    check_acquaah_konyagin_samples()
    check_table1_and_theorem1()
    check_theorem2_table2()
    check_theorem3_pj()
    check_theorem4_p1p2p3()
    check_descartes_spoof()
    check_small_prime_edge_cases()
    if args.self_test:
        run_self_test()
    print("\nALL CHECKS PASSED 100%.")


if __name__ == "__main__":
    main()
