# `opn-prime-factors`

[![Verify Proofs](https://github.com/batchatco/opn-prime-factors/actions/workflows/verify.yml/badge.svg)](https://github.com/batchatco/opn-prime-factors/actions/workflows/verify.yml)

Unconditional, purely elementary **power-saving upper bounds** on the second-largest, third-largest, and general $j$-th largest prime factors of an odd perfect number $N = p_1^{a_1} p_2^{a_2} \cdots p_k^{a_k}$ ($p_1 < \dots < p_k$, $P_j(N) := p_{k-j+1}$), formally machine-checked in pure Lean 4 (`v4.36.0`, zero external libraries, zero `sorry`, zero `native_decide`, zero custom axioms) and independently verified in exact rational arithmetic.

**Manuscript:** Bradley Arthur Taylor, *Unconditional Power-Saving Upper Bounds on the Second, Third, and $j$-th Largest Prime Factors of an Odd Perfect Number* (December 6, 2026) ([local PDF](paper/main.pdf)).

## Headline Results

For every odd perfect number $N$:

1. **Theorem 1.1 (Second-largest prime factor):**
   $$
   P_2(N)^{21} < 24{,}576\, N^4 \qquad \Longrightarrow \qquad P_2(N) < 1.62\, N^{4/21} = 1.62\, N^{1/5 - 1/105}.
   $$
2. **Theorem 1.2 (Product of the two largest prime factors):**
   $$
   \bigl(P_1(N) P_2(N)\bigr)^{25} < \frac{1536^3 \cdot 3^{13}}{2}\, N^{12} < 5^{25}\, N^{12} \qquad \Longrightarrow \qquad P_1(N) P_2(N) < 4.16\, N^{12/25} = 4.16\, N^{1/2 - 1/50}.
   $$
3. **Theorem 1.3 (Third-largest and general $j$-th largest prime factors):** For every integer $j$ with $3 \le j < \omega(N)$,
   $$
   P_j(N)^{4j + 1} < 16 j (j + 1)\, N^2 < 2^{4j + 1}\, N^2 \qquad \Longrightarrow \qquad P_j(N) < 2\, N^{\frac{2}{4j + 1}} = 2\, N^{\frac{1}{2j} - \frac{1}{2j(4j + 1)}}.
   $$
   In particular (unconditionally, since $\omega(N) \ge 10$ by Nielsen 2015, and already $\omega(N) \ge 5$ by Sylvester 1888):
   - $P_3(N)^{13} < 192\, N^2 \implies P_3(N) < 1.50\, N^{2/13} = 1.50\, N^{1/6 - 1/78}$,
   - $P_4(N)^{17} < 320\, N^2 \implies P_4(N) < 1.41\, N^{2/17} = 1.41\, N^{1/8 - 1/136}$.

| Quantity | Reference | Bound | Exponent | Decimal | Saving |
| :--- | :--- | :--- | ---: | ---: | ---: |
| $P_2(N)$ | Zelinsky (2019) | $(2N)^{1/5}$ | $1/5$ | `0.20000` | — |
| $P_2(N)$ | **Theorem 1.1 (this paper)** | **$1.62\, N^{4/21}$** | **$4/21$** | **`0.19048`** | **`-1/105`** |
| $P_1(N) P_2(N)$ | Zelinsky (2019) | $6^{1/4} N^{1/2}$ | $1/2$ | `0.50000` | — |
| $P_1(N) P_2(N)$ | **Theorem 1.2 (this paper)** | **$4.16\, N^{12/25}$** | **$12/25$** | **`0.48000`** | **`-1/50`** |
| $P_3(N)$ | Bibby–Vyncke–Zelinsky (2021) | $(2N)^{1/6}$ | $1/6$ | `0.16667` | — |
| $P_3(N)$ | **Theorem 1.3 ($j = 3$)** | **$1.50\, N^{2/13}$** | **$2/13$** | **`0.15385`** | **`-1/78`** |
| $P_4(N)$ | **Theorem 1.3 ($j = 4$)** | **$1.41\, N^{2/17}$** | **$2/17$** | **`0.11765`** | **`-1/136`** |
| $P_j(N)$ ($3 \le j < \omega(N)$) | **Theorem 1.3 (general $j$)** | **$2\, N^{2/(4j+1)}$** | **$\frac{2}{4j+1}$** | — | **$-\frac{1}{2j(4j+1)}$** |

Every inequality holds unconditionally for all odd primes $\ge 3$, requiring **zero external computational lower bounds** on small prime factors (such as Iannucci's $P_2(N) > 10^4$ or $P_3(N) > 100$).

## Repository Layout

```text
opn-prime-factors/
├── .github/workflows/verify.yml   # GitHub Actions CI (zero-float Python verifier + pure Lean 4 build & AxiomAudit)
├── .gitignore
├── LICENSE                        # MIT License
├── README.md
├── lean/
│   ├── lean-toolchain             # leanprover/lean4:v4.36.0
│   ├── lakefile.toml              # Zero external dependencies (pure Lean 4 core + Init)
│   ├── SecondLargestPrime.lean    # Complete 2,939-line self-contained Lean 4 proof (zero sorry)
│   └── AxiomAudit.lean            # Machine-enforced Lean.collectAxioms audit across all 20 headline declarations
├── paper/
│   ├── Makefile                   # Containerized TeX Live build (podman)
│   ├── main.bib                   # Primary-source verified bibliography
│   ├── main.tex                   # Standalone AMS LaTeX manuscript
│   └── main.pdf                   # Compiled PDF
└── src/
    └── verify_second_largest.py   # Standalone stdlib-only exact Fraction/integer verifier (zero floats)
```

## Pure Lean 4 Formalization (`lean/`)

`lean/SecondLargestPrime.lean` (2,939 lines) proves the entire theorem suite from scratch in **pure Lean 4 (`v4.36.0`, core + `Init` only — zero Mathlib, zero external libraries)**, starting from literal arithmetic definitions of `IsPrime`, `sigma`, and `IsOddPerfect`:

- `pow_le_pred_pow_add`, `abundancy_gap_step0`, `abundancy_gap_step1`, `abundancy_gap_step2` — exact integer telescoping and both-sign multi-step abundancy gaps (Lemmas 2.3–2.5).
- `zelinsky_lemma1` & `acquaah_konyagin_alpha1` — Zelinsky's mutual-divisibility lemma and Acquaah–Konyagin's $q^3 < 3N$ reduction (Lemmas 2.1–2.2).
- `case1_bounds`, `case2_bounds`, `case3_bounds`, `second_largest_and_product_bounds` — unified proof of `Q^21 < 24576 * N^4 ∧ (P * Q)^25 < 5^25 * N^12` (Theorems 1.1 & 1.2).
- `split_S_part`, `jth_largest_prime_bound`, `coeff_lt_two_pow`, `third_largest_prime_bound`, `fourth_largest_prime_bound` — proof of `R^(4*j + 1) < 16 * j * (j + 1) * N^2` and `16 * j * (j + 1) < 2^(4*j + 1)` for all $j \ge 3$ (Theorem 1.3).

(The clean integer constant $5^{25}$ in Theorem 1.2 is proved directly in Lean 4; the sharper constant $C_2 = \frac{1536^3 \cdot 3^{13}}{2} < 4.16^{25}$ is verified across all branches in exact rational arithmetic by `src/verify_second_largest.py`.)

## Quick Verification & Build Commands

### 1. Build the pure Lean 4 proof and run the machine-enforced axiom audit (~11 s, zero downloads)
```bash
(cd lean && lake build && lake env lean AxiomAudit.lean)
```
Prints:
```text
AxiomAudit PASSED: all 20 declarations depend strictly on [propext, Classical.choice, Quot.sound].
```

### 2. Run the standalone zero-float exact rational verifier and self-tests (Python 3 stdlib only)
```bash
python3 src/verify_second_largest.py --self-test
```
Checks Acquaah–Konyagin ($c = 0$ and $c \ge 1$), all branches and exact decimal brackets of Theorems 1.1–1.3 (including both the sharp constant $C_2$ and $5^{25}$), telescoping and both-sign abundancy gaps, Descartes' spoof ($3^2 \cdot 7^2 \cdot 11^2 \cdot 13^2 \cdot 22021$), all small-prime edge cases ($Q \ge 3$, $r_1 \ge 3$) and the Case 2b ($c = 1$) $t = 1$ subcase, plus adversarial boundary self-tests.

### 3. Build the LaTeX manuscript (via containerized TeX Live)
```bash
make -C paper pdf
make -C paper clean
```

## AI-Assistance Disclosure

Large-language-model AI coding and mathematical research assistants were used extensively during this project to explore proof strategies, check case splits, formalize the pure Lean 4 proof, write the standalone exact verifier, audit edge cases, and draft and edit the manuscript. Theorems 1.1–1.3 are formally proved in Lean 4 (`lean/AxiomAudit.lean`), all exact rational constants and branch comparisons are independently verified with zero floating-point arithmetic by `src/verify_second_largest.py`, external citations were checked against primary sources, and the author takes full responsibility for its mathematical correctness.
