# `opn-prime-factors`

[![Verify Proofs](https://github.com/batchatco/opn-prime-factors/actions/workflows/verify.yml/badge.svg)](https://github.com/batchatco/opn-prime-factors/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24917060.svg)](https://doi.org/10.5281/zenodo.24917060)

Elementary **power-saving upper bounds** on the second-largest, third-largest, and general $j$-th largest prime factors of an odd perfect number $N = p_1^{a_1} p_2^{a_2} \cdots p_k^{a_k}$ ($p_1 < \dots < p_k$, $P_j(N) := p_{k-j+1}$), formally verified **end-to-end in pure Lean 4** (`v4.36.0`, core + `Init` only, no external libraries, no `sorry`, no `native_decide`, no custom axioms) from literal arithmetic definitions—including Euler's theorem, $\omega(N) \ge 3$, the full Acquaah–Konyagin bound $P_1(N)^3 < 3N$, and the exact integer constants below.

**Manuscript:** Bradley Arthur Taylor, *Power-Saving Upper Bounds on the Second, Third, and $j$-th Largest Prime Factors of an Odd Perfect Number* (December 6, 2026) — [Zenodo Preprint (DOI: 10.5281/zenodo.24917060)](https://zenodo.org/records/24917060) · [local PDF](paper/main.pdf).

## Headline Results

For every odd perfect number $N$:

1. **Theorem 1.1 (Second-largest prime factor):**
   $$
   P_2(N)^{21} < 24{,}576\, N^4 \qquad \Longrightarrow \qquad P_2(N) < 1.62\, N^{4/21} = 1.62\, N^{1/5 - 1/105}.
   $$
2. **Theorem 1.2 (Product of the two largest prime factors):**
   $$
   \bigl(P_1(N) P_2(N)\bigr)^{25} < 2^{11} \cdot 3 \cdot 1536^3\, N^{12} < 4^{25}\, N^{12} \qquad \Longrightarrow \qquad P_1(N) P_2(N) < 3.42\, N^{12/25} = 3.42\, N^{1/2 - 1/50}.
   $$
3. **Theorem 1.3 (Third-largest and general $j$-th largest prime factors):** For every integer $j$ with $3 \le j < \omega(N)$,
   $$
   P_j(N)^{4j + 1} < 16 j (j + 1)\, N^2 < 2^{4j + 1}\, N^2 \qquad \Longrightarrow \qquad P_j(N) < 2\, N^{\frac{2}{4j + 1}} = 2\, N^{\frac{1}{2j} - \frac{1}{2j(4j + 1)}}.
   $$
   In particular (since $\omega(N) \ge 10$ by Nielsen 2015, already $\omega(N) \ge 5$ by Sylvester 1888):
   - $P_3(N)^{13} < 192\, N^2 \implies P_3(N) < 1.50\, N^{2/13} = 1.50\, N^{1/6 - 1/78}$,
   - $P_4(N)^{17} < 320\, N^2 \implies P_4(N) < 1.41\, N^{2/17} = 1.41\, N^{1/8 - 1/136}$.

| Quantity | Reference | Bound | Exponent | Decimal | Saving |
| :--- | :--- | :--- | ---: | ---: | ---: |
| $P_2(N)$ | Zelinsky (2019) | $(2N)^{1/5}$ | $1/5$ | `0.20000` | — |
| $P_2(N)$ | **Theorem 1.1 (this paper)** | **$1.62\, N^{4/21}$** | **$4/21$** | **`0.19048`** | **`-1/105`** |
| $P_1(N) P_2(N)$ | Zelinsky (2019) | $6^{1/4} N^{1/2}$ | $1/2$ | `0.50000` | — |
| $P_1(N) P_2(N)$ | **Theorem 1.2 (this paper)** | **$3.42\, N^{12/25}$** | **$12/25$** | **`0.48000`** | **`-1/50`** |
| $P_3(N)$ | Bibby–Vyncke–Zelinsky (2021, Thm. 2) | $(2N)^{1/6}$ | $1/6$ | `0.16667` | — |
| $P_3(N)$ | **Theorem 1.3 ($j = 3$)** | **$1.50\, N^{2/13}$** | **$2/13$** | **`0.15385`** | **`-1/78`** |
| $P_4(N)$ | Bibby–Vyncke–Zelinsky (2021, Thm. 2) | $(2N)^{1/8}$ | $1/8$ | `0.12500` | — |
| $P_4(N)$ | **Theorem 1.3 ($j = 4$)** | **$1.41\, N^{2/17}$** | **$2/17$** | **`0.11765`** | **`-1/136`** |
| $P_j(N)$ ($1 \le j \le \omega(N)$) | Bibby–Vyncke–Zelinsky (2021, Thm. 2) | $(2N)^{1/(2j)}$ | $\frac{1}{2j}$ | — | — |
| $P_j(N)$ ($3 \le j < \omega(N)$) | **Theorem 1.3 (general $j$)** | **$2\, N^{2/(4j+1)}$** | **$\frac{2}{4j+1}$** | — | **$-\frac{1}{2j(4j+1)}$** |

Because the new bounds carry larger multiplicative constants, they are strictly smaller numerically for $N > 4.27 \times 10^{15}$ ($P_2$), $N > 9.30 \times 10^{16}$ ($P_1 P_2$), and $N > T_j := (4 j(j+1))^{2j} / 2$ ($P_j$, with $T_3 \approx 6.12 \times 10^9$ and $T_{151} \approx 3.08 \times 10^{1498} < 10^{1500} < 1.42 \times 10^{1510} \approx T_{152}$). Thus Ochem and Rao's $N > 10^{1500}$ guarantees strictly smaller numerical bounds for Theorems 1.1–1.2 and for every admissible rank $3 \le j \le 151$ of Theorem 1.3 (while the exponent improves for every $3 \le j < \omega(N)$). No computational lower bounds on small prime factors (such as $P_2(N) > 10^4$) are used anywhere in the proof.

## Repository Layout

```text
opn-prime-factors/
├── .github/workflows/verify.yml   # GitHub Actions CI (pure Lean 4 build & AxiomAudit + zero-float decimal checker)
├── .gitignore
├── LICENSE                        # MIT License
├── README.md
├── lean/
│   ├── lean-toolchain             # leanprover/lean4:v4.36.0
│   ├── lakefile.toml              # Zero external dependencies (pure Lean 4 core + Init)
│   ├── SecondLargestPrime.lean    # Core 2,846-line proof (abundancy gaps, Zelinsky Lemma 1, AK α=1, case splits, C₂)
│   ├── Unconditional.lean         # 1,147-line end-to-end layer (primeFactors, Euler's theorem, ω≥3, full AK, Theorems 1.1–1.3)
│   └── AxiomAudit.lean            # Machine-enforced Lean.collectAxioms audit across all 31 headline declarations
├── paper/
│   ├── Makefile                   # Containerized TeX Live build (podman)
│   ├── main.bib                   # Primary-source verified bibliography
│   ├── main.tex                   # Standalone AMS LaTeX manuscript
│   └── main.pdf                   # Compiled PDF
└── src/
    └── verify_second_largest.py   # Standalone stdlib-only exact Fraction checker for decimal brackets & Table 2
```

## End-to-End Pure Lean 4 Formalization (`lean/`)

`lean/SecondLargestPrime.lean` (2,846 lines) and `lean/Unconditional.lean` (1,147 lines) prove Theorems 1.1–1.3 completely end-to-end in **pure Lean 4 (`v4.36.0`, core + `Init` only — no Mathlib or external libraries)**, starting from literal arithmetic definitions (`IsPrime`, `sigma`, `IsOddPerfect`, `primeFactors`, `omega`, `kthLargestPrime`):

```lean
theorem theorem_1_1_second_largest_prime {N : Nat} (hperf : IsOddPerfect N) :
    kthLargestPrime N 2 ^ 21 < 24576 * N ^ 4

theorem theorem_1_2_top_two_product {N : Nat} (hperf : IsOddPerfect N) :
    (kthLargestPrime N 1 * kthLargestPrime N 2) ^ 25 < C2_sharp * N ^ 12

theorem theorem_1_3_jth_largest_prime {N j : Nat} (hperf : IsOddPerfect N)
    (hj : 3 ≤ j) (hj_lt : j < omega N) :
    kthLargestPrime N j ^ (4 * j + 1) < 16 * j * (j + 1) * N ^ 2 ∧
    kthLargestPrime N j ^ (4 * j + 1) < 2 ^ (4 * j + 1) * N ^ 2
```
where `C2_sharp = 22265110462464` (`C2_sharp_eq : C2_sharp = 2 ^ 11 * 3 * 1536 ^ 3`). The named specializations `theorem_1_3_third_largest` ($j = 3$) and `theorem_1_3_fourth_largest` ($j = 4$) take `4 ≤ omega N` and `5 ≤ omega N` as explicit hypotheses (supplied in the paper by Sylvester's $\omega(N) \ge 5$).

## Quick Verification & Build Commands

### 1. Build the pure Lean 4 proof and run the machine-enforced axiom audit (~12 s, zero downloads)
```bash
(cd lean && lake build && lake env lean AxiomAudit.lean)
```
Prints:
```text
AxiomAudit PASSED: all 31 declarations depend strictly on [propext, Classical.choice, Quot.sound].
```

### 2. Run the standalone zero-float exact rational checker (Python 3 stdlib only)
```bash
python3 src/verify_second_largest.py --self-test
```
Checks all exact decimal brackets, every rounded $K^{1/a}$ entry in Table 2, the crossover thresholds in Remark 1, Descartes' spoof ($3^2 \cdot 7^2 \cdot 11^2 \cdot 13^2 \cdot 22021$), small-prime edge cases, and adversarial boundary self-tests.

### 3. Build the LaTeX manuscript (via containerized TeX Live)
```bash
make -C paper pdf
make -C paper clean
```

## Citation

```bibtex
@misc{Taylor2026OPNPrimeFactors,
  author       = {Taylor, Bradley Arthur},
  title        = {Power-Saving Upper Bounds on the Second, Third, and $j$-th Largest Prime Factors of an Odd Perfect Number},
  month        = dec,
  year         = 2026,
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.24917060},
  url          = {https://doi.org/10.5281/zenodo.24917060}
}
```

## AI-Assistance Disclosure

Large-language-model AI coding and mathematical research assistants were used extensively during this project to explore proof strategies, check case splits, formalize the Lean 4 proof, write the exact-rational decimal checker, audit edge cases, and draft and edit the manuscript. Theorems 1.1–1.3 (including Euler's theorem, the Acquaah–Konyagin bound, and the integer constant $C_2 = 2^{11} \cdot 3 \cdot 1536^3$) are formally proved end-to-end in Lean 4 (`lean/AxiomAudit.lean`; the $j = 3, 4$ specializations take $\omega(N) \ge 4, 5$ explicitly), all displayed decimal entries in Tables 1–2 and Remark 1 crossover thresholds are verified in exact rational arithmetic by `src/verify_second_largest.py`, external citations were checked against primary sources, and the author takes full responsibility for the mathematical correctness of the work.
