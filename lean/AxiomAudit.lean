import Lean
import SecondLargestPrime
import Unconditional
import TopThreeAndLinear

/-!
# Machine-Enforced Axiom Audit for `SecondLargestPrime`, `Unconditional`, and `TopThreeAndLinear`

Verifies via `Lean.collectAxioms` that every audited theorem and lemma across all three modules
exists in the environment and depends **strictly** on Lean's three standard foundational axioms
``[`propext, `Classical.choice, `Quot.sound]``, failing elaboration with an error if any
declaration introduces `sorryAx`, `Lean.ofReduceBool` / `native_decide`, or any custom axiom.

Run with:
```bash
lake env lean AxiomAudit.lean
```
-/

open Lean Elab Command

private def allowedAxioms : List Name :=
  [`propext, `Classical.choice, `Quot.sound]

private def auditedDecls : List Name :=
  [ -- Lemmas 2.1–2.2: Zelinsky Lemma 1 & Acquaah–Konyagin
    `SecondLargestPrime.zelinsky_lemma1,
    `SecondLargestPrime.acquaah_konyagin_alpha1,
    -- Lemmas 2.3–2.5: Telescoping & Multi-Step Abundancy-Gap Lemmas
    `SecondLargestPrime.pow_le_pred_pow_add,
    `SecondLargestPrime.proper_divisor_deficient,
    `SecondLargestPrime.component_extract_prime,
    `SecondLargestPrime.component_extract_two,
    `SecondLargestPrime.abundancy_gap_step0,
    `SecondLargestPrime.abundancy_gap_step1,
    `SecondLargestPrime.abundancy_gap_step2,
    -- Sections 3–4: Case Analyses & Constant C₂ = 2^11 * 3 * 1536^3
    `SecondLargestPrime.C2_sharp_eq,
    `SecondLargestPrime.C2_sharp_lt_four_pow,
    `SecondLargestPrime.two_factor_supply_gap,
    `SecondLargestPrime.one_factor_supply_gap,
    `SecondLargestPrime.case1_bounds,
    `SecondLargestPrime.case2_bounds,
    `SecondLargestPrime.case3_bounds,
    `SecondLargestPrime.second_largest_and_product_bounds,
    -- Section 5: Unified Theorem 1.3 Core
    `SecondLargestPrime.jth_largest_prime_bound,
    `SecondLargestPrime.coeff_lt_two_pow,
    `SecondLargestPrime.third_largest_prime_bound,
    `SecondLargestPrime.fourth_largest_prime_bound,
    -- Unconditional.lean: Factorization, Euler's Theorem, ω(N) ≥ 3, Full Acquaah–Konyagin
    `SecondLargestPrime.eq_blockProd_primeFactors,
    `SecondLargestPrime.euler_odd_perfect,
    `SecondLargestPrime.omega_ge_three,
    `SecondLargestPrime.acquaah_konyagin_unconditional,
    -- Completely Unconditional Headline Theorems 1.1, 1.2 (sharp C₂), and 1.3
    `SecondLargestPrime.theorems_1_1_and_1_2_unconditional,
    `SecondLargestPrime.theorem_1_1_second_largest_prime,
    `SecondLargestPrime.theorem_1_2_top_two_product,
    `SecondLargestPrime.theorem_1_3_jth_largest_prime,
    `SecondLargestPrime.theorem_1_3_third_largest,
    `SecondLargestPrime.theorem_1_3_fourth_largest,
    -- TopThreeAndLinear.lean: v2 Unconditional Upgrades (ω(N) ≥ 4, Linear 1/(2j+1), Top-Three 14/25)
    `SecondLargestPrime.omega_ge_four,
    `SecondLargestPrime.bernoulli_nat,
    `SecondLargestPrime.sigmaPow_split,
    `SecondLargestPrime.sigma_odd_of_odd_square,
    `SecondLargestPrime.jth_largest_prime_linear_bound,
    `SecondLargestPrime.linear_coeff_lt_two_pow,
    `SecondLargestPrime.theorem_1_3_linear_jth_largest_prime,
    `SecondLargestPrime.theorem_1_3_third_largest_linear,
    `SecondLargestPrime.theorem_1_3_fourth_largest_linear,
    `SecondLargestPrime.C3_75_sharp_lt_five_pow,
    `SecondLargestPrime.theorem_1_4_top_three_product ]

#eval show CommandElabM Unit from do
  let env ← getEnv
  for decl in auditedDecls do
    if !env.contains decl then
      throwError "AxiomAudit: declaration '{decl}' not found in environment"
    let axioms := (← Lean.collectAxioms decl).toList
    let bad := axioms.filter fun ax => !allowedAxioms.contains ax
    if !bad.isEmpty then
      throwError "AxiomAudit: '{decl}' uses disallowed axioms: {bad}"
  IO.println s!"AxiomAudit PASSED: all {auditedDecls.length} declarations depend strictly on {allowedAxioms}."
