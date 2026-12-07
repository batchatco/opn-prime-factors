import Lean
import SecondLargestPrime
import Unconditional

/-!
# Machine-Enforced Axiom Audit for `SecondLargestPrime` and `Unconditional`

Verifies via `Lean.collectAxioms` that every headline theorem across both modules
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
    -- Sections 3–4: Case Analyses & Sharp Constant C₂ = 1536^3 * 3^13 / 2
    `SecondLargestPrime.C2_sharp_eq,
    `SecondLargestPrime.C2_sharp_lt_five_pow,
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
    `SecondLargestPrime.theorem_1_3_fourth_largest ]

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
