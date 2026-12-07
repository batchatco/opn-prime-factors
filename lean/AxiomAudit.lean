import Lean
import SecondLargestPrime

/-!
# Machine-Enforced Axiom Audit for `SecondLargestPrime`

Verifies via `Lean.collectAxioms` that every headline theorem in `SecondLargestPrime`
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
  [ -- Section 1–2: Telescoping & Multi-Step Abundancy-Gap Lemmas (Lemmas 2.1–2.3)
    `SecondLargestPrime.pow_le_pred_pow_add,
    `SecondLargestPrime.proper_divisor_deficient,
    `SecondLargestPrime.component_extract_prime,
    `SecondLargestPrime.component_extract_two,
    `SecondLargestPrime.abundancy_gap_step0,
    `SecondLargestPrime.abundancy_gap_step1,
    `SecondLargestPrime.abundancy_gap_step2,
    -- Section 3: Zelinsky Lemma 1 & Acquaah–Konyagin α = 1 Reduction (Lemmas 1.1–1.2)
    `SecondLargestPrime.zelinsky_lemma1,
    `SecondLargestPrime.acquaah_konyagin_alpha1,
    -- Section 4–5: Theorems 1 & 2 (Second-Largest Prime Factor & Top-Two Product)
    `SecondLargestPrime.two_factor_supply_gap,
    `SecondLargestPrime.one_factor_supply_gap,
    `SecondLargestPrime.case1_bounds,
    `SecondLargestPrime.case2_bounds,
    `SecondLargestPrime.case3_bounds,
    `SecondLargestPrime.second_largest_and_product_bounds,
    -- Section 6: Theorem 3 (Third-Largest and All j-th Largest Prime Factors, j ≥ 3)
    `SecondLargestPrime.split_S_part,
    `SecondLargestPrime.jth_largest_prime_bound,
    `SecondLargestPrime.coeff_lt_two_pow,
    `SecondLargestPrime.third_largest_prime_bound,
    `SecondLargestPrime.fourth_largest_prime_bound ]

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
