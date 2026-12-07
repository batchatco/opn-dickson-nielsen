import Lean
import Foundation
import PhaseAmplification
import PrimePowerSqueeze
import DicksonNielsen

/-!
# Machine-Enforced Axiom Audit for `opn-dickson-nielsen`

Verifies via `Lean.collectAxioms` that every headline theorem and core lemma across
`Foundation`, `PhaseAmplification`, `PrimePowerSqueeze`, and `DicksonNielsen` exists in
the environment and depends **strictly** on Lean's three standard foundational axioms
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
  [ -- Foundation.lean: Arithmetic, Factorization, Euler's Theorem, ω(N) ≥ 3
    `DicksonNielsen.sigma_mul_coprime,
    `DicksonNielsen.sigma_prime_pow,
    `DicksonNielsen.eq_blockProd_primeFactors,
    `DicksonNielsen.euler_odd_perfect,
    `DicksonNielsen.omega_ge_three,
    -- PhaseAmplification.lean: Lemma 1 (Pure-Nat Weighted AM-GM, Abel Summation, Fermat Sequence)
    `DicksonNielsen.pow_weighted_amgm_nat,
    `DicksonNielsen.amgm_ratio_pow,
    `DicksonNielsen.karamata_prod_lt,
    `DicksonNielsen.phase_amplification,
    `DicksonNielsen.phase_amplification_le_B,
    -- PrimePowerSqueeze.lean: Lemma 2 (Paired Direct + Dual Odd-Parity Congruences)
    `DicksonNielsen.prime_power_squeeze,
    -- DicksonNielsen.lean: Unimodal Bounds, Telescoping Ratio Bound, State Machine, Headline Theorems
    `DicksonNielsen.bernoulli_nat_sub,
    `DicksonNielsen.up_step_d_bound,
    `DicksonNielsen.two_term_y_bound,
    `DicksonNielsen.unimodal_half,
    `DicksonNielsen.unimodal_two_sevenths,
    `DicksonNielsen.unimodal_three_sevenths,
    `DicksonNielsen.odd_cube_telescope_step,
    `DicksonNielsen.odd_cubes_prod_lt,
    `DicksonNielsen.final_up_ratio_lt_11_10,
    `DicksonNielsen.state_ratio_eq,
    `DicksonNielsen.state_A_ne_B,
    `DicksonNielsen.alternating_to_final_up,
    `DicksonNielsen.final_up_mid_ind,
    `DicksonNielsen.final_up_last_step,
    `DicksonNielsen.dickson_nielsen_seven_eighths,
    `DicksonNielsen.dickson_nielsen_pow8 ]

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
