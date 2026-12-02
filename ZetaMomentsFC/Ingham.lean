/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/zeta_moments_fc/ZetaMomentsFC/Ingham.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
The formal-conjectures statement of `moment_isEquiv₂` in this file is copied verbatim from google-deepmind/formal-conjectures, FormalConjectures/Paper/RiemannZetaMoments.lean at
commit ea8e3e19 (Copyright The Formal Conjectures Authors, Apache License, Version 2.0).
-/
module

public import ZetaMomentsFC.Main
public import ZetaMomentsFC.InghamReduction
public import ZetaMomentsFC.DivisorFourth
public import ZetaMomentsFC.DivisorMeanValue
public import ZetaMomentsFC.CrossTerm
public import ZetaMomentsFC.MellinWeight
public import ZetaMomentsFC.SmoothedAFE



/-!
# Ingham (1926) in formal-conjectures' wording

`RiemannZetaMoments.moment_isEquiv₂`: `(1/T) ∫_0^T |ζ(1/2 + it)|⁴ dt ∼ (1 / (2 π²)) (log T)⁴` as `T → ∞`.

The `open` lines, `namespace`, and conclusion type below are copied verbatim from
google-deepmind/formal-conjectures, `FormalConjectures/Paper/RiemannZetaMoments.lean` (commit `ea8e3e198ded`, line 83;
Apache-2.0, The Formal Conjectures Authors), where `moment_isEquiv₂` is `category research solved` with proof `sorry`;
`moment` is copied verbatim in `ZetaMomentsFC/Main.lean`. `controls/zeta_moments_fc_fidelity.py` checks the copy token
for token against the pinned commit.

Rung 1 reduces the statement to four named `Prop`s in `ZetaMomentsFC/InghamReduction.lean`
(`DivisorSqHarmonicAsymp`, `DivisorDirichletMeanValue`, `DivisorCrossTermBound`, `SmoothedZetaSqL2`); rungs 2–4 prove
them (`DivisorFourth`, `DivisorMeanValue`, `CrossTerm`, `MellinWeight`, `SmoothedAFE`), and rung 5 below applies the
reduction to those proofs, so the FC statement holds with no hypotheses.
-/

@[expose] public section

open Complex Filter Real
open scoped Asymptotics Nat

namespace RiemannZetaMoments

/-- The asymptotic behaviour of the second moment of the Riemann zeta function was proved by
Ingham [In26], where $c_2 = 1/(2\pi^2)$ (rung 1: reduced to four named `Prop` hypotheses). -/
theorem moment_isEquiv₂_of_hypotheses
    (h_div : InghamR1.DivisorSqHarmonicAsymp)
    (h_mv : InghamR1.DivisorDirichletMeanValue)
    (h_cross : InghamR1.DivisorCrossTermBound)
    (h_afe : InghamR1.SmoothedZetaSqL2) :
    moment 2 ~[atTop] fun T ↦ (1 / (2 * π ^ 2)) * T.log ^ 4 := by
  exact InghamR1.moment_isEquiv₂_of_hypotheses_aux h_div h_mv h_cross h_afe

/-- The asymptotic behaviour of the second moment of the Riemann zeta function was proved by
Ingham [In26], where $c_2 = 1/(2\pi^2)$. -/
theorem moment_isEquiv₂ : moment 2 ~[atTop] fun T ↦ (1 / (2 * π ^ 2)) * T.log ^ 4 := by
  exact moment_isEquiv₂_of_hypotheses
    InghamR2.divisorSqHarmonicAsymp
    InghamR3a.divisorDirichletMeanValue
    InghamR3b.divisorCrossTermBound
    (InghamR4b.smoothedZetaSqL2
      (fun hN => InghamR3a.sum_sigma_zero_sq_le hN)
      ⟨fun {_} hσ {_} hx => InghamR4a.W_eq_line hσ hx,
       fun hx => InghamR4a.W_sub_one_eq_line hx,
       InghamR4a.norm_W_le_inv_cube⟩
      InghamR2.divisorSqHarmonicAsymp)

end RiemannZetaMoments
