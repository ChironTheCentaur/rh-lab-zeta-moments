/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/ZetaLowerBound.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import Mathlib



/-!
# For `σ > 1`, `|ζ(σ + it)| ≥ ζ(2σ)/ζ(σ)`

`norm_zeta_two_mul_le`: for `σ > 1` and real `t`, `|ζ(2σ)| ≤ |ζ(σ + it)| |ζ(σ)|`, so
`div_le_norm_zeta`: `|ζ(2σ)|/|ζ(σ)| ≤ |ζ(σ + it)|`. With `ZetaNearReal.norm_zeta_le` this brackets
`|ζ(σ + it)|` between `ζ(2σ)/ζ(σ)` and `ζ(σ)`.

Proof. Euler factors: with `x = p^{−σ} < 1`, `|1 − p^{−σ−it}| ≤ 1 + x`, so
`|1 − p^{−2σ}|⁻¹ = 1/(1 − x²) ≤ |1 − p^{−σ−it}|⁻¹ (1 − x)⁻¹`; multiply over `p < n` and let
`n → ∞` (Mathlib's `riemannZeta_eulerProduct`).
-/

@[expose] public section

open Complex Real Set Filter Topology

noncomputable section

namespace LeanClassics.ZetaLowerBound

/-- One Euler factor. -/
lemma factor_le {p : ℕ} (hp : 2 ≤ p) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    ‖(1 - (p : ℂ) ^ (-((2 * σ : ℝ) : ℂ)))⁻¹‖ ≤
      ‖(1 - (p : ℂ) ^ (-((σ : ℂ) + t * I)))⁻¹‖ * ‖(1 - (p : ℂ) ^ (-(σ : ℂ)))⁻¹‖ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  set x : ℝ := (p : ℝ) ^ (-σ) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos hp0 _
  have hx1 : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have hcast : ∀ y : ℝ, (p : ℂ) ^ ((y : ℝ) : ℂ) = (((p : ℝ) ^ y : ℝ) : ℂ) := by
    intro y
    rw [Complex.ofReal_cpow hp0.le]; push_cast; ring_nf
  have e1 : (p : ℂ) ^ (-(σ : ℂ)) = (x : ℂ) := by
    rw [← Complex.ofReal_neg, hcast]
  have e2 : (p : ℂ) ^ (-((2 * σ : ℝ) : ℂ)) = ((x ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, hcast, hx, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    congr 2; push_cast; ring
  have hnorm : ‖(p : ℂ) ^ (-((σ : ℂ) + t * I))‖ = x := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega)]
    simp [hx]
  rw [e1, e2, norm_inv, norm_inv, norm_inv]
  have h1 : ‖(1 : ℂ) - ((x ^ 2 : ℝ) : ℂ)‖ = 1 - x ^ 2 := by
    rw [show (1 : ℂ) - ((x ^ 2 : ℝ) : ℂ) = ((1 - x ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by nlinarith)]
  have h2 : ‖(1 : ℂ) - (x : ℂ)‖ = 1 - x := by
    rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have h3 : ‖1 - (p : ℂ) ^ (-((σ : ℂ) + t * I))‖ ≤ 1 + x := by
    calc ‖1 - (p : ℂ) ^ (-((σ : ℂ) + t * I))‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-((σ : ℂ) + t * I))‖ :=
          norm_sub_le _ _
      _ = 1 + x := by rw [norm_one, hnorm]
  have h4 : 0 < ‖1 - (p : ℂ) ^ (-((σ : ℂ) + t * I))‖ := by
    have : (p : ℂ) ^ (-((σ : ℂ) + t * I)) ≠ 1 := by
      intro h
      have := congrArg norm h
      rw [hnorm, norm_one] at this
      linarith
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm this))
  rw [h1, h2]
  have hA : (1 + x)⁻¹ ≤ ‖1 - (p : ℂ) ^ (-((σ : ℂ) + t * I))‖⁻¹ := inv_anti₀ h4 h3
  have hB : (1 - x ^ 2)⁻¹ = (1 + x)⁻¹ * (1 - x)⁻¹ := by
    rw [← mul_inv]; congr 1; ring
  rw [hB]
  exact mul_le_mul_of_nonneg_right hA (inv_nonneg.mpr (by linarith))

/-- **`|ζ(2σ)| ≤ |ζ(σ + it)| |ζ(σ)|` for `σ > 1`.** -/
theorem norm_zeta_two_mul_le {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖riemannZeta ((2 * σ : ℝ) : ℂ)‖ ≤
      ‖riemannZeta ((σ : ℂ) + t * I)‖ * ‖riemannZeta (σ : ℂ)‖ := by
  have h2 := (riemannZeta_eulerProduct (s := ((2 * σ : ℝ) : ℂ)) (by simp; linarith)).norm
  have h1 := (riemannZeta_eulerProduct (s := (σ : ℂ) + t * I) (by simpa using hσ)).norm
  have h0 := (riemannZeta_eulerProduct (s := (σ : ℂ)) (by simpa using hσ)).norm
  refine le_of_tendsto_of_tendsto' h2 (h1.mul h0) fun n => ?_
  simp only [norm_prod]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) fun p hp => ?_
  have hpp := (Nat.mem_primesBelow.mp hp).2
  exact factor_le hpp.two_le (by linarith) t

/-- **`ζ(2σ)/ζ(σ) ≤ |ζ(σ + it)|` for `σ > 1`.** -/
theorem div_le_norm_zeta {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖riemannZeta ((2 * σ : ℝ) : ℂ)‖ / ‖riemannZeta (σ : ℂ)‖ ≤
      ‖riemannZeta ((σ : ℂ) + t * I)‖ := by
  have hne : riemannZeta (σ : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by simpa using hσ)
  rw [div_le_iff₀ (norm_pos_iff.mpr hne)]
  exact norm_zeta_two_mul_le hσ t

end LeanClassics.ZetaLowerBound
