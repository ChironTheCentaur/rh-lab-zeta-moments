/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/DensityJensen.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import Mathlib.Analysis.Complex.JensenFormula
public import Zeta23.Statement



/-!
# Jensen's formula as a zero count bounded by a circle average

`sum_divisor_mul_log_le`: if `f` is analytic on `|z − c| ≤ R` and `f(c) ≠ 0`, then for `0 < r < R`
the number of zeros of `f` in `|z − c| ≤ r`, with multiplicity, times `log(R/r)` is at most
`(1/2π) ∫ log|f(c + Re^{iθ})| dθ − log|f(c)|`. This is Mathlib's `AnalyticOnNhd.sum_divisor_le`
with its bound `log M` on the circle average replaced by the circle average itself (the proof is
Mathlib's, from `AnalyticOnNhd.circleAverage_log_norm`).

`sum_zeroMult_le_finsum_divisor`: a finite set of points of `|z − c| ≤ r` carries at most the
divisor's total mass, with `zeroMult = (analyticOrderAt riemannZeta ·).toNat` (zeta23).
-/

@[expose] public section

open Filter MeromorphicOn MeasureTheory Metric Real Set

noncomputable section

namespace LeanClassics.Density

/-- **Jensen's inequality with the circle average kept.** -/
theorem sum_divisor_mul_log_le {c : ℂ} {r R : ℝ} {f : ℂ → ℂ} (r_pos : 0 < r) (r_lt_R : r < R)
    (h₁f : AnalyticOnNhd ℂ f (closedBall c R)) (h₂f : f c ≠ 0) :
    (∑ᶠ u, (divisor f (closedBall c r) u : ℝ)) * Real.log (R / r) ≤
      circleAverage (fun x ↦ Real.log ‖f x‖) c R - Real.log ‖f c‖ := by
  have hR : 0 < R := r_pos.trans r_lt_R
  have hRa : |R| = R := abs_of_pos hR
  have hra : |r| = r := abs_of_pos r_pos
  have h₁f' : AnalyticOnNhd ℂ f (closedBall c |R|) := by rwa [hRa]
  rw [finsum_mul]
  have jensen := h₁f'.circleAverage_log_norm hR.ne' h₂f
  rw [jensen]
  have key : ∑ᶠ u, (divisor f (closedBall c r) u : ℝ) * Real.log (R / r) ≤
      ∑ᶠ u, ((divisor f (closedBall c |R|)) u) * Real.log (R * ‖c - u‖⁻¹) := by
    refine finsum_le_finsum' ?_ ?_ fun u ↦ ?_
    · exact (divisor f (closedBall c r)).finiteSupport (isCompact_closedBall ..) |>.subset
        fun _ _ ↦ (by simp_all)
    · exact (divisor f (closedBall c |R|)).finiteSupport (isCompact_closedBall ..) |>.subset
        fun _ _ ↦ (by simp_all)
    · by_cases h1 : u ∈ closedBall c |R|
      · by_cases h2 : u ∈ closedBall c r
        · have h2' : u ∈ closedBall c |r| := by rwa [hra]
          rw [(h₁f.mono (closedBall_subset_closedBall r_lt_R.le)).divisor_apply h2,
            h₁f'.divisor_apply h1]
          by_cases! h3 : u = c
          · rw [h3, (h₁f c (by simp [hR.le])).analyticOrderAt_eq_zero.mpr h₂f]
            simp
          have hcu : 0 < ‖c - u‖ := by simpa [sub_eq_zero] using h3.symm
          have hle : R / r ≤ R * ‖c - u‖⁻¹ := by
            rw [← div_eq_mul_inv]
            apply div_le_div_of_nonneg_left hR.le hcu
            simpa [mem_closedBall, dist_eq_norm'] using h2
          have hnn : (0 : ℝ) ≤ (((analyticOrderAt f u).map (↑)).untop₀ : ℤ) := by
            have := (h₁f.mono (closedBall_subset_closedBall r_lt_R.le)).divisor_nonneg u
            rw [(h₁f.mono (closedBall_subset_closedBall r_lt_R.le)).divisor_apply h2] at this
            exact_mod_cast this
          exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hR r_pos) hle) hnn
        · simp only [h2, not_false_eq_true, Function.locallyFinsuppWithin.apply_eq_zero_of_notMem,
            Int.cast_zero, zero_mul]
          refine mul_nonneg (mod_cast h₁f'.divisor_nonneg ..) ?_
          apply Real.log_nonneg
          simp only [mem_closedBall, dist_eq_norm', not_le] at h1 h2
          have : 0 < ‖c - u‖ := r_pos.trans h2
          rw [← div_eq_mul_inv, le_div_iff₀ this, one_mul]
          rwa [hRa] at h1
      · have : u ∉ closedBall c r := by
          intro h
          exact h1 ((closedBall_subset_closedBall (by rw [hRa]; exact r_lt_R.le)) h)
        simp [h1, this]
  linarith

open Zeta23 in
/-- A finite set of points of a closed disc, weighted by `zeroMult`, is bounded by the divisor of
`ζ` on the disc. -/
theorem sum_zeroMult_le_finsum_divisor {c : ℂ} {r : ℝ}
    (hζ : AnalyticOnNhd ℂ riemannZeta (closedBall c r)) (F : Finset ℂ)
    (hF : ∀ u ∈ F, u ∈ closedBall c r) :
    ∑ u ∈ F, (zeroMult u : ℝ) ≤ ∑ᶠ u, (divisor riemannZeta (closedBall c r) u : ℝ) := by
  set D := divisor riemannZeta (closedBall c r)
  have hfin : (Function.support fun u => (D u : ℝ)).Finite :=
    (D.finiteSupport (isCompact_closedBall c r)).subset fun u hu => by
      simp only [Function.mem_support, ne_eq, Int.cast_eq_zero] at hu ⊢; exact hu
  have hD : ∀ u ∈ F, (zeroMult u : ℝ) = (D u : ℝ) := fun u hu => by
    simp only [D, hζ.divisor_apply (hF u hu), zeroMult]
    cases analyticOrderAt riemannZeta u <;> simp
  have hnn : ∀ u, (0 : ℝ) ≤ (D u : ℝ) := fun u => by
    exact_mod_cast hζ.divisor_nonneg u
  rw [finsum_eq_sum_of_support_subset (s := F ∪ hfin.toFinset) _
    (fun u hu => Finset.mem_union_right _ (hfin.mem_toFinset.mpr hu))]
  calc ∑ u ∈ F, (zeroMult u : ℝ) = ∑ u ∈ F, (D u : ℝ) := Finset.sum_congr rfl hD
    _ ≤ ∑ u ∈ F ∪ hfin.toFinset, (D u : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun u _ _ => hnn u

end LeanClassics.Density
