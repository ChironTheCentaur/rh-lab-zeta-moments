/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/ZeroDensity.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import LeanClassics.DensityJensen
public import LeanClassics.DensityMeanSquare
public import LeanClassics.ZetaLowerBound
public import Zeta23.Statement.SeamClosed



/-!
# Bohr–Landau (1914): `N(σ, T) = O(T)` for every `σ > 1/2`

`Nsigma σ T₁ T₂` counts, with multiplicity, the zeros `ρ` of `ζ` in the critical strip with
`T₁ < Im ρ ≤ T₂` and `Re ρ ≥ σ` (zeta23's `zerosIn`, `zeroMult`, i.e. Mathlib's `riemannZeta` and
`analyticOrderAt`).

`bohr_landau`: for `σ > 1/2` there is `C` with `N(σ; 0, T) ≤ C T` for all `T ≥ 3`.

Proof. Fix `1/2 < σ₀ ≤ 1`, `δ = σ₀ − 1/2`, and the discs centred at `c_t = 2 + it` of radii
`r = 3/2 − 2δ/3 < R = 3/2 − δ/3`. A zero with `Re ρ ≥ σ₀` and `|Im ρ − t| ≤ h = δ/3` lies in the
small disc, since `(2 − σ₀)² + h² ≤ r²`. Jensen (`sum_divisor_mul_log_le`) with
`log(R/r) ≥ L = 2δ/9`, `log x ≤ x²/2` and `|ζ(2 + it)| ≥ 1/6` gives, for `t ≥ 2`,
`L · #{ρ : Re ρ ≥ σ₀, |Im ρ − t| ≤ h} ≤ (1/2π) ∫ |ζ(c_t + Re^{iθ})|²/2 dθ + log 6`.
Integrating over `t ∈ [3 − h, T + h]`, each zero with `3 < Im ρ ≤ T` is counted on a set of
measure `2h`. Swapping the `t` and `θ` integrals (Fubini on a compact rectangle), each `θ` gives a
vertical line `Re s = 2 + R cos θ ∈ [1/2 + δ/3, 4]`, where the mean square
(`integral_norm_sq_zeta_le`) is `O(T)`.
-/

@[expose] public section

open Complex Real Set MeasureTheory Filter Metric
open Zeta23 MeromorphicOn

noncomputable section

namespace LeanClassics.Density

/-- `N(σ; T₁, T₂)`: zeros of `ζ` in the critical strip with `T₁ < Im ρ ≤ T₂` and `Re ρ ≥ σ`,
counted with multiplicity. -/
def Nsigma (σ T₁ T₂ : ℝ) : ℕ := ∑ᶠ ρ ∈ zerosIn T₁ T₂ ∩ {ρ | σ ≤ ρ.re}, zeroMult ρ

lemma norm_zeta_two_add_ge (t : ℝ) : 1 / 6 ≤ ‖riemannZeta (2 + t * I)‖ := by
  have h := LeanClassics.ZetaLowerBound.div_le_norm_zeta (σ := 2) (by norm_num) t
  have h4 := LeanClassics.ZetaRealBounds.one_div_sub_one_le_norm_zeta (σ := 4) (by norm_num)
  have h2 := LeanClassics.ZetaRealBounds.norm_zeta_le_div_sub_one (σ := 2) (by norm_num)
  have e4 : (((2 * 2 : ℝ)) : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
  rw [e4] at h
  have e2 : ((2 : ℝ) : ℂ) = 2 := by norm_num
  rw [e2] at h h2
  have hpos : 0 < ‖riemannZeta 2‖ := by
    rw [norm_pos_iff]; exact riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  have : 1 / 6 ≤ ‖riemannZeta ((4 : ℝ) : ℂ)‖ / ‖riemannZeta 2‖ := by
    rw [le_div_iff₀ hpos]; norm_num at h4 h2 ⊢; nlinarith
  linarith

lemma analyticOnNhd_zeta {S : Set ℂ} (h : ∀ z ∈ S, z ≠ 1) : AnalyticOnNhd ℂ riemannZeta S :=
  fun z hz => DifferentiableOn.analyticAt (s := {w | w ≠ 1})
    (fun _ hw => (differentiableAt_riemannZeta hw).differentiableWithinAt)
    (isOpen_ne.mem_nhds (h z hz))

lemma ne_one_of_mem_closedBall {t R : ℝ} (ht : 2 ≤ t) (hR : R ≤ 3 / 2) {z : ℂ}
    (hz : z ∈ closedBall (2 + t * I) R) : z ≠ 1 := by
  intro h1
  rw [h1, mem_closedBall, dist_eq_norm] at hz
  have := Complex.abs_im_le_norm (1 - (2 + t * I))
  simp at this
  rw [abs_of_nonneg (by linarith)] at this
  linarith

lemma circleMap_eq (t R θ : ℝ) :
    circleMap (2 + t * I) R θ =
      ((2 + R * Real.cos θ : ℝ) : ℂ) + ((t + R * Real.sin θ : ℝ) : ℂ) * I := by
  apply Complex.ext <;> simp [circleMap, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re]

lemma log_le_sq_div_two (x : ℝ) (hx : 0 ≤ x) : Real.log x ≤ x ^ 2 / 2 := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  · have := Real.log_le_sub_one_of_pos hx
    nlinarith [sq_nonneg (x - 1)]

/-- **Pointwise Jensen bound.** For `0 < δ ≤ 1/2`, `t ≥ 2` and a finite set `F` of zeros with
`1/2 + δ ≤ Re ρ < 1` and `|Im ρ − t| ≤ δ/3`,
`(2δ/9) ∑_F m_ρ ≤ (1/2π)∫|ζ(c_t + Re^{iθ})|²/2 + log 6`,
`R = 3/2 − δ/3`. -/
theorem count_le {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) {t : ℝ} (ht : 2 ≤ t) (F : Finset ℂ)
    (hF : ∀ ρ ∈ F, 1 / 2 + δ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im - t| ≤ δ / 3) :
    2 * δ / 9 * ∑ ρ ∈ F, (zeroMult ρ : ℝ) ≤
      circleAverage (fun z => ‖riemannZeta z‖ ^ 2 / 2) (2 + t * I) (3 / 2 - δ / 3) +
        Real.log 6 := by
  set c : ℂ := 2 + t * I with hc
  set r : ℝ := 3 / 2 - 2 * δ / 3 with hr
  set R : ℝ := 3 / 2 - δ / 3 with hRdef
  have r_pos : 0 < r := by rw [hr]; linarith
  have r_lt_R : r < R := by rw [hr, hRdef]; linarith
  have hR : 0 < R := r_pos.trans r_lt_R
  have hζR : AnalyticOnNhd ℂ riemannZeta (closedBall c R) :=
    analyticOnNhd_zeta fun z hz => ne_one_of_mem_closedBall ht (by rw [hRdef]; linarith) hz
  have hζr : AnalyticOnNhd ℂ riemannZeta (closedBall c r) :=
    hζR.mono (closedBall_subset_closedBall r_lt_R.le)
  have hc0 : riemannZeta c ≠ 0 := by
    intro h0; have := norm_zeta_two_add_ge t; rw [← hc, h0, norm_zero] at this; norm_num at this
  -- the zeros of `F` lie in the small disc
  have hFball : ∀ ρ ∈ F, ρ ∈ closedBall c r := by
    intro ρ hρ
    obtain ⟨h1, h2, h3⟩ := hF ρ hρ
    rw [mem_closedBall, dist_eq_norm]
    have hsq : ‖ρ - c‖ ^ 2 = (ρ.re - 2) ^ 2 + (ρ.im - t) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [hc]; ring
    have hb : |ρ.im - t| ^ 2 ≤ (δ / 3) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [sq_abs] at hb
    have : ‖ρ - c‖ ^ 2 ≤ r ^ 2 := by
      rw [hsq, hr]
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) r_pos.le two_ne_zero).mp this
  have hJ := sum_divisor_mul_log_le r_pos r_lt_R hζR hc0
  have hcount := sum_zeroMult_le_finsum_divisor hζr F hFball
  -- `log(R/r) ≥ 2δ/9`
  have hlog : 2 * δ / 9 ≤ Real.log (R / r) := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hR r_pos)
    rw [inv_div] at h
    have : 2 * δ / 9 ≤ 1 - r / R := by
      rw [hr, hRdef, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hD0 : 0 ≤ ∑ᶠ u, (divisor riemannZeta (closedBall c r) u : ℝ) :=
    finsum_nonneg fun u => by exact_mod_cast hζr.divisor_nonneg u
  -- the circle average of `log |ζ|` is at most that of `|ζ|²/2`
  have hcont : ContinuousOn riemannZeta (sphere c R) := fun z hz =>
    (hζR z (sphere_subset_closedBall hz)).continuousAt.continuousWithinAt
  have hmono : circleAverage (fun z => Real.log ‖riemannZeta z‖) c R ≤
      circleAverage (fun z => ‖riemannZeta z‖ ^ 2 / 2) c R := by
    apply circleAverage_mono
    · exact (hζR.mono (by rw [abs_of_pos hR]; exact sphere_subset_closedBall)).meromorphicOn
        |>.circleIntegrable_log_norm
    · exact ContinuousOn.circleIntegrable hR.le ((hcont.norm.pow 2).div_const 2)
    · intro z _; exact log_le_sq_div_two _ (norm_nonneg _)
  have hlc : -Real.log ‖riemannZeta c‖ ≤ Real.log 6 := by
    have h6 := norm_zeta_two_add_ge t
    rw [← hc] at h6
    have : Real.log (1 / 6) ≤ Real.log ‖riemannZeta c‖ := Real.log_le_log (by norm_num) h6
    rw [one_div, Real.log_inv] at this
    linarith
  calc 2 * δ / 9 * ∑ ρ ∈ F, (zeroMult ρ : ℝ)
      ≤ 2 * δ / 9 * ∑ᶠ u, (divisor riemannZeta (closedBall c r) u : ℝ) := by gcongr
    _ ≤ (∑ᶠ u, (divisor riemannZeta (closedBall c r) u : ℝ)) * Real.log (R / r) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hlog hD0
    _ ≤ circleAverage (fun z => Real.log ‖riemannZeta z‖) c R - Real.log ‖riemannZeta c‖ := hJ
    _ ≤ circleAverage (fun z => ‖riemannZeta z‖ ^ 2 / 2) c R + Real.log 6 := by linarith

lemma continuousOn_Phi (R : ℝ) (hR0 : 0 ≤ R) (hR : R ≤ 3 / 2) :
    ContinuousOn (fun p : ℝ × ℝ => ‖riemannZeta (circleMap (2 + p.1 * I) R p.2)‖ ^ 2 / 2)
      {p | 2 ≤ p.1} := by
  intro p hp
  have h1 : ContinuousAt (fun p : ℝ × ℝ => circleMap (2 + p.1 * I) R p.2) p := by
    unfold circleMap; fun_prop
  have hne : circleMap (2 + p.1 * I) R p.2 ≠ 1 :=
    ne_one_of_mem_closedBall hp hR (circleMap_mem_closedBall _ hR0 _)
  have h2 : ContinuousAt riemannZeta (circleMap (2 + p.1 * I) R p.2) :=
    (differentiableAt_riemannZeta hne).continuousAt
  exact (((ContinuousAt.comp (g := riemannZeta)
    (f := fun p : ℝ × ℝ => circleMap (2 + p.1 * I) R p.2) h2 h1).norm.pow 2).div_const
      2).continuousWithinAt

/-- **The averaged circle mean of `|ζ|²/2` over centres `2 + it`, `A ≤ t ≤ B`, from a mean-square
bound `C₀`** on the lines `Re s ∈ [1/2 + δ/3, 4]`: it is at most `(max C₀ 0 / 2)(B + 2)`. -/
theorem integral_circleAverage_le_of {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) {C₀ : ℝ}
    (hC₀ : ∀ σ ∈ Icc (1 / 2 + δ / 3) 4, ∀ X : ℝ, 1 ≤ X →
      ∫ t in (1 : ℝ)..X, ‖riemannZeta ((σ : ℂ) + t * I)‖ ^ 2 ≤ C₀ * X)
    {A B : ℝ} (hA : 5 / 2 ≤ A) (hAB : A ≤ B) :
      IntervalIntegrable (fun t : ℝ =>
        circleAverage (fun z => ‖riemannZeta z‖ ^ 2 / 2) (2 + t * I) (3 / 2 - δ / 3)) volume A B ∧
      ∫ t in A..B, circleAverage (fun z => ‖riemannZeta z‖ ^ 2 / 2) (2 + t * I) (3 / 2 - δ / 3)
        ≤ max C₀ 0 / 2 * (B + 2) := by
  set R : ℝ := 3 / 2 - δ / 3 with hRdef
  have hR0 : 0 < R := by rw [hRdef]; linarith
  have hR32 : R ≤ 3 / 2 := by rw [hRdef]; linarith
  set Φ : ℝ × ℝ → ℝ := fun p => ‖riemannZeta (circleMap (2 + p.1 * I) R p.2)‖ ^ 2 / 2 with hΦ
  set μ : Measure ℝ := volume.restrict (Ioc A B)
  set ν : Measure ℝ := volume.restrict (Ioc 0 (2 * π))
  have hG : ∀ t : ℝ, circleAverage (fun z => ‖riemannZeta z‖ ^ 2 / 2) (2 + t * I) R =
      (2 * π)⁻¹ * ∫ θ, Φ (t, θ) ∂ν := fun t => by
    rw [circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le two_pi_pos.le]
  have hint : Integrable Φ (μ.prod ν) := by
    have hK : IsCompact (Icc A B ×ˢ Icc 0 (2 * π)) := isCompact_Icc.prod isCompact_Icc
    have hc : ContinuousOn Φ (Icc A B ×ˢ Icc 0 (2 * π)) :=
      (continuousOn_Phi R hR0.le hR32).mono fun p hp => by
        simp only [mem_prod, mem_Icc] at hp; show 2 ≤ p.1; linarith [hp.1.1]
    have hi : IntegrableOn Φ (Icc A B ×ˢ Icc 0 (2 * π)) (volume : Measure (ℝ × ℝ)) :=
      hc.integrableOn_compact hK
    have hi' : IntegrableOn Φ (Ioc A B ×ˢ Ioc 0 (2 * π)) (volume : Measure (ℝ × ℝ)) :=
      hi.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    simp only [μ, ν]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hi'
  have hH : Integrable (fun t => ∫ θ, Φ (t, θ) ∂ν) μ := hint.integral_prod_left
  -- inner bound, for each `θ`
  have hinner : ∀ θ : ℝ, ∫ t, Φ (t, θ) ∂μ ≤ C₀ * (B + 2) / 2 := by
    intro θ
    set σθ : ℝ := 2 + R * Real.cos θ
    set d : ℝ := R * Real.sin θ
    have hσθ : σθ ∈ Icc (1 / 2 + δ / 3) 4 := by
      have := Real.neg_one_le_cos θ; have := Real.cos_le_one θ
      constructor <;> nlinarith
    have hd : |d| ≤ R := by
      rw [abs_mul, abs_of_pos hR0]
      exact mul_le_of_le_one_right hR0.le (Real.abs_sin_le_one θ)
    have hd' := abs_le.mp hd
    set F : ℝ → ℝ := fun u => ‖riemannZeta ((σθ : ℂ) + u * I)‖ ^ 2 / 2
    have hΦF : ∀ t, Φ (t, θ) = F (t + d) := fun t => by
      simp only [hΦ, F, circleMap_eq]; rfl
    have hFi : IntervalIntegrable F volume 1 (B + 2) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by linarith)]
      exact (continuousOn_norm_sq_zeta_line σθ one_pos).div_const 2
    calc ∫ t, Φ (t, θ) ∂μ = ∫ t in A..B, F (t + d) := by
          rw [intervalIntegral.integral_of_le hAB]; simp_rw [hΦF]; rfl
      _ = ∫ u in A + d..B + d, F u := intervalIntegral.integral_comp_add_right F d
      _ ≤ ∫ u in (1 : ℝ)..B + 2, F u := by
          refine intervalIntegral.integral_mono_interval (by linarith) (by linarith)
            (by linarith) (Eventually.of_forall fun u => by positivity) hFi
      _ = (∫ u in (1 : ℝ)..B + 2, ‖riemannZeta ((σθ : ℂ) + u * I)‖ ^ 2) / 2 :=
          intervalIntegral.integral_div _ _
      _ ≤ C₀ * (B + 2) / 2 := by
          gcongr; exact hC₀ σθ hσθ (B + 2) (by linarith)
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hAB]
    simp_rw [hG]
    exact hH.const_mul _
  · simp_rw [hG]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hAB]
    have hswap := integral_integral_swap (f := fun t θ => Φ (t, θ)) (μ := μ) (ν := ν) hint
    change (2 * π)⁻¹ * ∫ t, ∫ θ, Φ (t, θ) ∂ν ∂μ ≤ _
    rw [hswap]
    have hν : ∫ _θ, C₀ * (B + 2) / 2 ∂ν = 2 * π * (C₀ * (B + 2) / 2) := by
      simp [ν, Real.volume_real_Ioc_of_le two_pi_pos.le]
    have hb : ∫ θ, ∫ t, Φ (t, θ) ∂μ ∂ν ≤ 2 * π * (C₀ * (B + 2) / 2) := by
      rw [← hν]
      refine integral_mono_of_nonneg (Eventually.of_forall fun θ =>
        integral_nonneg fun t => by positivity) (integrable_const _)
        (Eventually.of_forall hinner)
    have hpi : 0 < (2 * π)⁻¹ := by positivity
    calc (2 * π)⁻¹ * ∫ θ, ∫ t, Φ (t, θ) ∂μ ∂ν ≤ (2 * π)⁻¹ * (2 * π * (C₀ * (B + 2) / 2)) :=
          mul_le_mul_of_nonneg_left hb hpi.le
      _ = C₀ * (B + 2) / 2 := by field_simp
      _ ≤ max C₀ 0 / 2 * (B + 2) := by
          have : C₀ * (B + 2) ≤ max C₀ 0 * (B + 2) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
          linarith

/-- **The averaged circle mean of `|ζ|²/2` over centres `2 + it`, `A ≤ t ≤ B`, is `O(B)`.** -/
theorem integral_circleAverage_le {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A B : ℝ, 5 / 2 ≤ A → A ≤ B →
      IntervalIntegrable (fun t : ℝ =>
        circleAverage (fun z => ‖riemannZeta z‖ ^ 2 / 2) (2 + t * I) (3 / 2 - δ / 3)) volume A B ∧
      ∫ t in A..B, circleAverage (fun z => ‖riemannZeta z‖ ^ 2 / 2) (2 + t * I) (3 / 2 - δ / 3)
        ≤ C * (B + 2) := by
  obtain ⟨C₀, hC₀⟩ := integral_norm_sq_zeta_le (σ₁ := 1 / 2 + δ / 3) (σ₂ := 4) (by linarith)
  exact ⟨max C₀ 0 / 2, by positivity, fun A B hA hAB => integral_circleAverage_le_of hδ hδ' hC₀ hA hAB⟩

lemma integral_indicator_window {A B p q : ℝ} (hAp : A < p) (hpq : p ≤ q) (hqB : q ≤ B) :
    ∫ t in A..B, (Icc p q).indicator (fun _ => (1 : ℝ)) t = q - p := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  have h1 : (Icc p q).indicator (fun _ => (1 : ℝ)) = (Icc p q).indicator 1 := rfl
  rw [h1, integral_indicator_one measurableSet_Icc, measureReal_restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (show Icc p q ⊆ Ioc A B from fun x hx =>
      ⟨by linarith [hx.1], by linarith [hx.2]⟩),
    Real.volume_real_Icc_of_le hpq]

/-- **Bohr–Landau above height 3, from an averaged circle-mean bound `C₁`**, for `σ = 1/2 + δ`,
`0 < δ ≤ 1/2`: `N(1/2 + δ; 3, T) ≤ (2C₁ + log 6)/(2 (δ/3)(2δ/9)) · T`. -/
theorem Nsigma_three_le_of {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hint : ∀ A B : ℝ, 5 / 2 ≤ A → A ≤ B →
      IntervalIntegrable (fun t : ℝ =>
        circleAverage (fun z => ‖riemannZeta z‖ ^ 2 / 2) (2 + t * I) (3 / 2 - δ / 3)) volume A B ∧
      ∫ t in A..B, circleAverage (fun z => ‖riemannZeta z‖ ^ 2 / 2) (2 + t * I) (3 / 2 - δ / 3)
        ≤ C₁ * (B + 2))
    {T : ℝ} (hT : 3 ≤ T) :
    (Nsigma (1 / 2 + δ) 3 T : ℝ) ≤ (2 * C₁ + Real.log 6) / (2 * (δ / 3) * (2 * δ / 9)) * T := by
  set h : ℝ := δ / 3 with hh
  set L : ℝ := 2 * δ / 9 with hL
  have hh0 : 0 < h := by rw [hh]; linarith
  have hL0 : 0 < L := by rw [hL]; linarith
  set A : ℝ := 3 - h
  set B : ℝ := T + h
  have hA : 5 / 2 ≤ A := by simp only [A, hh]; linarith
  have hAB : A ≤ B := by simp only [A, B]; linarith
  obtain ⟨hGi, hGle⟩ := hint A B hA hAB
  set G : ℝ → ℝ := fun t =>
    circleAverage (fun z => ‖riemannZeta z‖ ^ 2 / 2) (2 + t * I) (3 / 2 - δ / 3) with hGdef
  set S : Set ℂ := zerosIn 3 T ∩ {ρ | 1 / 2 + δ ≤ ρ.re}
  have hS : S.Finite := (zerosIn_finite 3 T).subset inter_subset_left
  set FS := hS.toFinset
  have hN : (Nsigma (1 / 2 + δ) 3 T : ℝ) = ∑ ρ ∈ FS, (zeroMult ρ : ℝ) := by
    rw [Nsigma, finsum_mem_eq_finite_toFinset_sum _ hS]; push_cast; rfl
  have hmem : ∀ ρ ∈ FS, IsNontrivialZero ρ ∧ 3 < ρ.im ∧ ρ.im ≤ T ∧ 1 / 2 + δ ≤ ρ.re := by
    intro ρ hρ
    rw [Set.Finite.mem_toFinset] at hρ
    exact ⟨hρ.1.1, hρ.1.2.1, hρ.1.2.2, hρ.2⟩
  set φ : ℂ → ℝ → ℝ := fun ρ => (Icc (ρ.im - h) (ρ.im + h)).indicator fun _ => (1 : ℝ)
  have hφint : ∀ ρ ∈ FS, ∫ t in A..B, φ ρ t = 2 * h := by
    intro ρ hρ
    obtain ⟨-, h3, hT', -⟩ := hmem ρ hρ
    rw [integral_indicator_window (by simp only [A]; linarith) (by linarith)
      (by simp only [B]; linarith)]
    ring
  have hφI : ∀ ρ, Integrable (fun t => (zeroMult ρ : ℝ) * φ ρ t) := by
    intro ρ
    refine Integrable.const_mul ?_ _
    exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  have hφi : ∀ ρ, IntervalIntegrable (fun t => (zeroMult ρ : ℝ) * φ ρ t) volume A B :=
    fun ρ => (hφI ρ).intervalIntegrable
  have hsumi : IntervalIntegrable (fun t => ∑ ρ ∈ FS, (zeroMult ρ : ℝ) * φ ρ t) volume A B :=
    (integrable_finsetSum FS fun ρ _ => hφI ρ).intervalIntegrable
  -- pointwise Jensen bound
  have hpt : ∀ t ∈ Icc A B, ∑ ρ ∈ FS, (zeroMult ρ : ℝ) * φ ρ t ≤ (G t + Real.log 6) / L := by
    intro t ht
    have ht2 : 2 ≤ t := by have := ht.1; simp only [A, hh] at this; linarith
    set F' := FS.filter fun ρ => t ∈ Icc (ρ.im - h) (ρ.im + h)
    have hsum : ∑ ρ ∈ FS, (zeroMult ρ : ℝ) * φ ρ t = ∑ ρ ∈ F', (zeroMult ρ : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      simp only [φ, indicator_apply, mul_ite, mul_one, mul_zero]
    have hF' : ∀ ρ ∈ F', 1 / 2 + δ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im - t| ≤ δ / 3 := by
      intro ρ hρ
      rw [Finset.mem_filter] at hρ
      obtain ⟨hz, -, -, hre⟩ := hmem ρ hρ.1
      refine ⟨hre, hz.2.2, ?_⟩
      rw [abs_le]; constructor <;> linarith [hρ.2.1, hρ.2.2]
    have hc := count_le hδ hδ' ht2 F' hF'
    rw [hsum, le_div_iff₀ hL0, mul_comm, hL]
    exact hc
  have hmono := intervalIntegral.integral_mono_on hAB hsumi
    ((hGi.add intervalIntegrable_const).div_const L) hpt
  rw [intervalIntegral.integral_finsetSum fun ρ _ => hφi ρ] at hmono
  have hlhs : ∑ ρ ∈ FS, ∫ t in A..B, (zeroMult ρ : ℝ) * φ ρ t =
      2 * h * ∑ ρ ∈ FS, (zeroMult ρ : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [intervalIntegral.integral_const_mul, hφint ρ hρ]; ring
  rw [hlhs, intervalIntegral.integral_div,
    intervalIntegral.integral_add hGi intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hmono
  rw [hN]
  have hlog6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have hBA : B - A ≤ T := by simp only [A, B, hh]; linarith
  have hB2 : B + 2 ≤ 2 * T := by simp only [B, hh]; linarith
  have key : 2 * h * L * ∑ ρ ∈ FS, (zeroMult ρ : ℝ) ≤ (2 * C₁ + Real.log 6) * T := by
    have e1 : 2 * h * L * ∑ ρ ∈ FS, (zeroMult ρ : ℝ) =
        L * (2 * h * ∑ ρ ∈ FS, (zeroMult ρ : ℝ)) := by ring
    rw [e1]
    have := (le_div_iff₀ hL0).mp hmono
    have h1 : C₁ * (B + 2) ≤ C₁ * (2 * T) := mul_le_mul_of_nonneg_left hB2 hC₁
    have h2 : (B - A) * Real.log 6 ≤ T * Real.log 6 := mul_le_mul_of_nonneg_right hBA hlog6
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- **Bohr–Landau above height 3**, for `σ = 1/2 + δ`, `0 < δ ≤ 1/2`. -/
theorem Nsigma_three_le {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ∃ C : ℝ, ∀ T : ℝ, 3 ≤ T → (Nsigma (1 / 2 + δ) 3 T : ℝ) ≤ C * T := by
  obtain ⟨C₁, hC₁, hint⟩ := integral_circleAverage_le hδ hδ'
  exact ⟨_, fun T hT => Nsigma_three_le_of hδ hδ' hC₁ hint hT⟩

end LeanClassics.Density
