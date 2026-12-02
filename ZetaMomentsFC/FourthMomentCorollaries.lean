/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/zeta_moments_fc/ZetaMomentsFC/FourthMomentCorollaries.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import ZetaMomentsFC.Ingham



/-!
# Corollaries of Ingham's fourth moment

Everything here is unconditional and follows from `RiemannZetaMoments.moment_isEquiv₂` (Ingham 1926, proved in
`ZetaMomentsFC/Ingham.lean`, lean-batch PASS 95d8243a) together with the Hardy–Littlewood second moment
(`LeanClassics.ZetaSecondMoment.integral_norm_sq_zeta_half_isEquivalent`). Write `c₂ = 1/(2π²)`,
`Z(t) = ‖ζ(1/2 + i t)‖` and `L = log T`.

* `integral_fourth_isEquiv`: `∫_0^T Z⁴ ∼ c₂ T L⁴` with no hypotheses (the integral form of Ingham's theorem).
* `integral_fourth_bounds`: for `T` large, `T L⁴ / (4π²) ≤ ∫_0^T Z⁴ ≤ T L⁴ / π²`, and `moment_two_le`: the same
  upper bound for formal-conjectures' `moment 2 T` (i.e. `(1/T) ∫_0^T Z⁴ ≤ L⁴ / π²`).
* `integral_fourth_dyadic_isEquiv`, `integral_fourth_dyadic_bounds`: the same on the window `[T, 2T]`.
* `volume_large_values_le` (large values, Markov/Chebyshev): for `T` large and every `V > 0`,
  `meas {t ∈ (0, T] : Z(t) ≥ V} ≤ T L⁴ / (π² V⁴)`.
* `volume_large_sq_ge` (Paley–Zygmund): for `0 ≤ θ < 1` and `T` large,
  `meas {t ∈ (0, T] : Z(t)² ≥ θ L} ≥ π² (1 − θ)² T / L²`.
* `exists_large_value`: hence for every `θ < 1` and every `T₀` there is `t > T₀` with `Z(t)² ≥ θ log t`.
* `integral_third_le` (convexity): for `T` large, `∫_0^T Z³ ≤ T L^{5/2}`.
* `sum_sigma_zero_sq_div_isEquiv`: `∑_{1 ≤ n ≤ N} d(n)²/n ∼ (log N)⁴ / (4π²)` (Ingham's divisor input, rung 2).

The two measure statements are proved from two elementary integral inequalities on `(0, T]` for a continuous
`f ≥ 0`: Markov (`mul_volume_ge_le_integral`, Mathlib's `mul_meas_ge_le_integral_of_nonneg`) and a
Paley–Zygmund inequality (`pz_measure`): `(∫ f − a T)² ≤ meas {f ≥ a} · ∫ f²` when `0 ≤ a` and `a T ≤ ∫ f`, from
`2λ f ≤ λ² + f²` on `{f ≥ a}` with `λ = D / meas {f ≥ a}`. The third-moment bound is the same pointwise inequality
`2λ Z³ ≤ λ² Z² + Z⁴` with `λ = L^{3/2}`.
-/

@[expose] public section

open Complex Filter Real MeasureTheory Set
open scoped Asymptotics Nat

noncomputable section

namespace ZetaMomentsFC.FourthCor

/-! ### Two elementary integral inequalities -/

/-- Real-number core of Paley–Zygmund: if `2 l I ≤ l² m + J` for every `l > 0` and `0 ≤ D ≤ I`, then
`D² ≤ m J`. -/
lemma pz_arith {D I m J : ℝ} (hD : 0 ≤ D) (hI : D ≤ I) (hm : 0 ≤ m) (hJ : 0 ≤ J)
    (h : ∀ l : ℝ, 0 < l → 2 * l * I ≤ l ^ 2 * m + J) : D ^ 2 ≤ m * J := by
  rcases hD.eq_or_lt with hD0 | hDpos
  · rw [← hD0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
  rcases hm.eq_or_lt with hm0 | hmpos
  · exfalso
    have hl : 0 < (J + 1) / D := by positivity
    have h1 := h ((J + 1) / D) hl
    rw [← hm0] at h1
    have h2 : 2 * ((J + 1) / D) * D ≤ 2 * ((J + 1) / D) * I := by gcongr
    have h3 : 2 * ((J + 1) / D) * D = 2 * (J + 1) := by field_simp
    nlinarith
  · have h1 := h (D / m) (by positivity)
    have h2 : 2 * (D / m) * D ≤ 2 * (D / m) * I := by gcongr
    have h3 : (D / m) ^ 2 * m = D ^ 2 / m := by field_simp
    have h4 : 2 * (D / m) * D = 2 * (D ^ 2 / m) := by ring
    have h5 : D ^ 2 / m ≤ J := by nlinarith
    rw [div_le_iff₀ hmpos] at h5
    linarith [mul_comm J m]

/-- **Markov on `(0, T]`.** For continuous `f ≥ 0`, `V · meas {t ∈ (0, T] : V ≤ f t} ≤ ∫_0^T f`. -/
lemma mul_volume_ge_le_integral {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ t, 0 ≤ f t) {T : ℝ} (hT : 0 ≤ T)
    (V : ℝ) : V * volume.real {t | t ∈ Ioc 0 T ∧ V ≤ f t} ≤ ∫ t in (0 : ℝ)..T, f t := by
  rw [intervalIntegral.integral_of_le hT]
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict (Ioc (0 : ℝ) T))
    (Eventually.of_forall hf0) (hf.integrableOn_Ioc) V
  have hset : {t | t ∈ Ioc (0 : ℝ) T ∧ V ≤ f t} = {x | V ≤ f x} ∩ Ioc 0 T := by
    ext t; simp [and_comm]
  rw [hset, ← measureReal_restrict_apply (measurableSet_le measurable_const hf.measurable)]
  exact hm

/-- **Paley–Zygmund on `(0, T]`.** For continuous `f ≥ 0`, `0 ≤ a` and `a T ≤ ∫_0^T f`,
`(∫_0^T f − a T)² ≤ meas {t ∈ (0, T] : a ≤ f t} · ∫_0^T f²`. -/
lemma pz_measure {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ t, 0 ≤ f t) {T a : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a)
    (hD : a * T ≤ ∫ t in (0 : ℝ)..T, f t) :
    ((∫ t in (0 : ℝ)..T, f t) - a * T) ^ 2 ≤
      volume.real {t | t ∈ Ioc 0 T ∧ a ≤ f t} * ∫ t in (0 : ℝ)..T, f t ^ 2 := by
  rw [intervalIntegral.integral_of_le hT] at hD ⊢
  rw [intervalIntegral.integral_of_le hT]
  set S : Set ℝ := Ioc 0 T with hS
  set A : Set ℝ := {t | t ∈ S ∧ a ≤ f t} with hA
  have hAeq : A = S ∩ f ⁻¹' Ici a := by ext t; simp [hA]
  have hSm : MeasurableSet S := measurableSet_Ioc
  have hAm : MeasurableSet A := hAeq ▸ hSm.inter (hf.measurable measurableSet_Ici)
  have hAS : A ⊆ S := fun t ht => ht.1
  have hSfin : volume S ≠ ⊤ := by simp [hS]
  have hAfin : volume A ≠ ⊤ := ne_top_of_le_ne_top hSfin (measure_mono hAS)
  have hfi : IntegrableOn f S := hf.integrableOn_Ioc
  have hf2i : IntegrableOn (fun t => f t ^ 2) S := (hf.pow 2).integrableOn_Ioc
  have hSreal : volume.real S = T := by
    rw [hS, Real.volume_real_Ioc_of_le hT, sub_zero]
  -- Step 1: `∫_S f ≤ ∫_A f + a T`.
  have hsplit : ∫ t in S, f t = (∫ t in A, f t) + ∫ t in S \ A, f t := by
    rw [← setIntegral_union disjoint_sdiff_right (hSm.diff hAm) (hfi.mono_set hAS)
      (hfi.mono_set diff_subset), union_diff_cancel hAS]
  have hcomp : ∫ t in S \ A, f t ≤ a * T := by
    have hconst : IntegrableOn (fun _ : ℝ => a) (S \ A) :=
      integrableOn_const (ne_top_of_le_ne_top hSfin (measure_mono diff_subset))
    calc ∫ t in S \ A, f t ≤ ∫ _ in S \ A, a := by
          refine setIntegral_mono_on (hfi.mono_set diff_subset) hconst (hSm.diff hAm) ?_
          intro t ht
          by_contra hlt
          exact ht.2 ⟨ht.1, (not_le.mp hlt).le⟩
      _ = volume.real (S \ A) * a := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ volume.real S * a := by
          exact mul_le_mul_of_nonneg_right (measureReal_mono diff_subset hSfin) ha
      _ = a * T := by rw [hSreal, mul_comm]
  -- Step 2: `2 l ∫_A f ≤ l² meas A + ∫_S f²` for every `l > 0`.
  have hstep : ∀ l : ℝ, 0 < l →
      2 * l * (∫ t in A, f t) ≤ l ^ 2 * volume.real A + ∫ t in S, f t ^ 2 := by
    intro l _
    have hcA : IntegrableOn (fun _ : ℝ => l ^ 2) A := integrableOn_const hAfin
    calc 2 * l * (∫ t in A, f t) = ∫ t in A, 2 * l * f t := by rw [integral_const_mul]
      _ ≤ ∫ t in A, (l ^ 2 + f t ^ 2) := by
          refine setIntegral_mono_on ((hfi.mono_set hAS).const_mul _) (hcA.add (hf2i.mono_set hAS)) hAm ?_
          intro t _
          nlinarith [sq_nonneg (f t - l)]
      _ = l ^ 2 * volume.real A + ∫ t in A, f t ^ 2 := by
          rw [integral_add hcA (hf2i.mono_set hAS), setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ l ^ 2 * volume.real A + ∫ t in S, f t ^ 2 := by
          have hAS' : ∫ t in A, f t ^ 2 ≤ ∫ t in S, f t ^ 2 :=
            setIntegral_mono_set hf2i (Eventually.of_forall fun t => sq_nonneg (f t))
              (Eventually.of_forall hAS)
          linarith
  have hJ : 0 ≤ ∫ t in S, f t ^ 2 := setIntegral_nonneg hSm fun t _ => sq_nonneg (f t)
  exact pz_arith (sub_nonneg.mpr hD) (by linarith) measureReal_nonneg hJ hstep

/-! ### The two moments, unconditionally -/

/-- `Z(t)^k` for `Z(t) = ‖ζ(1/2 + i t)‖`, in formal-conjectures' `1/2 + I * t` form. -/
abbrev Zpow (k : ℕ) (t : ℝ) : ℝ := ‖riemannZeta (1 / 2 + I * t)‖ ^ k

lemma continuous_Zpow (k : ℕ) : Continuous (Zpow k) :=
  InghamR1.continuous_zeta_half.norm.pow k

/-- **Ingham (1926), integral form, unconditional**: `∫_0^T ‖ζ(1/2 + i t)‖⁴ dt ∼ T (log T)⁴ / (2π²)`. -/
theorem integral_fourth_isEquiv :
    (fun T : ℝ => ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + I * t)‖ ^ 4) ~[atTop]
      fun T : ℝ => (1 / (2 * π ^ 2)) * (T * Real.log T ^ 4) :=
  InghamR1.integral_zero_zeta_fourth_isEquiv
    InghamR2.divisorSqHarmonicAsymp
    InghamR3a.divisorDirichletMeanValue
    InghamR3b.divisorCrossTermBound
    (InghamR4b.smoothedZetaSqL2
      (fun hN => InghamR3a.sum_sigma_zero_sq_le hN)
      ⟨fun {_} hσ {_} hx => InghamR4a.W_eq_line hσ hx,
       fun hx => InghamR4a.W_sub_one_eq_line hx,
       InghamR4a.norm_W_le_inv_cube⟩
      InghamR2.divisorSqHarmonicAsymp)

/-- **Ingham (1926), dyadic window, unconditional**: `∫_T^{2T} ‖ζ(1/2 + i t)‖⁴ dt ∼ T (log T)⁴ / (2π²)`. -/
theorem integral_fourth_dyadic_isEquiv :
    (fun T : ℝ => ∫ t in T..(2 * T), ‖riemannZeta (1 / 2 + I * t)‖ ^ 4) ~[atTop]
      fun T : ℝ => (1 / (2 * π ^ 2)) * (T * Real.log T ^ 4) :=
  InghamR1.dyadic_zeta_fourth_isEquiv
    InghamR2.divisorSqHarmonicAsymp
    InghamR3a.divisorDirichletMeanValue
    InghamR3b.divisorCrossTermBound
    (InghamR4b.smoothedZetaSqL2
      (fun hN => InghamR3a.sum_sigma_zero_sq_le hN)
      ⟨fun {_} hσ {_} hx => InghamR4a.W_eq_line hσ hx,
       fun hx => InghamR4a.W_sub_one_eq_line hx,
       InghamR4a.norm_W_le_inv_cube⟩
      InghamR2.divisorSqHarmonicAsymp)

/-- Hardy–Littlewood in the `1/2 + I * t` form: `∫_0^T ‖ζ(1/2 + i t)‖² dt ∼ T log T`. -/
theorem integral_second_isEquiv :
    (fun T : ℝ => ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + I * t)‖ ^ 2) ~[atTop]
      fun T : ℝ => T * Real.log T := by
  have h := LeanClassics.ZetaSecondMoment.integral_norm_sq_zeta_half_isEquivalent
  have he : (fun T : ℝ => ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + I * t)‖ ^ 2) =
      fun T : ℝ => ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2 := by
    funext T; congr 1; funext t; rw [mul_comm I]
  rw [he]; exact h

/-- Two-sided eventual bounds from an asymptotic equivalence with an eventually nonnegative comparison. -/
lemma eventually_bounds_of_isEquivalent {u v : ℝ → ℝ} (h : u ~[atTop] v) (hv : ∀ᶠ T : ℝ in atTop, 0 ≤ v T)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ T : ℝ in atTop, (1 - η) * v T ≤ u T ∧ u T ≤ (1 + η) * v T := by
  filter_upwards [h.isLittleO.bound hη, hv] with T h1 h2
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h2, abs_le] at h1
  constructor <;> nlinarith [h1.1, h1.2]

lemma eventually_main_nonneg :
    ∀ᶠ T : ℝ in atTop, 0 ≤ (1 / (2 * π ^ 2)) * (T * Real.log T ^ 4) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have := Real.log_nonneg hT
  positivity

/-- **Explicit-constant form of Ingham.** For all large `T`,
`T (log T)⁴ / (4π²) ≤ ∫_0^T ‖ζ(1/2 + i t)‖⁴ dt ≤ T (log T)⁴ / π²`. -/
theorem integral_fourth_bounds :
    ∀ᶠ T : ℝ in atTop, T * Real.log T ^ 4 / (4 * π ^ 2) ≤
        ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + I * t)‖ ^ 4 ∧
      ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + I * t)‖ ^ 4 ≤ T * Real.log T ^ 4 / π ^ 2 := by
  filter_upwards [eventually_bounds_of_isEquivalent integral_fourth_isEquiv eventually_main_nonneg
    one_half_pos, eventually_main_nonneg] with T hT hv
  have hπ : 0 < π ^ 2 := by positivity
  have e1 : T * Real.log T ^ 4 / (4 * π ^ 2) = (1 - 1 / 2) * ((1 / (2 * π ^ 2)) * (T * Real.log T ^ 4)) := by
    field_simp; ring
  have e2 : T * Real.log T ^ 4 / π ^ 2 = 2 * ((1 / (2 * π ^ 2)) * (T * Real.log T ^ 4)) := by
    field_simp
  rw [e1, e2]
  exact ⟨hT.1, by linarith [hT.2]⟩

/-- **Dyadic window, explicit constants.** For all large `T`,
`T (log T)⁴ / (4π²) ≤ ∫_T^{2T} ‖ζ(1/2 + i t)‖⁴ dt ≤ T (log T)⁴ / π²`. -/
theorem integral_fourth_dyadic_bounds :
    ∀ᶠ T : ℝ in atTop, T * Real.log T ^ 4 / (4 * π ^ 2) ≤
        ∫ t in T..(2 * T), ‖riemannZeta (1 / 2 + I * t)‖ ^ 4 ∧
      ∫ t in T..(2 * T), ‖riemannZeta (1 / 2 + I * t)‖ ^ 4 ≤ T * Real.log T ^ 4 / π ^ 2 := by
  filter_upwards [eventually_bounds_of_isEquivalent integral_fourth_dyadic_isEquiv eventually_main_nonneg
    one_half_pos, eventually_main_nonneg] with T hT hv
  have hπ : 0 < π ^ 2 := by positivity
  have e1 : T * Real.log T ^ 4 / (4 * π ^ 2) = (1 - 1 / 2) * ((1 / (2 * π ^ 2)) * (T * Real.log T ^ 4)) := by
    field_simp; ring
  have e2 : T * Real.log T ^ 4 / π ^ 2 = 2 * ((1 / (2 * π ^ 2)) * (T * Real.log T ^ 4)) := by
    field_simp
  rw [e1, e2]
  exact ⟨hT.1, by linarith [hT.2]⟩

/-- The upper bound in formal-conjectures' normalisation: for all large `T`, `moment 2 T ≤ (log T)⁴ / π²`. -/
theorem moment_two_le :
    ∀ᶠ T : ℝ in atTop, RiemannZetaMoments.moment 2 T ≤ Real.log T ^ 4 / π ^ 2 := by
  filter_upwards [integral_fourth_bounds, eventually_gt_atTop (0 : ℝ)] with T hT hT0
  have hm : RiemannZetaMoments.moment 2 T =
      1 / T * ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + I * t)‖ ^ 4 := by
    simp only [RiemannZetaMoments.moment]
  rw [hm, one_div, inv_mul_le_iff₀ hT0]
  calc _ ≤ T * Real.log T ^ 4 / π ^ 2 := hT.2
    _ = T * (Real.log T ^ 4 / π ^ 2) := by ring

/-! ### Large values -/

/-- **Large values of `ζ` on the critical line (Markov).** For all large `T` and every `V > 0`,
`meas {t ∈ (0, T] : ‖ζ(1/2 + i t)‖ ≥ V} ≤ T (log T)⁴ / (π² V⁴)`. -/
theorem volume_large_values_le :
    ∀ᶠ T : ℝ in atTop, ∀ V : ℝ, 0 < V →
      volume.real {t | t ∈ Ioc 0 T ∧ V ≤ ‖riemannZeta (1 / 2 + I * t)‖} ≤
        T * Real.log T ^ 4 / (π ^ 2 * V ^ 4) := by
  filter_upwards [integral_fourth_bounds, eventually_ge_atTop (0 : ℝ)] with T hT hT0
  intro V hV
  have hmk := mul_volume_ge_le_integral (continuous_Zpow 4) (fun t => by positivity) hT0 (V ^ 4)
  have hset : {t | t ∈ Ioc (0 : ℝ) T ∧ V ^ 4 ≤ Zpow 4 t} =
      {t | t ∈ Ioc 0 T ∧ V ≤ ‖riemannZeta (1 / 2 + I * t)‖} := by
    ext t
    simp only [mem_setOf_eq, Zpow]
    rw [pow_le_pow_iff_left₀ hV.le (norm_nonneg _) (by norm_num)]
  rw [hset] at hmk
  have hV4 : 0 < V ^ 4 := by positivity
  rw [le_div_iff₀ (by positivity)]
  have : V ^ 4 * volume.real {t | t ∈ Ioc 0 T ∧ V ≤ ‖riemannZeta (1 / 2 + I * t)‖} ≤
      T * Real.log T ^ 4 / π ^ 2 := hmk.trans hT.2
  have hπ : 0 < π ^ 2 := by positivity
  rw [le_div_iff₀ hπ] at this
  linarith [this]

/-- **Paley–Zygmund for `ζ` on the critical line.** For `0 ≤ θ < 1` and all large `T`,
`meas {t ∈ (0, T] : ‖ζ(1/2 + i t)‖² ≥ θ log T} ≥ π² (1 − θ)² T / (log T)²`. -/
theorem volume_large_sq_ge {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∀ᶠ T : ℝ in atTop, π ^ 2 * (1 - θ) ^ 2 * (T / Real.log T ^ 2) ≤
      volume.real {t | t ∈ Ioc 0 T ∧ θ * Real.log T ≤ ‖riemannZeta (1 / 2 + I * t)‖ ^ 2} := by
  set η : ℝ := (1 - θ) / 8 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  have hv2 : ∀ᶠ T : ℝ in atTop, 0 ≤ T * Real.log T := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have := Real.log_nonneg hT; positivity
  filter_upwards [eventually_bounds_of_isEquivalent integral_second_isEquiv hv2 hη0,
    eventually_bounds_of_isEquivalent integral_fourth_isEquiv eventually_main_nonneg hη0,
    eventually_ge_atTop (3 : ℝ)] with T h2 h4 hT3
  have hT0 : 0 < T := by linarith
  have hL : 1 < Real.log T := by
    rw [Real.lt_log_iff_exp_lt hT0]; exact (Real.exp_one_lt_d9.trans (by norm_num)).trans_le hT3
  set L := Real.log T with hLdef
  have hL0 : 0 < L := by linarith
  set f : ℝ → ℝ := Zpow 2 with hf
  have hff : ∀ t, f t ^ 2 = ‖riemannZeta (1 / 2 + I * t)‖ ^ 4 := fun t => by
    simp only [hf, Zpow]; ring
  set I2 := ∫ t in (0 : ℝ)..T, f t with hI2
  have hI4eq : (∫ t in (0 : ℝ)..T, f t ^ 2) = ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + I * t)‖ ^ 4 := by
    congr 1; funext t; exact hff t
  set I4 := ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + I * t)‖ ^ 4 with hI4
  -- lower bound on `I2`, upper bound on `I4`
  have hI2lo : (1 - η) * (T * L) ≤ I2 := h2.1
  have hI4hi : I4 ≤ (1 + η) * ((1 / (2 * π ^ 2)) * (T * L ^ 4)) := h4.2
  have hθL : 0 ≤ θ * L := by positivity
  set D0 : ℝ := 7 / 8 * (1 - θ) * (T * L) with hD0
  have hD0pos : 0 < D0 := by
    have : 0 < 1 - θ := by linarith
    rw [hD0]; exact mul_pos (mul_pos (by norm_num) this) (mul_pos hT0 hL0)
  have hDge : D0 ≤ I2 - θ * L * T := by
    rw [hD0]; nlinarith [hI2lo, mul_pos hT0 hL0]
  have hpz := pz_measure (continuous_Zpow 2) (fun t => by positivity) hT0.le hθL (by linarith)
  rw [hI4eq] at hpz
  set m := volume.real {t | t ∈ Ioc 0 T ∧ θ * L ≤ f t} with hm
  have hm0 : 0 ≤ m := measureReal_nonneg
  have hπ : 0 < π ^ 2 := by positivity
  set B : ℝ := 9 / (16 * π ^ 2) * (T * L ^ 4) with hB
  have hBpos : 0 < B := by positivity
  have hI4B : I4 ≤ B := by
    have hη1 : 1 + η ≤ 9 / 8 := by rw [hη]; linarith
    calc I4 ≤ (1 + η) * ((1 / (2 * π ^ 2)) * (T * L ^ 4)) := hI4hi
      _ ≤ 9 / 8 * ((1 / (2 * π ^ 2)) * (T * L ^ 4)) := by gcongr
      _ = B := by rw [hB]; field_simp; ring
  have hchain : D0 ^ 2 ≤ m * B := by
    calc D0 ^ 2 ≤ (I2 - θ * L * T) ^ 2 := by gcongr
      _ ≤ m * I4 := by simpa [hI2, mul_comm (θ * L) T] using hpz
      _ ≤ m * B := by gcongr
  have hKB : π ^ 2 * (1 - θ) ^ 2 * (T / L ^ 2) * B = 9 / 16 * (1 - θ) ^ 2 * (T ^ 2 * L ^ 2) := by
    rw [hB]; field_simp; try ring
  have hD0sq : D0 ^ 2 = 49 / 64 * (1 - θ) ^ 2 * (T ^ 2 * L ^ 2) := by rw [hD0]; ring
  have hlt : π ^ 2 * (1 - θ) ^ 2 * (T / L ^ 2) * B ≤ m * B := by
    rw [hKB]
    have : 9 / 16 * (1 - θ) ^ 2 * (T ^ 2 * L ^ 2) ≤ 49 / 64 * (1 - θ) ^ 2 * (T ^ 2 * L ^ 2) := by
      have hX : 0 ≤ (1 - θ) ^ 2 * (T ^ 2 * L ^ 2) := by positivity
      nlinarith [hX]
    linarith
  exact le_of_mul_le_mul_right hlt hBpos

/-- **`ζ(1/2 + i t)` is large infinitely often.** For every `θ < 1` and every `T₀` there is `t > T₀` with
`‖ζ(1/2 + i t)‖² ≥ θ log t`. -/
theorem exists_large_value {θ : ℝ} (hθ1 : θ < 1) (T₀ : ℝ) :
    ∃ t > T₀, θ * Real.log t ≤ ‖riemannZeta (1 / 2 + I * t)‖ ^ 2 := by
  set θ' := max θ 0 with hθ'
  have hθθ' : θ ≤ θ' := le_max_left _ _
  have hθ'0 : 0 ≤ θ' := le_max_right _ _
  have hθ'1 : θ' < 1 := max_lt hθ1 one_pos
  set T₁ := max T₀ 1 with hT₁
  have hT₁1 : 1 ≤ T₁ := le_max_right _ _
  set c : ℝ := π ^ 2 * (1 - θ') ^ 2 with hc
  have hc0 : 0 < c := by
    have : 0 < 1 - θ' := by linarith
    positivity
  set ε : ℝ := c / (T₁ + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hlo := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound hε0
  obtain ⟨T, hT, hTlo, hT3⟩ := ((volume_large_sq_ge hθ'0 hθ'1).and (hlo.and (eventually_ge_atTop (3 : ℝ)))).exists
  have hT0 : 0 < T := by linarith
  have hL : 1 < Real.log T := by
    rw [Real.lt_log_iff_exp_lt hT0]; exact (Real.exp_one_lt_d9.trans (by norm_num)).trans_le hT3
  have hL2 : 0 < Real.log T ^ 2 := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hL2, id, abs_of_pos hT0] at hTlo
  -- `c T / log² T ≥ c / ε = T₁ + 1`
  have hbig : T₁ + 1 ≤ c * (T / Real.log T ^ 2) := by
    have h1 : T / (ε * T) ≤ T / Real.log T ^ 2 := div_le_div_of_nonneg_left hT0.le hL2 hTlo
    have h2 : T / (ε * T) = (T₁ + 1) / c := by rw [hε]; field_simp
    rw [h2, div_le_iff₀ hc0] at h1
    linarith [mul_comm c (T / Real.log T ^ 2)]
  by_contra hno
  push Not at hno
  set A := {t | t ∈ Ioc 0 T ∧ θ' * Real.log T ≤ ‖riemannZeta (1 / 2 + I * t)‖ ^ 2} with hA
  have hsub : A ⊆ Ioc 0 T₁ := by
    intro t ht
    refine ⟨ht.1.1, ?_⟩
    by_contra hgt
    push Not at hgt
    have ht1 : 1 ≤ t := hT₁1.trans hgt.le
    have hlogt : 0 ≤ Real.log t := Real.log_nonneg ht1
    have hlogtT : Real.log t ≤ Real.log T := Real.log_le_log (by linarith) ht.1.2
    have := hno t ((le_max_left _ _).trans_lt hgt)
    have h3 : θ * Real.log t ≤ θ' * Real.log T :=
      (mul_le_mul_of_nonneg_right hθθ' hlogt).trans (mul_le_mul_of_nonneg_left hlogtT hθ'0)
    linarith [ht.2]
  have hmA : volume.real A ≤ T₁ := by
    calc volume.real A ≤ volume.real (Ioc (0 : ℝ) T₁) := measureReal_mono hsub (by simp)
      _ = T₁ := by rw [Real.volume_real_Ioc_of_le (by linarith), sub_zero]
  linarith [hT]

/-! ### Convexity bound for the third moment -/

/-- **Third moment, convexity bound.** For all large `T`, `∫_0^T ‖ζ(1/2 + i t)‖³ dt ≤ T (log T)^{5/2}`. -/
theorem integral_third_le :
    ∀ᶠ T : ℝ in atTop, ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + I * t)‖ ^ 3 ≤ T * Real.log T ^ ((5 : ℝ) / 2) := by
  have hv2 : ∀ᶠ T : ℝ in atTop, 0 ≤ T * Real.log T := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have := Real.log_nonneg hT; positivity
  filter_upwards [eventually_bounds_of_isEquivalent integral_second_isEquiv hv2 one_half_pos,
    eventually_bounds_of_isEquivalent integral_fourth_isEquiv eventually_main_nonneg one_half_pos,
    eventually_ge_atTop (3 : ℝ)] with T h2 h4 hT3
  have hT0 : 0 < T := by linarith
  have hL : 1 < Real.log T := by
    rw [Real.lt_log_iff_exp_lt hT0]; exact (Real.exp_one_lt_d9.trans (by norm_num)).trans_le hT3
  set L := Real.log T with hLdef
  have hL0 : 0 < L := by linarith
  set s := Real.sqrt L with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hL0
  have hsL : s ^ 2 = L := Real.sq_sqrt hL0.le
  have hpow : L ^ ((5 : ℝ) / 2) = s ^ 5 := by
    rw [hs, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  rw [hpow]
  set l : ℝ := s ^ 3 with hl
  have hl0 : 0 < l := by positivity
  have hc2 : ∀ k : ℕ, IntervalIntegrable (Zpow k) volume 0 T := fun k => (continuous_Zpow k).intervalIntegrable _ _
  have hmono : (∫ t in (0 : ℝ)..T, 2 * l * Zpow 3 t) ≤ ∫ t in (0 : ℝ)..T, (l ^ 2 * Zpow 2 t + Zpow 4 t) := by
    refine intervalIntegral.integral_mono_on hT0.le ((hc2 3).const_mul _) (((hc2 2).const_mul _).add (hc2 4)) ?_
    intro t _
    have hx : 0 ≤ ‖riemannZeta (1 / 2 + I * t)‖ := norm_nonneg _
    simp only [Zpow]
    nlinarith [mul_nonneg (sq_nonneg ‖riemannZeta (1 / 2 + I * t)‖) (sq_nonneg (‖riemannZeta (1 / 2 + I * t)‖ - l))]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add ((hc2 2).const_mul _) (hc2 4),
    intervalIntegral.integral_const_mul] at hmono
  set I3 := ∫ t in (0 : ℝ)..T, Zpow 3 t
  set I2 := ∫ t in (0 : ℝ)..T, Zpow 2 t
  set I4 := ∫ t in (0 : ℝ)..T, Zpow 4 t
  have hI2 : I2 ≤ 3 / 2 * (T * s ^ 2) := by rw [hsL]; linarith [h2.2]
  have hπ : 9 < π ^ 2 := by nlinarith [Real.pi_gt_three]
  have hI4 : I4 ≤ 1 / 12 * (T * s ^ 8) := by
    have hc : 1 / (2 * π ^ 2) ≤ 1 / 18 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hs8 : s ^ 8 = L ^ 4 := by rw [← hsL]; ring
    have hTL : 0 ≤ T * L ^ 4 := by positivity
    calc I4 ≤ (1 + 1 / 2) * (1 / (2 * π ^ 2) * (T * L ^ 4)) := h4.2
      _ ≤ (1 + 1 / 2) * (1 / 18 * (T * L ^ 4)) := by gcongr
      _ = 1 / 12 * (T * s ^ 8) := by rw [hs8]; ring
  have hl2 : l ^ 2 * (T * s ^ 2) = T * s ^ 8 := by rw [hl]; ring
  have key : 2 * l * I3 ≤ 2 * l * (T * s ^ 5) := by
    have hl2' : l ^ 2 * I2 ≤ 3 / 2 * (T * s ^ 8) := by
      calc l ^ 2 * I2 ≤ l ^ 2 * (3 / 2 * (T * s ^ 2)) := by gcongr
        _ = 3 / 2 * (T * s ^ 8) := by rw [mul_left_comm, hl2]
    have h8 : 2 * l * (T * s ^ 5) = 2 * (T * s ^ 8) := by rw [hl]; ring
    have hTs : 0 ≤ T * s ^ 8 := by positivity
    linarith
  exact le_of_mul_le_mul_left key (by positivity)

/-! ### The divisor input -/

/-- **Ingham's divisor input, as an equivalence**: `∑_{1 ≤ n ≤ N} d(n)²/n ∼ (log N)⁴ / (4π²)` as `N → ∞`. -/
theorem sum_sigma_zero_sq_div_isEquiv :
    (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 / n) ~[atTop]
      fun N : ℕ => (1 / (4 * π ^ 2)) * Real.log N ^ 4 := by
  obtain ⟨C, _, hC⟩ := InghamR2.divisorSqHarmonicAsymp
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hO : (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 / n) -
      (1 / (4 * π ^ 2)) * Real.log N ^ 4) =O[atTop] fun N : ℕ => Real.log N ^ 3 := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hL : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ Real.log N ^ 3)]
    exact hC N hN
  have ho : (fun N : ℕ => Real.log N ^ 3) =o[atTop] fun N : ℕ => (1 / (4 * π ^ 2)) * Real.log N ^ 4 := by
    have h := (Asymptotics.isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (by norm_num : 3 < 4)).comp_tendsto hlog
    exact h.const_mul_right (by positivity)
  exact hO.trans_isLittleO ho

end ZetaMomentsFC.FourthCor
