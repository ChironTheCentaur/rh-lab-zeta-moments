/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/RvMExplicit.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import LeanClassics.RiemannVonMangoldt
public import Zeta23.GammaFacts.Complete



/-!
# An explicit Riemann–von Mangoldt formula for differences of the zero count

`Ncount_sub_F`: for all heights `4 ≤ t₁ ≤ t₂`,

  `|N(t₁, t₂] − (F(t₂) − F(t₁))| ≤ (110 log t₁ + 1) + (110 log t₂ + 1)`,

where `N(t₁, t₂]` (zeta23's `Ncount`) counts the zeros of `ζ` with `0 < Re ρ < 1`,
`t₁ < Im ρ ≤ t₂`, with multiplicity, and `F(T) = (T/2π)(log(T/2π) − 1)`. Every constant is a numeral.

The difference form needs no count of the low zeros. The proof re-runs `RvM.Ncount_zero_sub_F` on the
window `(T₁, T₂]` with zeta23's explicit pieces:
* the folded argument principle and the split `Λ = Γℝ·ζ` (`N_eq_halfContour_completedZeta`,
  `halfContour_completedZeta_split`) and the Γ-side identity `gamma_side`;
* Backlund's bound with its explicit constant, `backlund_horizontal_at`:
  `2π((|log 40| + 2)/log(9/8) + 1) ≤ 110π`;
* `vertical_two` (`≤ π`);
* Stirling for `μ` on the critical line (`StirlingVert.re_digamma_stirling'`), giving
  `|μ(τ) − (1/2π) log(τ/2π)| ≤ 4/τ²` and `|∫_{T₁}^{T₂} μ − (F(T₂) − F(T₁))| ≤ 4/T₁`.
Arbitrary heights follow from zero-free heights by a limit from the right (`eventually_good`).

The constant 110 is crude (Hasanalizade–Shen–Wong 2021 have 0.1038 for `N(T)` itself).
-/

@[expose] public section

open Filter Topology Complex
open Zeta23 Zeta23.RvM LeanClassics.RvM

noncomputable section

namespace LeanClassics.RvMExplicit

/-! ### Stirling for μ, explicit -/

lemma mu_sub_le {τ : ℝ} (hτ : 1 ≤ τ) :
    |mu τ - 1 / (2 * Real.pi) * Real.log (τ / (2 * Real.pi))| ≤ 4 / τ ^ 2 := by
  have hπ := Real.pi_pos
  have hτ0 : 0 < τ := by linarith
  have ht : 1 / 2 ≤ |τ / 2| := by rw [abs_div, abs_two, abs_of_pos hτ0]; linarith
  have h := Zeta23.StirlingVert.re_digamma_stirling' (a := 1 / 4) (by norm_num) (by norm_num) ht
  set D : ℝ := (Complex.digamma ((((1:ℝ) / 4 : ℝ) : ℂ) + Complex.I * ((τ / 2 : ℝ) : ℂ))).re
    - Real.log |τ / 2| with hD
  have hD5 : |D| ≤ 5 / (τ / 2) ^ 2 := h
  have hlogs : Real.log (τ / (2 * Real.pi)) = Real.log |τ / 2| - Real.log Real.pi := by
    rw [abs_of_pos (by positivity : 0 < τ / 2), Real.log_div hτ0.ne' (by positivity),
      Real.log_div hτ0.ne' two_ne_zero, Real.log_mul two_ne_zero hπ.ne']
    ring
  have key : mu τ - 1 / (2 * Real.pi) * Real.log (τ / (2 * Real.pi)) = 1 / (2 * Real.pi) * D := by
    rw [Zeta23.MuFields.mu_eq τ, hlogs, hD]; ring
  rw [key, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * Real.pi))]
  have hτ2 : 0 < τ ^ 2 := by positivity
  calc 1 / (2 * Real.pi) * |D| ≤ 1 / (2 * Real.pi) * (5 / (τ / 2) ^ 2) := by gcongr
    _ = 10 / Real.pi / τ ^ 2 := by field_simp; ring
    _ ≤ 4 / τ ^ 2 := by
        gcongr
        rw [div_le_iff₀ hπ]; linarith [Real.pi_gt_three]

lemma hasDerivAt_F {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt F (1 / (2 * Real.pi) * Real.log (τ / (2 * Real.pi))) τ := by
  have hπ := Real.pi_pos
  have h1 : HasDerivAt (fun x : ℝ => x / (2 * Real.pi)) (1 / (2 * Real.pi)) τ :=
    (hasDerivAt_id τ).div_const _
  have h2 := ((Real.hasDerivAt_log (by positivity : τ / (2 * Real.pi) ≠ 0)).comp τ h1).sub_const 1
  have h3 := h1.mul h2
  refine h3.congr_deriv ?_
  have e : τ / (2 * Real.pi) * ((τ / (2 * Real.pi))⁻¹ * (1 / (2 * Real.pi))) = 1 / (2 * Real.pi) := by
    field_simp
  simp only [Function.comp_apply, e]
  ring

lemma continuousAt_F {τ : ℝ} (hτ : 0 < τ) : ContinuousAt F τ := (hasDerivAt_F hτ).continuousAt

/-- `|∫_a^b μ − (F(b) − F(a))| ≤ 4/a` for `1 ≤ a ≤ b`. -/
lemma integral_mu_sub_F {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    |(∫ τ in a..b, mu τ) - (F b - F a)| ≤ 4 / a := by
  have hπ := Real.pi_pos
  have ha0 : 0 < a := by linarith
  have hμc : Continuous mu := Zeta23.mu_smooth.continuous
  set g : ℝ → ℝ := fun τ => 1 / (2 * Real.pi) * Real.log (τ / (2 * Real.pi)) with hg
  have hgc : ContinuousOn g (Set.uIcc a b) := by
    intro τ hτ
    rw [Set.uIcc_of_le hab] at hτ
    have hτ0 : 0 < τ := by linarith [hτ.1]
    exact (((Real.continuousAt_log (by simp only [id]; positivity)).comp (continuousAt_id.div_const _)).const_mul
      _).continuousWithinAt
  have hFg : ∫ τ in a..b, g τ = F b - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ => by
      rw [Set.uIcc_of_le hab] at hτ; exact hasDerivAt_F (by linarith [hτ.1]))
      hgc.intervalIntegrable
  rw [← hFg, ← intervalIntegral.integral_sub (hμc.intervalIntegrable _ _) hgc.intervalIntegrable]
  have h4c : ContinuousOn (fun τ : ℝ => 4 / τ ^ 2) (Set.uIcc a b) := by
    refine continuousOn_const.div (continuousOn_pow 2) (fun τ hτ => ?_)
    rw [Set.uIcc_of_le hab] at hτ
    exact pow_ne_zero 2 (by linarith [hτ.1])
  have hb := intervalIntegral.norm_integral_le_of_norm_le hab
    (MeasureTheory.ae_of_all MeasureTheory.volume (fun τ (hτ : τ ∈ Set.Ioc a b) => by
      rw [Real.norm_eq_abs]; exact mu_sub_le (by linarith [hτ.1])))
    h4c.intervalIntegrable
  have hI : ∫ τ in a..b, (4 / τ ^ 2) = 4 / a - 4 / b := by
    have hd : ∀ τ ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ => -4 * x⁻¹) (4 / τ ^ 2) τ := by
      intro τ hτ
      rw [Set.uIcc_of_le hab] at hτ
      have hτ0 : τ ≠ 0 := by linarith [hτ.1]
      exact ((hasDerivAt_inv hτ0).const_mul (-4)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd h4c.intervalIntegrable]
    ring
  rw [Real.norm_eq_abs, hI] at hb
  have hb0 : 0 ≤ 4 / b := by have : 0 < b := by linarith
                             positivity
  linarith

/-! ### Backlund's constant -/

lemma log_forty_le : Real.log 40 ≤ 4 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have he := Real.exp_one_gt_d9
  have h : (2.7 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  rw [← Real.exp_nat_mul] at h
  norm_num at h ⊢
  linarith

lemma log_nine_eighths_ge : (1 / 9 : ℝ) ≤ Real.log ((0.9 : ℝ) / 0.8) := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 0.9 / 0.8 by norm_num)
  norm_num at h ⊢
  linarith

lemma backlund_const_le :
    2 * Real.pi * ((1 / Real.log ((0.9 : ℝ) / 0.8)
      * (|Real.log (6 * (20 / 3 : ℝ))| + 2 * max (1 : ℝ) 0)) + 1) ≤ 110 * Real.pi := by
  have hπ := Real.pi_pos
  have h40 : (6 * (20 / 3 : ℝ)) = 40 := by norm_num
  have hl0 : 0 ≤ Real.log 40 := Real.log_nonneg (by norm_num)
  rw [h40, abs_of_nonneg hl0, max_eq_left (by norm_num : (0:ℝ) ≤ 1)]
  have hL := log_nine_eighths_ge
  have hLpos : 0 < Real.log ((0.9 : ℝ) / 0.8) := by linarith
  have hinv : 1 / Real.log ((0.9 : ℝ) / 0.8) ≤ 9 := by
    rw [div_le_iff₀ hLpos]; linarith
  have h4 := log_forty_le
  have : 1 / Real.log ((0.9 : ℝ) / 0.8) * (Real.log 40 + 2 * 1) ≤ 9 * 6 := by
    have h0 : 0 ≤ 1 / Real.log ((0.9 : ℝ) / 0.8) := by positivity
    calc 1 / Real.log ((0.9 : ℝ) / 0.8) * (Real.log 40 + 2 * 1)
        ≤ 1 / Real.log ((0.9 : ℝ) / 0.8) * 6 := by gcongr; linarith
      _ ≤ 9 * 6 := by gcongr
  nlinarith

/-! ### Zero-free heights -/

/-- **Explicit count between zero-free heights.** -/
theorem Ncount_sub_F_good {T₁ T₂ : ℝ} (h4 : 4 ≤ T₁) (h12 : T₁ < T₂)
    (hg1 : GoodHeight T₁) (hg2 : GoodHeight T₂) :
    |(Ncount T₁ T₂ : ℝ) - (F T₂ - F T₁)|
      ≤ (110 * Real.log T₁ + 1) + (110 * Real.log T₂ + 1) := by
  have hπ := Real.pi_pos
  have h1 : 1 ≤ T₁ := by linarith
  have hN := N_eq_halfContour_completedZeta h1 h12 hg1 hg2
  have hsplit := halfContour_completedZeta_split h1 h12 hg1 hg2
  have hgam := gamma_side (T₁ := T₁) (T₂ := T₂) (by linarith) (by linarith)
  have h5 : (Ncount T₁ T₂ : ℝ)
      = (1 / Real.pi) * (halfContour (logDeriv riemannZeta) T₁ T₂).im + ∫ t in T₁..T₂, mu t := by
    rw [hN, hsplit, Complex.add_im, mul_add, hgam]
  have hB := backlund_const_le
  have hbk1 := backlund_horizontal_at T₁ (by norm_num; linarith) hg1
  have hbk2 := backlund_horizontal_at T₂ (by norm_num; linarith) hg2
  have hvert := vertical_two T₁ T₂
  have hl1 : 0 ≤ Real.log T₁ := Real.log_nonneg h1
  have hl2 : 0 ≤ Real.log T₂ := Real.log_nonneg (by linarith)
  have hζbound : |(halfContour (logDeriv riemannZeta) T₁ T₂).im|
      ≤ 110 * Real.pi * Real.log T₁ + Real.pi + 110 * Real.pi * Real.log T₂ := by
    unfold halfContour
    have hmulI : ((∫ t in T₁..T₂, logDeriv riemannZeta (2 + t * I)) * I).im
        = (∫ t in T₁..T₂, logDeriv riemannZeta (2 + t * I) * I).im :=
      congrArg Complex.im (intervalIntegral.integral_mul_const (μ := MeasureTheory.volume) I
        (fun t : ℝ => logDeriv riemannZeta (2 + t * I))).symm
    rw [Complex.sub_im, Complex.add_im, hmulI]
    have e1 := mul_le_mul_of_nonneg_right hB hl1
    have e2 := mul_le_mul_of_nonneg_right hB hl2
    have t1 := abs_sub ((∫ σ in (1/2:ℝ)..2, logDeriv riemannZeta (σ + T₁ * I)).im
      + (∫ t in T₁..T₂, logDeriv riemannZeta (2 + t * I) * I).im)
      ((∫ σ in (1/2:ℝ)..2, logDeriv riemannZeta (σ + T₂ * I)).im)
    have t2 := abs_add_le ((∫ σ in (1/2:ℝ)..2, logDeriv riemannZeta (σ + T₁ * I)).im)
      ((∫ t in T₁..T₂, logDeriv riemannZeta (2 + t * I) * I).im)
    linarith
  have hA : |(1 / Real.pi) * (halfContour (logDeriv riemannZeta) T₁ T₂).im|
      ≤ 110 * Real.log T₁ + 1 + 110 * Real.log T₂ := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / Real.pi)]
    calc (1 / Real.pi) * |(halfContour (logDeriv riemannZeta) T₁ T₂).im|
        ≤ (1 / Real.pi) * (110 * Real.pi * Real.log T₁ + Real.pi + 110 * Real.pi * Real.log T₂) :=
          mul_le_mul_of_nonneg_left hζbound (by positivity)
      _ = 110 * Real.log T₁ + 1 + 110 * Real.log T₂ := by field_simp
  have hS := integral_mu_sub_F h1 h12.le
  have h4T : 4 / T₁ ≤ 1 := by rw [div_le_one (by linarith)]; exact h4
  have hkey : (Ncount T₁ T₂ : ℝ) - (F T₂ - F T₁)
      = (1 / Real.pi) * (halfContour (logDeriv riemannZeta) T₁ T₂).im
        + ((∫ t in T₁..T₂, mu t) - (F T₂ - F T₁)) := by
    rw [h5]; ring
  rw [hkey]
  refine (abs_add_le _ _).trans ?_
  linarith

/-! ### All heights, by a limit from the right -/

lemma Ncount_eq_zero_of_empty {a b : ℝ} (h : zerosIn a b = ∅) : Ncount a b = 0 := by
  unfold Ncount; rw [h]; simp

lemma Ncount_self (t : ℝ) : Ncount t t = 0 :=
  Ncount_eq_zero_of_empty (Set.eq_empty_of_forall_notMem fun ρ hρ => by
    have := hρ.2.1; have := hρ.2.2; linarith)

/-- Just above any height `t`, the heights are zero-free and add no zeros to `(t, T]`. -/
lemma eventually_good (t : ℝ) : ∀ᶠ T in 𝓝[>] t, GoodHeight T ∧ Ncount t T = 0 := by
  have hfin := zerosIn_finite t (t + 1)
  have hall : ∀ᶠ T in 𝓝[>] t, ∀ ρ ∈ zerosIn t (t + 1), T < ρ.im :=
    (Filter.eventually_all_finite hfin).2 fun ρ hρ =>
      Ioo_mem_nhdsGT hρ.2.1 |> Filter.mem_of_superset <| fun T hT => hT.2
  have hlt : ∀ᶠ T in 𝓝[>] t, T < t + 1 := Ioo_mem_nhdsGT (by linarith : t < t + 1) |>
    Filter.mem_of_superset <| fun T hT => hT.2
  have hgt : ∀ᶠ T in 𝓝[>] t, t < T := self_mem_nhdsWithin
  filter_upwards [hall, hlt, hgt] with T hT hT1 hTt
  refine ⟨fun ρ hρ him => ?_, Ncount_eq_zero_of_empty ?_⟩
  · have hmem : ρ ∈ zerosIn t (t + 1) := ⟨hρ, by rw [him]; exact hTt, by rw [him]; exact hT1.le⟩
    have := hT ρ hmem
    linarith
  · refine Set.eq_empty_of_forall_notMem fun ρ hρ => ?_
    have hmem : ρ ∈ zerosIn t (t + 1) := ⟨hρ.1, hρ.2.1, by linarith [hρ.2.2]⟩
    have := hT ρ hmem
    linarith [hρ.2.2]

/-- **Explicit Riemann–von Mangoldt for differences.** For `4 ≤ t₁ ≤ t₂`,
`|N(t₁, t₂] − (F(t₂) − F(t₁))| ≤ (110 log t₁ + 1) + (110 log t₂ + 1)`. -/
theorem Ncount_sub_F {t₁ t₂ : ℝ} (h4 : 4 ≤ t₁) (h12 : t₁ ≤ t₂) :
    |(Ncount t₁ t₂ : ℝ) - (F t₂ - F t₁)|
      ≤ (110 * Real.log t₁ + 1) + (110 * Real.log t₂ + 1) := by
  have hl1 : 0 ≤ Real.log t₁ := Real.log_nonneg (by linarith)
  rcases h12.eq_or_lt with h | h
  · subst h
    rw [Ncount_self]
    simp only [Nat.cast_zero, sub_self, abs_zero]
    positivity
  set φ : ℝ × ℝ → ℝ := fun p => |(Ncount t₁ t₂ : ℝ) - (F p.2 - F p.1)|
    - ((110 * Real.log p.1 + 1) + (110 * Real.log p.2 + 1)) with hφ
  have hpos1 : 0 < t₁ := by linarith
  have hpos2 : 0 < t₂ := by linarith
  have hcont : ContinuousAt φ (t₁, t₂) := by
    have c1 : ContinuousAt (fun p : ℝ × ℝ => F p.1) (t₁, t₂) :=
      ContinuousAt.comp (g := F) (continuousAt_F hpos1) continuousAt_fst
    have c2 : ContinuousAt (fun p : ℝ × ℝ => F p.2) (t₁, t₂) :=
      ContinuousAt.comp (g := F) (continuousAt_F hpos2) continuousAt_snd
    have l1 : ContinuousAt (fun p : ℝ × ℝ => Real.log p.1) (t₁, t₂) :=
      ContinuousAt.comp (g := Real.log) (Real.continuousAt_log hpos1.ne') continuousAt_fst
    have l2 : ContinuousAt (fun p : ℝ × ℝ => Real.log p.2) (t₁, t₂) :=
      ContinuousAt.comp (g := Real.log) (Real.continuousAt_log hpos2.ne') continuousAt_snd
    exact (continuousAt_const.sub (c2.sub c1)).abs.sub
      (((continuousAt_const.mul l1).add continuousAt_const).add
        ((continuousAt_const.mul l2).add continuousAt_const))
  set l : Filter (ℝ × ℝ) := 𝓝[>] t₁ ×ˢ 𝓝[>] t₂ with hl
  have hlim : Tendsto φ l (𝓝 (φ (t₁, t₂))) := by
    refine hcont.tendsto.comp ?_
    rw [nhds_prod_eq]
    exact Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds
  have hev : ∀ᶠ p in l, φ p ≤ 0 := by
    have hA : ∀ᶠ p : ℝ × ℝ in l, GoodHeight p.1 ∧ Ncount t₁ p.1 = 0 :=
      Filter.tendsto_fst.eventually (eventually_good t₁)
    have hB : ∀ᶠ p : ℝ × ℝ in l, GoodHeight p.2 ∧ Ncount t₂ p.2 = 0 :=
      Filter.tendsto_snd.eventually (eventually_good t₂)
    have hC : ∀ᶠ p : ℝ × ℝ in l, t₁ < p.1 ∧ p.1 < t₂ :=
      Filter.tendsto_fst.eventually (Ioo_mem_nhdsGT h)
    have hD : ∀ᶠ p : ℝ × ℝ in l, t₂ < p.2 :=
      Filter.tendsto_snd.eventually self_mem_nhdsWithin
    filter_upwards [hA, hB, hC, hD] with p hpA hpB hpC hpD
    have hp12 : p.1 < p.2 := by linarith [hpC.2]
    have hN : Ncount p.1 p.2 = Ncount t₁ t₂ := by
      have e1 := Ncount_add (a := t₁) (b := p.1) (c := p.2) hpC.1.le hp12.le
      have e2 := Ncount_add (a := t₁) (b := t₂) (c := p.2) h.le hpD.le
      rw [hpA.2] at e1; rw [hpB.2] at e2
      omega
    have := Ncount_sub_F_good (by linarith [hpC.1]) hp12 hpA.1 hpB.1
    rw [hN] at this
    simp only [hφ]
    linarith
  have := le_of_tendsto hlim hev
  simp only [hφ] at this
  linarith

end LeanClassics.RvMExplicit
