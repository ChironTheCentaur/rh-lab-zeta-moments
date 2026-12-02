/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/zeta_moments_fc/ZetaMomentsFC/MellinWeight.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Zeta23.FromPNTPlus.ResidueCalcOnRectangles


@[expose] public section

open Complex Real Set MeasureTheory Filter Asymptotics Topology

noncomputable section

namespace InghamR4a

def mellinGaussLine (c : ℂ) (σ x : ℝ) : ℂ :=
  ((2 * π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ,
    Complex.exp (((σ : ℂ) + v * I) ^ 2 + c * ((σ : ℂ) + v * I)) *
      (x : ℂ) ^ (-((σ : ℂ) + v * I)) / ((σ : ℂ) + v * I)

def W (x : ℝ) : ℂ := mellinGaussLine (I * (π / 2)) 1 x

private def g (x : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (w ^ 2 + (I * (π / 2)) * w) * (x : ℂ) ^ (-w)

private def F (x : ℝ) (w : ℂ) : ℂ := g x w / w

private lemma g_zero (x : ℝ) : g x 0 = 1 := by
  simp [g]

private lemma g_eq_exp {x : ℝ} (hx : 0 < x) (w : ℂ) :
    g x w = Complex.exp (w ^ 2 + (I * (π / 2)) * w - (Real.log x : ℂ) * w) := by
  rw [g, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le, ← Complex.exp_add]
  congr 1
  ring

private lemma differentiable_g {x : ℝ} (hx : 0 < x) : Differentiable ℂ (g x) := by
  have h : g x = fun w : ℂ => Complex.exp (w ^ 2 + (I * (π / 2)) * w - (Real.log x : ℂ) * w) :=
    funext (g_eq_exp hx)
  rw [h]
  fun_prop

private lemma holoOn_F {x : ℝ} (hx : 0 < x) : HolomorphicOn (F x) ({0}ᶜ) :=
  (differentiable_g hx).differentiableOn.div differentiableOn_id (fun _ hs => hs)

private lemma verticalIntegral'_F_eq (σ x : ℝ) :
    VerticalIntegral' (F x) σ = mellinGaussLine (I * (π / 2)) σ x := by
  simp only [VerticalIntegral', VerticalIntegral, mellinGaussLine, F, g, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  field_simp [hpi, hI]

private lemma norm_g_re_add_im {x : ℝ} (hx : 0 < x) (u v : ℝ) :
    ‖g x ((u : ℂ) + v * I)‖ =
      Real.exp (u ^ 2 - v ^ 2 - (π / 2) * v - u * Real.log x) := by
  rw [g_eq_exp hx, Complex.norm_exp]
  congr 1
  have hpi2 : (π : ℂ) / 2 = ((π / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hpi2, sq]
  simp only [add_re, sub_re, mul_re, mul_im, add_im, ofReal_re, ofReal_im, I_re, I_im]
  ring

private lemma norm_g_eq_mul_rpow {x : ℝ} (hx : 0 < x) (u v : ℝ) :
    ‖g x ((u : ℂ) + v * I)‖ =
      Real.exp (u ^ 2 - v ^ 2 - (π / 2) * v) * x ^ (-u) := by
  rw [norm_g_re_add_im hx, Real.rpow_def_of_pos hx, ← Real.exp_add]
  congr 1
  ring

private def M₀ : ℝ := (π / 2 + 1) ^ 2 / 4

private lemma quad_le_M₀_sub_abs (v : ℝ) :
    -v ^ 2 - (π / 2) * v ≤ M₀ - |v| := by
  unfold M₀
  have h1 : 0 ≤ (|v| - (π / 2 + 1) / 2) ^ 2 := sq_nonneg _
  have h2 : |v| ^ 2 = v ^ 2 := sq_abs v
  have h3 : -|v| ≤ v := neg_abs_le v
  have h4 : 0 ≤ (π / 2) * (v + |v|) :=
    mul_nonneg (by positivity) (by linarith only [h3])
  linarith only [h1, h2, h4]

private lemma integrable_exp_neg_abs : Integrable (fun v : ℝ => Real.exp (-|v|)) := by
  have h1 : IntegrableOn (fun v : ℝ => Real.exp v) (Iic 0) := integrableOn_exp_Iic 0
  have h2 : IntegrableOn (fun v : ℝ => Real.exp ((-1 : ℝ) * v)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by norm_num) 0
  have e1 : EqOn (fun v : ℝ => Real.exp (-|v|)) (fun v : ℝ => Real.exp v) (Iic 0) := by
    intro v hv; simp [abs_of_nonpos (mem_Iic.mp hv)]
  have e2 : EqOn (fun v : ℝ => Real.exp (-|v|)) (fun v : ℝ => Real.exp ((-1 : ℝ) * v)) (Ioi 0) := by
    intro v hv; simp [abs_of_pos (mem_Ioi.mp hv)]
  have h := (h1.congr_fun e1.symm measurableSet_Iic).union
    (h2.congr_fun e2.symm measurableSet_Ioi)
  rwa [Iic_union_Ioi, integrableOn_univ] at h

private lemma abs_re_le_norm_re_add_im (u v : ℝ) : |u| ≤ ‖(u : ℂ) + v * I‖ := by
  simpa using Complex.abs_re_le_norm ((u : ℂ) + v * I)

private lemma abs_im_le_norm_re_add_im (u v : ℝ) : |v| ≤ ‖(u : ℂ) + v * I‖ := by
  simpa using Complex.abs_im_le_norm ((u : ℂ) + v * I)

private lemma norm_F_vert_le {σ : ℝ} (hσ : σ ≠ 0) {x : ℝ} (hx : 0 < x) (v : ℝ) :
    ‖F x ((σ : ℂ) + v * I)‖ ≤
      (Real.exp (σ ^ 2 + M₀) / |σ| * x ^ (-σ)) * Real.exp (-|v|) := by
  rw [F, norm_div, norm_g_eq_mul_rpow hx]
  have hσ_pos : 0 < |σ| := abs_pos.mpr hσ
  have hden : |σ| ≤ ‖(σ : ℂ) + v * I‖ := abs_re_le_norm_re_add_im σ v
  have hexp : Real.exp (σ ^ 2 - v ^ 2 - (π / 2) * v) ≤ Real.exp (σ ^ 2 + M₀) * Real.exp (-|v|) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [quad_le_M₀_sub_abs v])
  have hx_pos : 0 ≤ x ^ (-σ) := Real.rpow_nonneg hx.le _
  calc Real.exp (σ ^ 2 - v ^ 2 - (π / 2) * v) * x ^ (-σ) / ‖(σ : ℂ) + v * I‖
      ≤ Real.exp (σ ^ 2 - v ^ 2 - (π / 2) * v) * x ^ (-σ) / |σ| :=
        div_le_div_of_nonneg_left (by positivity) hσ_pos hden
    _ ≤ (Real.exp (σ ^ 2 + M₀) * Real.exp (-|v|)) * x ^ (-σ) / |σ| :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hexp hx_pos) hσ_pos.le
    _ = (Real.exp (σ ^ 2 + M₀) / |σ| * x ^ (-σ)) * Real.exp (-|v|) := by ring

private lemma continuous_F_vert {σ : ℝ} (hσ : σ ≠ 0) {x : ℝ} (hx : 0 < x) :
    Continuous (fun v : ℝ => F x ((σ : ℂ) + v * I)) := by
  refine (((differentiable_g hx).continuous.comp (by fun_prop)).div (by fun_prop) ?_)
  intro v hv
  have hre := congrArg Complex.re hv
  simp at hre
  exact hσ hre

private lemma integrable_F_vert {σ : ℝ} (hσ : σ ≠ 0) {x : ℝ} (hx : 0 < x) :
    Integrable (fun v : ℝ => F x ((σ : ℂ) + v * I)) := by
  refine (integrable_exp_neg_abs.const_mul
    (Real.exp (σ ^ 2 + M₀) / |σ| * x ^ (-σ))).mono'
    (continuous_F_vert hσ hx).aestronglyMeasurable ?_
  exact ae_of_all _ (norm_F_vert_le hσ hx)

private lemma tendsto_setIntegral_Ici_zero {h : ℝ → ℂ} (hh : Integrable h) :
    Tendsto (fun T : ℝ => ∫ y in Ici T, h y) atTop (𝓝 0) := by
  have hind : (fun T : ℝ => ∫ y in Ici T, h y) = fun T : ℝ => ∫ y, (Ici T).indicator h y :=
    funext fun _ => (MeasureTheory.integral_indicator measurableSet_Ici).symm
  have hz : (∫ _ : ℝ, (0 : ℂ)) = 0 := by simp
  rw [hind, ← hz]
  exact MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun y => ‖h y‖)
    (Eventually.of_forall fun _ => hh.aestronglyMeasurable.indicator measurableSet_Ici)
    (Eventually.of_forall fun _ => ae_of_all _ fun y => norm_indicator_le_norm_self h y)
    hh.norm
    (ae_of_all _ fun y => tendsto_const_nhds.congr' (by
      filter_upwards [Ioi_mem_atTop y] with T hT
      exact (indicator_of_notMem (not_le.mpr hT) h).symm))

private lemma tendsto_setIntegral_Iic_neg_zero {h : ℝ → ℂ} (hh : Integrable h) :
    Tendsto (fun T : ℝ => ∫ y in Iic (-T), h y) atTop (𝓝 0) := by
  have hind : (fun T : ℝ => ∫ y in Iic (-T), h y) = fun T : ℝ => ∫ y, (Iic (-T)).indicator h y :=
    funext fun _ => (MeasureTheory.integral_indicator measurableSet_Iic).symm
  have hz : (∫ _ : ℝ, (0 : ℂ)) = 0 := by simp
  rw [hind, ← hz]
  exact MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun y => ‖h y‖)
    (Eventually.of_forall fun _ => hh.aestronglyMeasurable.indicator measurableSet_Iic)
    (Eventually.of_forall fun _ => ae_of_all _ fun y => norm_indicator_le_norm_self h y)
    hh.norm
    (ae_of_all _ fun y => tendsto_const_nhds.congr' (by
      filter_upwards [Ioi_mem_atTop (-y)] with T hT
      have hTy : -y < T := hT
      have hy : y ∉ Iic (-T) := not_le.mpr (neg_lt.mp hTy)
      exact (indicator_of_notMem hy h).symm))

private lemma norm_HIntegral_F_le {x : ℝ} (hx : 0 < x) (σ σ' : ℝ) {y : ℝ} (hy : 1 ≤ |y|) :
    ‖HIntegral (F x) σ σ' y‖ ≤
      (Real.exp ((max |σ| |σ'|) ^ 2 + max |σ| |σ'| * |Real.log x| + M₀) * |σ' - σ|) *
        Real.exp (-|y|) := by
  unfold HIntegral
  set B := max |σ| |σ'|
  set C := Real.exp (B ^ 2 + B * |Real.log x| + M₀)
  rw [mul_right_comm C |σ' - σ| (Real.exp (-|y|))]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
  have hu' : u ∈ uIcc σ σ' := uIoc_subset_uIcc hu
  have habs_u : |u| ≤ B := by
    rw [mem_uIcc] at hu'
    rcases hu' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact abs_le.mpr ⟨by linarith [neg_abs_le σ, le_max_left |σ| |σ'|],
        by linarith [le_abs_self σ', le_max_right |σ| |σ'|]⟩
    · exact abs_le.mpr ⟨by linarith [neg_abs_le σ', le_max_right |σ| |σ'|],
        by linarith [le_abs_self σ, le_max_left |σ| |σ'|]⟩
  have hu_sq : u ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs u]
    exact pow_le_pow_left₀ (abs_nonneg u) habs_u 2
  have hu_log : -u * Real.log x ≤ B * |Real.log x| := by
    calc -u * Real.log x ≤ |-u * Real.log x| := le_abs_self _
      _ = |u| * |Real.log x| := by rw [abs_mul, abs_neg]
      _ ≤ B * |Real.log x| := mul_le_mul_of_nonneg_right habs_u (abs_nonneg _)
  have hden : 1 ≤ ‖(u : ℂ) + y * I‖ := hy.trans (abs_im_le_norm_re_add_im u y)
  rw [F, norm_div, norm_g_re_add_im hx]
  calc Real.exp (u ^ 2 - y ^ 2 - (π / 2) * y - u * Real.log x) / ‖(u : ℂ) + y * I‖
      ≤ Real.exp (u ^ 2 - y ^ 2 - (π / 2) * y - u * Real.log x) / 1 :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le zero_lt_one hden
    _ = Real.exp (u ^ 2 - y ^ 2 - (π / 2) * y - u * Real.log x) := div_one _
    _ ≤ C * Real.exp (-|y|) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [hu_sq, hu_log, quad_le_M₀_sub_abs y])

private lemma tendsto_HIntegral_pos {x : ℝ} (hx : 0 < x) (σ σ' : ℝ) :
    Tendsto (fun T : ℝ => HIntegral (F x) σ σ' T) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  set K := Real.exp ((max |σ| |σ'|) ^ 2 + max |σ| |σ'| * |Real.log x| + M₀) * |σ' - σ|
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul K)
  filter_upwards [Ici_mem_atTop (1 : ℝ)] with T hT
  have hT_pos : 0 ≤ T := by linarith only [mem_Ici.mp hT]
  have habs : 1 ≤ |T| := by rw [abs_of_nonneg hT_pos]; exact mem_Ici.mp hT
  simpa [abs_of_nonneg hT_pos] using norm_HIntegral_F_le hx σ σ' habs

private lemma tendsto_HIntegral_neg {x : ℝ} (hx : 0 < x) (σ σ' : ℝ) :
    Tendsto (fun T : ℝ => HIntegral (F x) σ σ' (-T)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  set K := Real.exp ((max |σ| |σ'|) ^ 2 + max |σ| |σ'| * |Real.log x| + M₀) * |σ' - σ|
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul K)
  filter_upwards [Ici_mem_atTop (1 : ℝ)] with T hT
  have hT_pos : 0 ≤ T := by linarith only [mem_Ici.mp hT]
  have habs : 1 ≤ |-T| := by rw [abs_neg, abs_of_nonneg hT_pos]; exact mem_Ici.mp hT
  simpa [abs_neg, abs_of_nonneg hT_pos] using norm_HIntegral_F_le hx σ σ' habs

private lemma tendsto_upperLower_diff {σ σ' : ℝ} (hσ : σ ≠ 0) (hσ' : σ' ≠ 0)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun T : ℝ =>
      (1 / (2 * (π : ℂ) * I)) • (UpperUIntegral (F x) σ σ' T - LowerUIntegral (F x) σ σ' T))
      atTop (𝓝 0) := by
  have hint_σ := integrable_F_vert hσ hx
  have hint_σ' := integrable_F_vert hσ' hx
  have hU : Tendsto (fun T : ℝ => UpperUIntegral (F x) σ σ' T) atTop (𝓝 0) := by
    unfold UpperUIntegral
    simpa using ((tendsto_HIntegral_pos hx σ σ').add
      ((tendsto_setIntegral_Ici_zero hint_σ').const_smul I)).sub
      ((tendsto_setIntegral_Ici_zero hint_σ).const_smul I)
  have hL : Tendsto (fun T : ℝ => LowerUIntegral (F x) σ σ' T) atTop (𝓝 0) := by
    unfold LowerUIntegral
    simpa using ((tendsto_HIntegral_neg hx σ σ').sub
      ((tendsto_setIntegral_Iic_neg_zero hint_σ').const_smul I)).add
      ((tendsto_setIntegral_Iic_neg_zero hint_σ).const_smul I)
  simpa using (hU.sub hL).const_smul (1 / (2 * (π : ℂ) * I))

private lemma diff_vert_rect'_eq {σ σ' T : ℝ} (hσ : σ ≠ 0) (hσ' : σ' ≠ 0)
    {x : ℝ} (hx : 0 < x) :
    VerticalIntegral' (F x) σ' - VerticalIntegral' (F x) σ -
      RectangleIntegral' (F x) ((σ : ℂ) - I * T) ((σ' : ℂ) + I * T) =
    (1 / (2 * (π : ℂ) * I)) • (UpperUIntegral (F x) σ σ' T - LowerUIntegral (F x) σ σ' T) := by
  have h := congrArg ((1 / (2 * (π : ℂ) * I)) • ·)
    (DiffVertRect_eq_UpperLowerUs (f := F x) (T := T)
      (integrable_F_vert hσ hx) (integrable_F_vert hσ' hx))
  simpa only [VerticalIntegral', RectangleIntegral', smul_sub] using h

theorem W_eq_line {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : 0 < x) :
    W x = mellinGaussLine (I * (π / 2)) σ x := by
  rw [W, ← verticalIntegral'_F_eq, ← verticalIntegral'_F_eq]
  suffices h : VerticalIntegral' (F x) 1 - VerticalIntegral' (F x) σ = 0 by
    exact sub_eq_zero.mp h
  have hrect : ∀ T : ℝ, RectangleIntegral' (F x) ((σ : ℂ) - I * T) ((1 : ℂ) + I * T) = 0 := by
    intro T
    rw [RectangleIntegral', (holoOn_F hx).vanishesOnRectangle, smul_zero]
    intro z hz
    have hz_re : min σ 1 ≤ z.re := by
      have hre1 : ((σ : ℂ) - I * T).re = σ := by simp
      have hre2 : ((1 : ℂ) + I * T).re = 1 := by simp
      have h1 : z.re ∈ uIcc σ 1 := by simpa [hre1, hre2] using hz.1
      exact h1.1
    have hpos : 0 < z.re := lt_of_lt_of_le (lt_min hσ zero_lt_one) hz_re
    intro hz0
    rw [hz0, zero_re] at hpos
    exact lt_irrefl 0 hpos
  have hconst : Tendsto (fun _ : ℝ => VerticalIntegral' (F x) 1 - VerticalIntegral' (F x) σ)
      atTop (𝓝 0) := by
    refine (tendsto_upperLower_diff hσ.ne' one_ne_zero hx).congr' ?_
    filter_upwards with T
    have hd := diff_vert_rect'_eq (T := T) hσ.ne' one_ne_zero hx
    simp only [ofReal_one, hrect T, sub_zero] at hd
    exact hd.symm
  exact tendsto_nhds_unique tendsto_const_nhds hconst

private lemma F_sub_inv_isBigO_zero {x : ℝ} (hx : 0 < x) :
    (F x - fun s : ℂ => (1 : ℂ) / (s - 0)) =O[𝓝[≠] (0 : ℂ)] (1 : ℂ → ℂ) := by
  have hcont : ContinuousAt (dslope (g x) 0) 0 :=
    continuousAt_dslope_same.mpr ((differentiable_g hx) 0)
  have hbig : dslope (g x) 0 =O[𝓝 (0 : ℂ)] (1 : ℂ → ℂ) :=
    hcont.norm.isBoundedUnder_le.isBigO_one ℂ
  have hbig_ne : dslope (g x) 0 =O[𝓝[≠] (0 : ℂ)] (1 : ℂ → ℂ) :=
    hbig.mono inf_le_left
  refine hbig_ne.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s ≠ 0 := hs
  rw [dslope_of_ne _ hs0, slope_def_field, g_zero]
  simp only [Pi.sub_apply, F, sub_zero]
  ring

theorem W_sub_one_eq_line {x : ℝ} (hx : 0 < x) :
    W x - 1 = mellinGaussLine (I * (π / 2)) (-(1 / 4 : ℝ)) x := by
  set σ : ℝ := -(1 / 4 : ℝ)
  have hσ : σ ≠ 0 := by norm_num [σ]
  rw [W, ← verticalIntegral'_F_eq, ← verticalIntegral'_F_eq]
  suffices h : VerticalIntegral' (F x) 1 - VerticalIntegral' (F x) σ - 1 = 0 by
    linear_combination h
  have hrect : ∀ T : ℝ, 1 ≤ T →
      RectangleIntegral' (F x) ((σ : ℂ) - I * T) ((1 : ℂ) + I * T) = 1 := by
    intro T hT
    have hre : ((σ : ℂ) - I * T).re ≤ ((1 : ℂ) + I * T).re := by
      simp [σ]; norm_num
    have him : ((σ : ℂ) - I * T).im ≤ ((1 : ℂ) + I * T).im := by
      simp; linarith only [hT]
    have hnhds : Rectangle ((σ : ℂ) - I * T) ((1 : ℂ) + I * T) ∈ 𝓝 (0 : ℂ) := by
      rw [rectangle_mem_nhds_iff, uIoo_of_le hre, uIoo_of_le him]
      refine ⟨?_, ?_⟩
      · simp [σ]
      · simp; linarith only [hT]
    exact ResidueTheoremOnRectangleWithSimplePole' hre him hnhds
      ((holoOn_F hx).mono fun _ hs => hs.2) (F_sub_inv_isBigO_zero hx)
  have hconst : Tendsto (fun _ : ℝ => VerticalIntegral' (F x) 1 - VerticalIntegral' (F x) σ - 1)
      atTop (𝓝 0) := by
    refine (tendsto_upperLower_diff hσ one_ne_zero hx).congr' ?_
    filter_upwards [Ici_mem_atTop (1 : ℝ)] with T hT
    have hd := diff_vert_rect'_eq (T := T) hσ one_ne_zero hx
    simp only [ofReal_one, hrect T (mem_Ici.mp hT)] at hd
    exact hd.symm
  exact tendsto_nhds_unique tendsto_const_nhds hconst

private lemma norm_mellinGaussLine_le {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x →
      ‖mellinGaussLine (I * (π / 2)) σ x‖ ≤ C * x ^ (-σ) := by
  set K : ℝ := Real.exp (σ ^ 2 + M₀) / |σ|
  set J : ℝ := ∫ v : ℝ, Real.exp (-|v|)
  refine ⟨(2 * π)⁻¹ * K * J, ?_, fun x hx => ?_⟩
  · have hJ : 0 ≤ J := integral_nonneg fun _ => (Real.exp_pos _).le
    have hK : 0 ≤ K := by positivity
    positivity
  · have hF_eq : mellinGaussLine (I * (π / 2)) σ x =
        ((2 * π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, F x ((σ : ℂ) + v * I) := rfl
    rw [hF_eq, norm_mul, norm_inv, Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π)]
    have hint : Integrable (fun v : ℝ => (K * x ^ (-σ)) * Real.exp (-|v|)) :=
      integrable_exp_neg_abs.const_mul (K * x ^ (-σ))
    have hle : ‖∫ v : ℝ, F x ((σ : ℂ) + v * I)‖ ≤ (K * x ^ (-σ)) * J := by
      calc ‖∫ v : ℝ, F x ((σ : ℂ) + v * I)‖
          ≤ ∫ v : ℝ, ‖F x ((σ : ℂ) + v * I)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ v : ℝ, (K * x ^ (-σ)) * Real.exp (-|v|) :=
            integral_mono (integrable_F_vert hσ hx).norm hint (norm_F_vert_le hσ hx)
        _ = (K * x ^ (-σ)) * J := integral_const_mul _ _
    calc (2 * π)⁻¹ * ‖∫ v : ℝ, F x ((σ : ℂ) + v * I)‖
        ≤ (2 * π)⁻¹ * ((K * x ^ (-σ)) * J) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (2 * π)⁻¹ * K * J * x ^ (-σ) := by ring

theorem norm_W_sub_one_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → ‖W x - 1‖ ≤ C * x ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := norm_mellinGaussLine_le (show (-(1 / 4 : ℝ)) ≠ 0 by norm_num)
  refine ⟨C, hC0, fun x hx => ?_⟩
  rw [W_sub_one_eq_line hx]
  simpa using hC x hx

theorem norm_W_le_inv_sq :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → ‖W x‖ ≤ C * x ^ (-2 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := norm_mellinGaussLine_le (show (2 : ℝ) ≠ 0 by norm_num)
  refine ⟨C, hC0, fun x hx => ?_⟩
  rw [W_eq_line (by norm_num : (0 : ℝ) < 2) hx]
  simpa using hC x hx

theorem norm_W_le_inv_cube :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → ‖W x‖ ≤ C * x ^ (-3 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := norm_mellinGaussLine_le (show (3 : ℝ) ≠ 0 by norm_num)
  refine ⟨C, hC0, fun x hx => ?_⟩
  rw [W_eq_line (by norm_num : (0 : ℝ) < 3) hx]
  simpa using hC x hx

end InghamR4a
