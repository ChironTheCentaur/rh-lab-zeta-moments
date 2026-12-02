/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/ZetaMeanSquare.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import LeanClassics.ZetaRealBounds



/-!
# For `σ > 1`, `(1/T) ∫_0^T |ζ(σ + it)|² dt → ζ(2σ)`

`tendsto_mean_sq_zeta`: for `σ > 1`, `(1/T) ∫_0^T |ζ(σ + it)|² dt → |ζ(2σ)|` as `T → ∞`.

`tendsto_mean_sq` is the general statement it comes from: if `∑ |a_n| < ∞`, the real frequencies
`λ_n` are distinct and `F(t) = ∑ a_n e^{i λ_n t}` is continuous, then
`(1/T) ∫_0^T |F(t)|² dt → ∑ |a_n|²`.

Proof. For a finite sum, expanding `|F|²` leaves the diagonal `T ∑ |a_n|²` plus cross terms
`a_m ā_n ∫_0^T e^{i(λ_m − λ_n)t} dt`, each at most `2|a_m||a_n|/|λ_m − λ_n|` (`finite_mean`). The
tail beyond `N` is uniformly at most `∑_{n ≥ N} |a_n|`. For `ζ`, `a_n = (n + 1)^{−σ}` and
`λ_n = −log(n + 1)`.
-/

@[expose] public section

open Complex Real Set Filter Topology

noncomputable section

namespace LeanClassics.ZetaMeanSquare

lemma norm_integral_exp_le {c : ℝ} (hc : c ≠ 0) (T : ℝ) :
    ‖∫ t in (0 : ℝ)..T, cexp ((c : ℂ) * t * I)‖ ≤ 2 / |c| := by
  have hcI : (c : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hc) I_ne_zero
  have e : (fun t : ℝ => cexp ((c : ℂ) * t * I)) = fun t : ℝ => cexp ((c : ℂ) * I * t) := by
    funext t; ring_nf
  rw [e, integral_exp_mul_complex hcI, norm_div]
  have h1 : ‖cexp ((c : ℂ) * I * T)‖ = 1 := by
    rw [show (c : ℂ) * I * T = ((c * T : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_exp_ofReal_mul_I _
  have h2 : ‖(c : ℂ) * I‖ = |c| := by simp
  rw [h2]
  apply div_le_div_of_nonneg_right _ (abs_nonneg c)
  calc ‖cexp ((c : ℂ) * I * T) - cexp ((c : ℂ) * I * ((0 : ℝ) : ℂ))‖
      ≤ ‖cexp ((c : ℂ) * I * T)‖ + ‖cexp ((c : ℂ) * I * ((0 : ℝ) : ℂ))‖ := norm_sub_le _ _
    _ = 2 := by rw [h1]; simp; norm_num

lemma exp_mul_conj (x y t : ℝ) :
    cexp ((x : ℂ) * t * I) * (starRingEnd ℂ) (cexp ((y : ℂ) * t * I)) =
      cexp (((x - y : ℝ) : ℂ) * t * I) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

/-- The squared norm of a finite exponential sum, expanded. -/
lemma sq_norm_sum (s : Finset ℕ) (a : ℕ → ℂ) (lam : ℕ → ℝ) (t : ℝ) :
    ((‖∑ n ∈ s, a n * cexp ((lam n : ℂ) * t * I)‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ s, ∑ n ∈ s, a m * (starRingEnd ℂ) (a n) *
        cexp (((lam m - lam n : ℝ) : ℂ) * t * I) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, ← exp_mul_conj]; ring

lemma continuous_term (c : ℂ) (x : ℝ) : Continuous fun t : ℝ => c * cexp ((x : ℂ) * t * I) := by
  fun_prop

/-- **Finite case**: `|(1/T) ∫_0^T |∑_{n ∈ s} a_n e^{i λ_n t}|² dt − ∑ |a_n|²| ≤ K/T`. -/
lemma finite_mean (s : Finset ℕ) (a : ℕ → ℂ) {lam : ℕ → ℝ} (hinj : Function.Injective lam) :
    ∃ K : ℝ, ∀ T : ℝ, 0 < T →
      |(1 / T) * (∫ t in (0 : ℝ)..T, ‖∑ n ∈ s, a n * cexp ((lam n : ℂ) * t * I)‖ ^ 2) -
        ∑ n ∈ s, ‖a n‖ ^ 2| ≤ K / T := by
  refine ⟨∑ m ∈ s, ∑ n ∈ s, if m = n then 0 else ‖a m‖ * ‖a n‖ * (2 / |lam m - lam n|),
    fun T hT => ?_⟩
  set X := ∫ t in (0 : ℝ)..T, ‖∑ n ∈ s, a n * cexp ((lam n : ℂ) * t * I)‖ ^ 2
  have hX : (X : ℂ) = ∑ m ∈ s, ∑ n ∈ s, a m * (starRingEnd ℂ) (a n) *
      ∫ t in (0 : ℝ)..T, cexp (((lam m - lam n : ℝ) : ℂ) * t * I) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [sq_norm_sum]
    rw [intervalIntegral.integral_finsetSum fun m _ => ?_]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_finsetSum fun n _ => ?_]
      · refine Finset.sum_congr rfl fun n _ => ?_
        exact intervalIntegral.integral_const_mul _ _
      · exact (continuous_term _ _).intervalIntegrable _ _
    · exact (continuous_finsetSum _ fun n _ => continuous_term _ _).intervalIntegrable _ _
  have hD : ((T * ∑ n ∈ s, ‖a n‖ ^ 2 : ℝ) : ℂ) = ∑ m ∈ s, ∑ n ∈ s,
      a m * (starRingEnd ℂ) (a n) * (if m = n then (T : ℂ) else 0) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, if_pos hm]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have hdiff : |X - T * ∑ n ∈ s, ‖a n‖ ^ 2| ≤
      ∑ m ∈ s, ∑ n ∈ s, if m = n then 0 else ‖a m‖ * ‖a n‖ * (2 / |lam m - lam n|) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, hX, hD,
      ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [← mul_sub, norm_mul, norm_mul, Complex.norm_conj]
    split_ifs with h
    · subst h
      simp
    · rw [sub_zero]
      exact mul_le_mul_of_nonneg_left (norm_integral_exp_le (sub_ne_zero.mpr
        fun e => h (hinj e)) T) (by positivity)
  rw [show (1 / T) * X - ∑ n ∈ s, ‖a n‖ ^ 2 = (X - T * ∑ n ∈ s, ‖a n‖ ^ 2) / T by
    field_simp, abs_div, abs_of_pos hT]
  exact div_le_div_of_nonneg_right hdiff hT.le

lemma norm_cexp_mul (x t : ℝ) : ‖cexp ((x : ℂ) * t * I)‖ = 1 := by
  rw [show (x : ℂ) * t * I = ((x * t : ℝ) : ℂ) * I by push_cast; ring]
  exact norm_exp_ofReal_mul_I _

/-- **Mean square of an absolutely convergent exponential sum with distinct real frequencies**:
`(1/T) ∫_0^T |∑ a_n e^{i λ_n t}|² dt → ∑ |a_n|²`. -/
theorem tendsto_mean_sq {a : ℕ → ℂ} {lam : ℕ → ℝ} (hinj : Function.Injective lam)
    (ha : Summable fun n => ‖a n‖) {F : ℝ → ℂ} (hFc : Continuous F)
    (hF : ∀ t, F t = ∑' n, a n * cexp ((lam n : ℂ) * t * I)) :
    Tendsto (fun T => (1 / T) * ∫ t in (0 : ℝ)..T, ‖F t‖ ^ 2) atTop
      (𝓝 (∑' n, ‖a n‖ ^ 2)) := by
  set S := ∑' n, ‖a n‖ with hSdef
  have hS0 : 0 ≤ S := tsum_nonneg fun _ => norm_nonneg _
  have hle : ∀ n, ‖a n‖ ≤ S := fun n => ha.le_tsum n fun _ _ => norm_nonneg _
  have ha2 : Summable fun n => ‖a n‖ ^ 2 :=
    (ha.mul_left S).of_nonneg_of_le (fun _ => by positivity) fun n => by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hle n) (norm_nonneg _)
  have hnf : ∀ (t : ℝ) n, ‖a n * cexp ((lam n : ℂ) * t * I)‖ = ‖a n‖ := fun t n => by
    rw [norm_mul, norm_cexp_mul, mul_one]
  have hsf : ∀ t : ℝ, Summable fun n => a n * cexp ((lam n : ℂ) * t * I) := fun t =>
    Summable.of_norm (by simpa only [hnf t] using ha)
  -- partial sums
  set P : ℕ → ℝ → ℂ := fun N t => ∑ n ∈ Finset.range N, a n * cexp ((lam n : ℂ) * t * I)
  have hPc : ∀ N, Continuous (P N) := fun N =>
    continuous_finsetSum _ fun n _ => continuous_term _ _
  have hFS : ∀ t, ‖F t‖ ≤ S := fun t => by
    rw [hF t]
    refine (norm_tsum_le_tsum_norm (by simpa only [hnf t] using ha)).trans (le_of_eq ?_)
    simp only [hnf t, hSdef]
  have hPS : ∀ N t, ‖P N t‖ ≤ S := fun N t => by
    refine (norm_sum_le _ _).trans ?_
    simp only [hnf t]
    exact ha.sum_le_tsum _ fun _ _ => norm_nonneg _
  have htail : ∀ N t, ‖F t - P N t‖ ≤ ∑' k, ‖a (k + N)‖ := fun N t => by
    have e := (hsf t).sum_add_tsum_nat_add N
    rw [hF t, ← e, add_sub_cancel_left]
    refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq ?_)
    · simpa only [hnf t] using (summable_nat_add_iff N).mpr ha
    · simp only [hnf t]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := ε / (2 * (2 * S + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨N, hN1, hN2⟩ := (((tendsto_order.1 (tendsto_sum_nat_add fun n => ‖a n‖)).2 δ
    hδ0).and ((tendsto_order.1 (tendsto_sum_nat_add fun n => ‖a n‖ ^ 2)).2 δ hδ0)).exists
  obtain ⟨K, hK⟩ := finite_mean (Finset.range N) a hinj
  refine ⟨max 1 (2 * |K| / ε + 1), fun T hT => ?_⟩
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hTK : 2 * |K| / ε < T := by linarith [le_max_right 1 (2 * |K| / ε + 1)]
  have hKT : K / T < ε / 2 := by
    calc K / T ≤ |K| / T := div_le_div_of_nonneg_right (le_abs_self K) hT0.le
      _ < ε / 2 := by
        rw [div_lt_iff₀ hT0]
        rw [div_lt_iff₀ hε] at hTK
        linarith
  -- the three pieces
  set A := ∫ t in (0 : ℝ)..T, ‖F t‖ ^ 2
  set B := ∫ t in (0 : ℝ)..T, ‖P N t‖ ^ 2
  have hint : ∀ G : ℝ → ℂ, Continuous G →
      IntervalIntegrable (fun t => ‖G t‖ ^ 2) MeasureTheory.volume 0 T := fun G hG =>
    (hG.norm.pow 2).intervalIntegrable _ _
  have hAB : |A - B| ≤ 2 * S * δ * T := by
    rw [← intervalIntegral.integral_sub (hint F hFc) (hint _ (hPc N)), ← Real.norm_eq_abs]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
      (f := fun t => ‖F t‖ ^ 2 - ‖P N t‖ ^ 2) (C := 2 * S * δ) fun t _ => by
        rw [Real.norm_eq_abs, sq_sub_sq, abs_mul]
        have h1 : |‖F t‖ + ‖P N t‖| ≤ 2 * S := by
          rw [abs_of_nonneg (by positivity)]; linarith [hFS t, hPS N t]
        have h2 : |‖F t‖ - ‖P N t‖| ≤ δ :=
          (abs_norm_sub_norm_le _ _).trans ((htail N t).trans hN1.le)
        exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    rwa [sub_zero, abs_of_pos hT0] at this
  have hfin := hK T hT0
  have hS2 := ha2.sum_add_tsum_nat_add N
  rw [Real.dist_eq]
  have e1 : 1 / T * A - ∑' n, ‖a n‖ ^ 2 = (A - B) / T + (1 / T * B -
      ∑ n ∈ Finset.range N, ‖a n‖ ^ 2) - ∑' k, ‖a (k + N)‖ ^ 2 := by
    rw [← hS2]; field_simp; ring
  rw [e1]
  have hq : |(A - B) / T| ≤ 2 * S * δ := by
    rw [abs_div, abs_of_pos hT0, div_le_iff₀ hT0]; exact hAB
  have ht2 : |∑' k, ‖a (k + N)‖ ^ 2| < δ := by
    rw [abs_of_nonneg (tsum_nonneg fun _ => by positivity)]; exact hN2
  have hsum : 2 * S * δ + δ ≤ ε / 2 := by
    have : (2 * S + 1) * δ = ε / 2 := by rw [hδ]; field_simp
    linarith
  calc |(A - B) / T + (1 / T * B - ∑ n ∈ Finset.range N, ‖a n‖ ^ 2) -
        ∑' k, ‖a (k + N)‖ ^ 2|
      ≤ |(A - B) / T| + |1 / T * B - ∑ n ∈ Finset.range N, ‖a n‖ ^ 2| +
        |∑' k, ‖a (k + N)‖ ^ 2| := by
        refine (abs_sub _ _).trans ?_
        exact add_le_add_left (abs_add_le _ _) _
    _ < ε := by linarith

lemma term_eq (n : ℕ) (σ t : ℝ) :
    1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I) =
      ((((n : ℝ) + 1) ^ (-σ) : ℝ) : ℂ) * cexp (((-Real.log ((n : ℝ) + 1) : ℝ) : ℂ) * t * I) := by
  have hx : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hc : (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [one_div, ← cpow_neg, hc, cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),
    Real.rpow_def_of_pos hx, Complex.ofReal_exp, ← Complex.exp_add,
    ← Complex.ofReal_log hx.le]
  congr 1
  push_cast; ring

/-- **For `σ > 1`, `(1/T) ∫_0^T |ζ(σ + it)|² dt → |ζ(2σ)|` as `T → ∞`.** -/
theorem tendsto_mean_sq_zeta {σ : ℝ} (hσ : 1 < σ) :
    Tendsto (fun T => (1 / T) * ∫ t in (0 : ℝ)..T, ‖riemannZeta ((σ : ℂ) + t * I)‖ ^ 2) atTop
      (𝓝 ‖riemannZeta ((2 * σ : ℝ) : ℂ)‖) := by
  set a : ℕ → ℂ := fun n => ((((n : ℝ) + 1) ^ (-σ) : ℝ) : ℂ)
  set lam : ℕ → ℝ := fun n => -Real.log ((n : ℝ) + 1)
  have hinj : Function.Injective lam := by
    intro m n h
    have h' : Real.log ((m : ℝ) + 1) = Real.log ((n : ℝ) + 1) := by
      simpa [lam] using h
    have := Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < (m : ℝ) + 1))
      (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)) h'
    exact_mod_cast add_right_cancel this
  have hna : ∀ n, ‖a n‖ = ((n : ℝ) + 1) ^ (-σ) := fun n => by
    simp only [a, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)
  have ha : Summable fun n => ‖a n‖ := by
    simp only [hna]
    have := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -σ < -1))
    simpa using this
  have hFc : Continuous fun t : ℝ => riemannZeta ((σ : ℂ) + t * I) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hne : (σ : ℂ) + t * I ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    exact (differentiableAt_riemannZeta hne).continuousAt.comp
      (f := fun t : ℝ => (σ : ℂ) + t * I) (by fun_prop)
  have hF : ∀ t : ℝ, riemannZeta ((σ : ℂ) + t * I) =
      ∑' n, a n * cexp ((lam n : ℂ) * t * I) := fun t => by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hσ)]
    exact tsum_congr fun n => term_eq n σ t
  have h := tendsto_mean_sq hinj ha hFc hF
  convert h using 2
  rw [ZetaRealBounds.zeta_eq_real (by linarith), Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (tsum_nonneg fun _ => by positivity)]
  refine tsum_congr fun n => ?_
  have hx : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [hna, ← Real.rpow_natCast, ← Real.rpow_mul hx.le, one_div, ← Real.rpow_neg hx.le]
  congr 1; push_cast; ring

end LeanClassics.ZetaMeanSquare
