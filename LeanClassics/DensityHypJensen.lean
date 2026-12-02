/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/DensityHypJensen.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import LeanClassics.ZeroDensity
public import LeanClassics.DensityHypRight



/-!
# Counting zeros of `ζ` with the mollified function `h = 1 − (ζM − 1)²`

`fN N s = ζ(s) M_N(s) − 1` and `hN N s = 1 − fN N s ^ 2 = ζ(s) · M_N(s)(2 − ζ(s)M_N(s))`, so every zero of
`ζ` is a zero of `hN N` of at least the same order (`analyticOrderAt_zeta_le`).

`count_le_circle`: for `N ≥ 2`, `0 < κ ≤ 1/4`, `1/2 ≤ σ ≤ 1`, `t ≥ 10` and a finite set `F` of nontrivial
zeros with `Re ρ ≥ σ` and `|Im ρ − t| ≤ κ`,
`(κ/6) ∑_F m_ρ ≤ (1/2π) ∫ |fN(c + Re^{iθ})|² dθ + 2 (2 N^{−2})²`, `c = 5 + it`, `R = 5 − σ + 2κ`.
Jensen (`Density.sum_divisor_mul_log_le`) on the discs `r = 5 − σ + κ < R`, with `log|h| ≤ |f|²` on the
circle and `−log|h(c)| ≤ 2|f(c)|²`, `|f(c)| ≤ 2N^{−2}` (`norm_zeta_mul_moll_sub_one_le`).

`Nsigma_window_le`: if every line `Re s = σ'`, `σ − 2κ ≤ σ' ≤ 11`, has
`∫_{T−7}^{2T+7} |fN(σ' + iu)|² du ≤ Λ`, then for `T ≥ 20`
`(κ/6)(2κ) N(σ; T, 2T) ≤ Λ + (T + 1) · 2(2N^{−2})²` (centres `5 + it`, `T − κ ≤ t ≤ 2T + κ`, Fubini as in
`Density.integral_circleAverage_le`).
-/

@[expose] public section

open Complex Real Set MeasureTheory Filter Metric MeromorphicOn
open Zeta23

noncomputable section

namespace LeanClassics.DensityHyp

open LeanClassics.Density

/-- `f_N(s) = ζ(s) M_N(s) − 1`. -/
def fN (N : ℕ) (s : ℂ) : ℂ := riemannZeta s * moll N s - 1

/-- `h_N(s) = 1 − f_N(s)²`. -/
def hN (N : ℕ) (s : ℂ) : ℂ := 1 - fN N s ^ 2

lemma differentiable_moll (N : ℕ) : Differentiable ℂ (moll N) := by
  intro s
  unfold moll
  refine DifferentiableAt.fun_sum fun n _ => ?_
  have hb : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  refine (differentiableAt_const _).div ((differentiableAt_id).const_cpow (Or.inl hb)) ?_
  rw [Ne, cpow_eq_zero_iff]; tauto

lemma differentiableAt_fN (N : ℕ) {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ (fN N) s :=
  ((differentiableAt_riemannZeta hs).mul (differentiable_moll N s)).sub_const 1

lemma analyticAt_of_ne_one {g : ℂ → ℂ} (hg : ∀ s : ℂ, s ≠ 1 → DifferentiableAt ℂ g s) {s : ℂ}
    (hs : s ≠ 1) : AnalyticAt ℂ g s :=
  DifferentiableOn.analyticAt (s := {w | w ≠ 1}) (fun _ hw => (hg _ hw).differentiableWithinAt)
    (isOpen_ne.mem_nhds hs)

lemma analyticAt_fN (N : ℕ) {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ (fN N) s :=
  analyticAt_of_ne_one (fun _ h => differentiableAt_fN N h) hs

lemma analyticAt_hN (N : ℕ) {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ (hN N) s :=
  analyticAt_of_ne_one (fun _ h => ((differentiableAt_fN N h).pow 2).const_sub 1) hs

/-- Every zero of `ζ` is a zero of `hN` of at least the same order. -/
lemma analyticOrderAt_zeta_le (N : ℕ) {ρ : ℂ} (hρ : ρ ≠ 1) :
    analyticOrderAt riemannZeta ρ ≤ analyticOrderAt (hN N) ρ := by
  set g : ℂ → ℂ := fun s => moll N s * (2 - riemannZeta s * moll N s)
  have hfun : hN N = riemannZeta * g := by
    funext s; simp only [hN, fN, g, Pi.mul_apply]; ring
  have hζ : AnalyticAt ℂ riemannZeta ρ := analyticAt_of_ne_one (fun _ h =>
    differentiableAt_riemannZeta h) hρ
  have hg : AnalyticAt ℂ g ρ := analyticAt_of_ne_one (fun _ h =>
    (differentiable_moll N _).mul ((differentiableAt_const _).sub
      ((differentiableAt_riemannZeta h).mul (differentiable_moll N _)))) hρ
  rw [hfun, analyticOrderAt_mul hζ hg]
  exact le_self_add

/-- A finite set of zeros of `ζ` in a closed disc where `hN` is analytic and not locally zero is
bounded by the divisor of `hN` on the disc. -/
theorem sum_zeroMult_le_divisor_hN (N : ℕ) {c : ℂ} {r : ℝ}
    (hh : AnalyticOnNhd ℂ (hN N) (closedBall c r)) (hne1 : ∀ z ∈ closedBall c r, z ≠ 1)
    (htop : ∀ z ∈ closedBall c r, analyticOrderAt (hN N) z ≠ ⊤) (F : Finset ℂ)
    (hF : ∀ u ∈ F, u ∈ closedBall c r) :
    ∑ u ∈ F, (zeroMult u : ℝ) ≤ ∑ᶠ u, (divisor (hN N) (closedBall c r) u : ℝ) := by
  set D := divisor (hN N) (closedBall c r)
  have hfin : (Function.support fun u => (D u : ℝ)).Finite :=
    (D.finiteSupport (isCompact_closedBall c r)).subset fun u hu => by
      simp only [Function.mem_support, ne_eq, Int.cast_eq_zero] at hu ⊢; exact hu
  have hD : ∀ u ∈ F, (zeroMult u : ℝ) ≤ (D u : ℝ) := fun u hu => by
    have hu' := hF u hu
    simp only [D, hh.divisor_apply hu', zeroMult]
    have hle := analyticOrderAt_zeta_le N (hne1 u hu')
    have hnt := htop u hu'
    have h1 : (analyticOrderAt riemannZeta u).toNat ≤ (analyticOrderAt (hN N) u).toNat :=
      ENat.toNat_le_toNat hle hnt
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hnt
    rw [← hm] at h1 ⊢
    rw [ENat.toNat_natCast] at h1
    have : ((ENat.map Nat.cast (m : ℕ∞) : WithTop ℤ).untop₀ : ℝ) = m := by simp
    rw [this]
    exact_mod_cast h1
  have hnn : ∀ u, (0 : ℝ) ≤ (D u : ℝ) := fun u => by
    exact_mod_cast hh.divisor_nonneg u
  rw [finsum_eq_sum_of_support_subset (s := F ∪ hfin.toFinset) _
    (fun u hu => Finset.mem_union_right _ (hfin.mem_toFinset.mpr hu))]
  calc ∑ u ∈ F, (zeroMult u : ℝ) ≤ ∑ u ∈ F, (D u : ℝ) := Finset.sum_le_sum hD
    _ ≤ ∑ u ∈ F ∪ hfin.toFinset, (D u : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun u _ _ => hnn u

lemma ne_one_of_mem_closedBall' {t R : ℝ} (hR : R < t) {z : ℂ}
    (hz : z ∈ closedBall (5 + t * I) R) : z ≠ 1 := by
  intro h1
  rw [h1, mem_closedBall, dist_eq_norm] at hz
  have := Complex.abs_im_le_norm (1 - (5 + t * I))
  simp at this
  linarith [le_abs_self t]

lemma circleMap_eq' (t R θ : ℝ) :
    circleMap (5 + t * I) R θ =
      ((5 + R * Real.cos θ : ℝ) : ℂ) + ((t + R * Real.sin θ : ℝ) : ℂ) * I := by
  apply Complex.ext <;> simp [circleMap, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re]

lemma log_norm_hN_le (N : ℕ) (z : ℂ) : Real.log ‖hN N z‖ ≤ ‖fN N z‖ ^ 2 := by
  rcases (norm_nonneg (hN N z)).eq_or_lt with h | h
  · rw [← h, Real.log_zero]; positivity
  · have h1 : ‖hN N z‖ ≤ 1 + ‖fN N z‖ ^ 2 := by
      unfold hN
      calc ‖1 - fN N z ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖fN N z ^ 2‖ := norm_sub_le _ _
        _ = 1 + ‖fN N z‖ ^ 2 := by rw [norm_one, norm_pow]
    have h2 := Real.log_le_log h h1
    have h3 := Real.log_le_sub_one_of_pos (show 0 < 1 + ‖fN N z‖ ^ 2 by positivity)
    linarith

/-- `|f_N(5 + it)| ≤ 2N^{−2}`. -/
lemma norm_fN_center_le {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    ‖fN N (5 + t * I)‖ ≤ 2 * (N : ℝ) ^ ((3 : ℝ) - 5) := by
  have h := norm_zeta_mul_moll_sub_one_le hN (s := 5 + t * I) (by simp; norm_num)
  simpa [fN] using h

lemma center_small {N : ℕ} (hN2 : 2 ≤ N) : 2 * (N : ℝ) ^ ((3 : ℝ) - 5) ≤ 1 / 2 := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have e : (N : ℝ) ^ ((3 : ℝ) - 5) = ((N : ℝ) ^ 2)⁻¹ := by
    rw [show (3 : ℝ) - 5 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
  rw [e]
  have : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- `−log|h(c)| ≤ 2|f(c)|²` when `|f(c)| ≤ 1/2`. -/
lemma neg_log_norm_hN_le {N : ℕ} {z : ℂ} (hz : ‖fN N z‖ ≤ 1 / 2) :
    0 < ‖hN N z‖ ∧ -Real.log ‖hN N z‖ ≤ 2 * ‖fN N z‖ ^ 2 := by
  set x := ‖fN N z‖ ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hx4 : x ≤ 1 / 4 := by rw [hx]; nlinarith [norm_nonneg (fN N z)]
  have hlow : 1 - x ≤ ‖hN N z‖ := by
    unfold hN
    have := norm_sub_norm_le (1 : ℂ) (fN N z ^ 2)
    rw [norm_one, norm_pow] at this
    linarith
  have hpos : 0 < ‖hN N z‖ := by linarith
  refine ⟨hpos, ?_⟩
  have h1 := Real.one_sub_inv_le_log_of_pos hpos
  have h2 : ‖hN N z‖⁻¹ ≤ (1 - x)⁻¹ := inv_anti₀ (by linarith) hlow
  have h3 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
  linarith

/-- **Pointwise Jensen count for `hN`.** -/
theorem count_le_circle {N : ℕ} (hN2 : 2 ≤ N) {σ κ t : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 4)
    (hσ : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) (ht : 10 ≤ t) (F : Finset ℂ)
    (hF : ∀ ρ ∈ F, IsNontrivialZero ρ ∧ σ ≤ ρ.re ∧ |ρ.im - t| ≤ κ) :
    κ / 6 * ∑ ρ ∈ F, (zeroMult ρ : ℝ) ≤
      circleAverage (fun z => ‖fN N z‖ ^ 2) (5 + t * I) (5 - σ + 2 * κ) +
        2 * (2 * (N : ℝ) ^ ((3 : ℝ) - 5)) ^ 2 := by
  set c : ℂ := 5 + t * I with hc
  set r : ℝ := 5 - σ + κ with hr
  set R : ℝ := 5 - σ + 2 * κ with hRdef
  have r_pos : 0 < r := by rw [hr]; linarith
  have r_lt_R : r < R := by rw [hr, hRdef]; linarith
  have hR : 0 < R := r_pos.trans r_lt_R
  have hR5 : R ≤ 5 := by rw [hRdef]; linarith
  have hne1 : ∀ z ∈ closedBall c R, z ≠ 1 := fun z hz =>
    ne_one_of_mem_closedBall' (by linarith) hz
  have hhR : AnalyticOnNhd ℂ (hN N) (closedBall c R) := fun z hz => analyticAt_hN N (hne1 z hz)
  have hhr : AnalyticOnNhd ℂ (hN N) (closedBall c r) :=
    hhR.mono (closedBall_subset_closedBall r_lt_R.le)
  have hN1 : 1 ≤ N := by omega
  have hfc : ‖fN N c‖ ≤ 1 / 2 := (norm_fN_center_le hN1 t).trans (center_small hN2)
  obtain ⟨hc0', hlc⟩ := neg_log_norm_hN_le hfc
  have hc0 : hN N c ≠ 0 := norm_pos_iff.mp hc0'
  have htop : ∀ z ∈ closedBall c r, analyticOrderAt (hN N) z ≠ ⊤ := by
    intro z hz htop
    have hev := analyticOrderAt_eq_top.mp htop
    have hzR : z ∈ closedBall c R := closedBall_subset_closedBall r_lt_R.le hz
    have := hhR.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_closedBall c R).isPreconnected
      hzR hev (mem_closedBall_self hR.le)
    exact hc0 this
  -- the zeros of `F` lie in the small disc
  have hFball : ∀ ρ ∈ F, ρ ∈ closedBall c r := by
    intro ρ hρ
    obtain ⟨h1, h2, h3⟩ := hF ρ hρ
    have hre1 : ρ.re < 1 := h1.2.2
    rw [mem_closedBall, dist_eq_norm]
    have hsq : ‖ρ - c‖ ^ 2 = (ρ.re - 5) ^ 2 + (ρ.im - t) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [hc]; ring
    have hb : |ρ.im - t| ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [sq_abs] at hb
    have : ‖ρ - c‖ ^ 2 ≤ r ^ 2 := by
      rw [hsq, hr]
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) r_pos.le two_ne_zero).mp this
  have hJ := sum_divisor_mul_log_le r_pos r_lt_R hhR hc0
  have hcount := sum_zeroMult_le_divisor_hN N hhr (fun z hz => hne1 z
    (closedBall_subset_closedBall r_lt_R.le hz)) htop F hFball
  have hlog : κ / 6 ≤ Real.log (R / r) := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hR r_pos)
    rw [inv_div] at h
    have : κ / 6 ≤ 1 - r / R := by
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hR]
      rw [hr, hRdef] at *; nlinarith
    linarith
  have hD0 : 0 ≤ ∑ᶠ u, (divisor (hN N) (closedBall c r) u : ℝ) :=
    finsum_nonneg fun u => by exact_mod_cast hhr.divisor_nonneg u
  have hfcont : ContinuousOn (fN N) (sphere c R) := fun z hz =>
    (differentiableAt_fN N (hne1 z (sphere_subset_closedBall hz))).continuousAt.continuousWithinAt
  have hmono : circleAverage (fun z => Real.log ‖hN N z‖) c R ≤
      circleAverage (fun z => ‖fN N z‖ ^ 2) c R := by
    apply circleAverage_mono
    · exact (hhR.mono (by rw [abs_of_pos hR]; exact sphere_subset_closedBall)).meromorphicOn
        |>.circleIntegrable_log_norm
    · exact ContinuousOn.circleIntegrable hR.le (hfcont.norm.pow 2)
    · intro z _; exact log_norm_hN_le N z
  have hlc' : -Real.log ‖hN N c‖ ≤ 2 * (2 * (N : ℝ) ^ ((3 : ℝ) - 5)) ^ 2 := by
    refine hlc.trans ?_
    have := norm_fN_center_le hN1 t
    rw [← hc] at this
    gcongr
  calc κ / 6 * ∑ ρ ∈ F, (zeroMult ρ : ℝ)
      ≤ κ / 6 * ∑ᶠ u, (divisor (hN N) (closedBall c r) u : ℝ) := by gcongr
    _ ≤ (∑ᶠ u, (divisor (hN N) (closedBall c r) u : ℝ)) * Real.log (R / r) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hlog hD0
    _ ≤ circleAverage (fun z => Real.log ‖hN N z‖) c R - Real.log ‖hN N c‖ := hJ
    _ ≤ _ := by linarith

lemma continuousOn_Phi' (N : ℕ) (R : ℝ) (hR0 : 0 ≤ R) (hR : R < 10) :
    ContinuousOn (fun p : ℝ × ℝ => ‖fN N (circleMap (5 + p.1 * I) R p.2)‖ ^ 2)
      {p | 10 ≤ p.1} := by
  intro p hp
  have h1 : ContinuousAt (fun p : ℝ × ℝ => circleMap (5 + p.1 * I) R p.2) p := by
    unfold circleMap; fun_prop
  have hne : circleMap (5 + p.1 * I) R p.2 ≠ 1 :=
    ne_one_of_mem_closedBall' (lt_of_lt_of_le hR hp) (circleMap_mem_closedBall _ hR0 _)
  have h2 : ContinuousAt (fN N) (circleMap (5 + p.1 * I) R p.2) :=
    (differentiableAt_fN N hne).continuousAt
  exact ((ContinuousAt.comp (g := fN N)
    (f := fun p : ℝ × ℝ => circleMap (5 + p.1 * I) R p.2) h2 h1).norm.pow 2).continuousWithinAt

lemma continuousOn_fN_line (N : ℕ) (σ' : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun u : ℝ => ‖fN N ((σ' : ℂ) + u * I)‖ ^ 2) (Icc a b) := by
  intro u hu
  have hne : (σ' : ℂ) + u * I ≠ 1 := line_ne_one (lt_of_lt_of_le ha hu.1).ne'
  have h1 : ContinuousAt (fun u : ℝ => (σ' : ℂ) + u * I) u := by fun_prop
  exact ((ContinuousAt.comp (g := fN N) (f := fun u : ℝ => (σ' : ℂ) + u * I)
    (differentiableAt_fN N hne).continuousAt h1).norm.pow 2).continuousWithinAt

/-- **Window count from line mean squares.** -/
theorem Nsigma_window_le {N : ℕ} (hN2 : 2 ≤ N) {σ κ T Λ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 4)
    (hσ : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) (hT : 20 ≤ T)
    (hΛ : ∀ σ' ∈ Icc (σ - 2 * κ) 11,
      ∫ u in (T - 7)..(2 * T + 7), ‖fN N ((σ' : ℂ) + u * I)‖ ^ 2 ≤ Λ) :
    κ / 6 * (2 * κ) * (Nsigma σ T (2 * T) : ℝ) ≤
      Λ + (T + 1) * (2 * (2 * (N : ℝ) ^ ((3 : ℝ) - 5)) ^ 2) := by
  set R : ℝ := 5 - σ + 2 * κ with hRdef
  have hR0 : 0 < R := by rw [hRdef]; linarith
  have hR5 : R ≤ 5 := by rw [hRdef]; linarith
  set A : ℝ := T - κ
  set B : ℝ := 2 * T + κ
  have hA : 10 ≤ A := by simp only [A]; linarith
  have hAB : A ≤ B := by simp only [A, B]; linarith
  set e : ℝ := 2 * (2 * (N : ℝ) ^ ((3 : ℝ) - 5)) ^ 2 with he
  have he0 : 0 ≤ e := by positivity
  set Φ : ℝ × ℝ → ℝ := fun p => ‖fN N (circleMap (5 + p.1 * I) R p.2)‖ ^ 2 with hΦ
  set μ : Measure ℝ := volume.restrict (Ioc A B)
  set ν : Measure ℝ := volume.restrict (Ioc 0 (2 * π))
  set G : ℝ → ℝ := fun t => circleAverage (fun z => ‖fN N z‖ ^ 2) (5 + t * I) R with hGdef
  have hG : ∀ t : ℝ, G t = (2 * π)⁻¹ * ∫ θ, Φ (t, θ) ∂ν := fun t => by
    simp only [hGdef]
    rw [circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le two_pi_pos.le]
  have hint : Integrable Φ (μ.prod ν) := by
    have hK : IsCompact (Icc A B ×ˢ Icc 0 (2 * π)) := isCompact_Icc.prod isCompact_Icc
    have hc : ContinuousOn Φ (Icc A B ×ˢ Icc 0 (2 * π)) :=
      (continuousOn_Phi' N R hR0.le (by linarith)).mono fun p hp => by
        simp only [mem_prod, mem_Icc] at hp; show 10 ≤ p.1; linarith [hp.1.1]
    have hi : IntegrableOn Φ (Icc A B ×ˢ Icc 0 (2 * π)) (volume : Measure (ℝ × ℝ)) :=
      hc.integrableOn_compact hK
    have hi' : IntegrableOn Φ (Ioc A B ×ˢ Ioc 0 (2 * π)) (volume : Measure (ℝ × ℝ)) :=
      hi.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    simp only [μ, ν]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hi'
  have hH : Integrable (fun t => ∫ θ, Φ (t, θ) ∂ν) μ := hint.integral_prod_left
  -- inner bound, for each `θ`
  have hinner : ∀ θ : ℝ, ∫ t, Φ (t, θ) ∂μ ≤ Λ := by
    intro θ
    set σθ : ℝ := 5 + R * Real.cos θ
    set d : ℝ := R * Real.sin θ
    have hσθ : σθ ∈ Icc (σ - 2 * κ) 11 := by
      have := Real.neg_one_le_cos θ; have := Real.cos_le_one θ
      constructor <;> nlinarith
    have hd : |d| ≤ R := by
      rw [abs_mul, abs_of_pos hR0]
      exact mul_le_of_le_one_right hR0.le (Real.abs_sin_le_one θ)
    have hd' := abs_le.mp hd
    set F : ℝ → ℝ := fun u => ‖fN N ((σθ : ℂ) + u * I)‖ ^ 2
    have hΦF : ∀ t, Φ (t, θ) = F (t + d) := fun t => by
      simp only [hΦ, F, circleMap_eq']; rfl
    have hFi : IntervalIntegrable F volume (T - 7) (2 * T + 7) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by linarith)]
      exact continuousOn_fN_line N σθ (by linarith)
    calc ∫ t, Φ (t, θ) ∂μ = ∫ t in A..B, F (t + d) := by
          rw [intervalIntegral.integral_of_le hAB]; simp_rw [hΦF]; rfl
      _ = ∫ u in A + d..B + d, F u := intervalIntegral.integral_comp_add_right F d
      _ ≤ ∫ u in (T - 7)..(2 * T + 7), F u := by
          refine intervalIntegral.integral_mono_interval (by simp only [A]; linarith)
            (by linarith) (by simp only [B]; linarith)
            (Eventually.of_forall fun u => by positivity) hFi
      _ ≤ Λ := hΛ σθ hσθ
  have hGi : IntervalIntegrable G volume A B := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hAB,
      show G = fun t => (2 * π)⁻¹ * ∫ θ, Φ (t, θ) ∂ν from funext hG]
    exact hH.const_mul _
  have hGle : ∫ t in A..B, G t ≤ Λ := by
    rw [show G = fun t => (2 * π)⁻¹ * ∫ θ, Φ (t, θ) ∂ν from funext hG]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hAB]
    have hswap := integral_integral_swap (f := fun t θ => Φ (t, θ)) (μ := μ) (ν := ν) hint
    change (2 * π)⁻¹ * ∫ t, ∫ θ, Φ (t, θ) ∂ν ∂μ ≤ _
    rw [hswap]
    have hν : ∫ _θ, Λ ∂ν = 2 * π * Λ := by
      simp [ν, Real.volume_real_Ioc_of_le two_pi_pos.le]
    have hb : ∫ θ, ∫ t, Φ (t, θ) ∂μ ∂ν ≤ 2 * π * Λ := by
      rw [← hν]
      refine integral_mono_of_nonneg (Eventually.of_forall fun θ =>
        integral_nonneg fun t => by positivity) (integrable_const _)
        (Eventually.of_forall hinner)
    have hpi : 0 < (2 * π)⁻¹ := by positivity
    calc (2 * π)⁻¹ * ∫ θ, ∫ t, Φ (t, θ) ∂μ ∂ν ≤ (2 * π)⁻¹ * (2 * π * Λ) :=
          mul_le_mul_of_nonneg_left hb hpi.le
      _ = Λ := by field_simp
  -- the zeros, each counted on a window of length `2κ`
  set S : Set ℂ := zerosIn T (2 * T) ∩ {ρ | σ ≤ ρ.re}
  have hS : S.Finite := (zerosIn_finite T (2 * T)).subset inter_subset_left
  set FS := hS.toFinset
  have hNs : (Nsigma σ T (2 * T) : ℝ) = ∑ ρ ∈ FS, (zeroMult ρ : ℝ) := by
    rw [Nsigma, finsum_mem_eq_finite_toFinset_sum _ hS]; push_cast; rfl
  have hmem : ∀ ρ ∈ FS, IsNontrivialZero ρ ∧ T < ρ.im ∧ ρ.im ≤ 2 * T ∧ σ ≤ ρ.re := by
    intro ρ hρ
    rw [Set.Finite.mem_toFinset] at hρ
    exact ⟨hρ.1.1, hρ.1.2.1, hρ.1.2.2, hρ.2⟩
  set φ : ℂ → ℝ → ℝ := fun ρ => (Icc (ρ.im - κ) (ρ.im + κ)).indicator fun _ => (1 : ℝ)
  have hφint : ∀ ρ ∈ FS, ∫ t in A..B, φ ρ t = 2 * κ := by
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
  have hL0 : 0 < κ / 6 := by positivity
  have hpt : ∀ t ∈ Icc A B, ∑ ρ ∈ FS, (zeroMult ρ : ℝ) * φ ρ t ≤ (G t + e) / (κ / 6) := by
    intro t ht
    have ht10 : 10 ≤ t := le_trans hA ht.1
    set F' := FS.filter fun ρ => t ∈ Icc (ρ.im - κ) (ρ.im + κ)
    have hsum : ∑ ρ ∈ FS, (zeroMult ρ : ℝ) * φ ρ t = ∑ ρ ∈ F', (zeroMult ρ : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      simp only [φ, indicator_apply, mul_ite, mul_one, mul_zero]
    have hF' : ∀ ρ ∈ F', IsNontrivialZero ρ ∧ σ ≤ ρ.re ∧ |ρ.im - t| ≤ κ := by
      intro ρ hρ
      rw [Finset.mem_filter] at hρ
      obtain ⟨hz, -, -, hre⟩ := hmem ρ hρ.1
      refine ⟨hz, hre, ?_⟩
      rw [abs_le]; constructor <;> linarith [hρ.2.1, hρ.2.2]
    have hc := count_le_circle hN2 hκ hκ' hσ hσ1 ht10 F' hF'
    rw [hsum, le_div_iff₀ hL0, mul_comm]
    exact hc
  have hmono := intervalIntegral.integral_mono_on hAB hsumi
    ((hGi.add intervalIntegrable_const).div_const (κ / 6)) hpt
  rw [intervalIntegral.integral_finsetSum fun ρ _ => hφi ρ] at hmono
  have hlhs : ∑ ρ ∈ FS, ∫ t in A..B, (zeroMult ρ : ℝ) * φ ρ t =
      2 * κ * ∑ ρ ∈ FS, (zeroMult ρ : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [intervalIntegral.integral_const_mul, hφint ρ hρ]; ring
  rw [hlhs, intervalIntegral.integral_div,
    intervalIntegral.integral_add hGi intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hmono
  rw [hNs]
  have hBA : B - A ≤ T + 1 := by simp only [A, B]; linarith
  have key := (le_div_iff₀ hL0).mp hmono
  have h2 : (B - A) * e ≤ (T + 1) * e := mul_le_mul_of_nonneg_right hBA he0
  nlinarith

end LeanClassics.DensityHyp
