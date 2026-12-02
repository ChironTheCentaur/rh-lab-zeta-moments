/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/DensityMeanSquare.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import LeanClassics.DensityMV
public import LeanClassics.DensityTail



/-!
# Mean square of `ζ` on `Re s = σ > 1/2`: `∫_1^X |ζ(σ + it)|² dt ≪ X`, uniformly in `σ`

`integral_norm_sq_zeta_le`: for `1/2 < σ₁ ≤ σ₂` there is `C` with
`∫_1^X |ζ(σ + it)|² dt ≤ C X` for all `σ ∈ [σ₁, σ₂]` and `X ≥ 1` (Hardy–Littlewood's upper bound;
the asymptotic `∼ ζ(2σ) X` is not proved here).

Proof. With `N = ⌈X⌉`, PNT+'s Euler–Maclaurin form (`Zeta0EqZeta`, vendored in zeta23) writes
`ζ(s) = ∑_{n<N} (n+1)^{−s} − N^{1−s}/(1 − s) − N^{−s}/2 + s ∫_N^∞ (⌊x⌋ + 1/2 − x) x^{−s−1} dx`.
The Dirichlet polynomial has mean square `≤ X ∑ (n+1)^{−2σ₁} + 52 N` (`DensityMV`,
Montgomery–Vaughan),
`|N^{1−s}/(1 − s)|² ≤ N/t²` integrates to `≤ N`, `|N^{−s}/2|² ≤ 1/4`, and the remainder has mean
square `≤ (σ₂² + X²) (π/2) N^{−2σ} ≤ (π/2)(σ₂² + X)` (`DensityTail`, Plancherel). Then
`|a + b + c + d|² ≤ 4(|a|² + |b|² + |c|² + |d|²)`.
-/

@[expose] public section

open Complex Real Set MeasureTheory Filter

noncomputable section

namespace LeanClassics.Density

lemma line_ne_one {σ t : ℝ} (ht : t ≠ 0) : (σ : ℂ) + t * I ≠ 1 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  exact ht this

lemma continuousOn_norm_sq_zeta_line (σ : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ => ‖riemannZeta ((σ : ℂ) + t * I)‖ ^ 2) (Icc a b) := by
  intro t ht
  have ht0 : t ≠ 0 := (lt_of_lt_of_le ha ht.1).ne'
  have h1 : ContinuousAt (fun t : ℝ => (σ : ℂ) + t * I) t := by fun_prop
  have h2 : ContinuousAt riemannZeta ((σ : ℂ) + t * I) :=
    (differentiableAt_riemannZeta (line_ne_one ht0)).continuousAt
  exact ((ContinuousAt.comp (g := riemannZeta) (f := fun t : ℝ => (σ : ℂ) + t * I) h2 h1).norm.pow
    2).continuousWithinAt

lemma zeta_split {σ t : ℝ} (hσ : 0 < σ) (ht : t ≠ 0) {N : ℕ} (hN : 0 < N) :
    riemannZeta ((σ : ℂ) + t * I) =
      (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I))
      + (-((N : ℂ) ^ (1 - ((σ : ℂ) + t * I)))) / (1 - ((σ : ℂ) + t * I))
      + (-((N : ℂ) ^ (-((σ : ℂ) + t * I)))) / 2
      + ((σ : ℂ) + t * I) * tailFn N σ t := by
  set s : ℂ := (σ : ℂ) + t * I with hs
  have hre : 0 < s.re := by simpa [hs] using hσ
  have hs0 : s ≠ 0 := fun h => by rw [h] at hre; simp at hre
  rw [← Zeta0EqZeta hN hre (line_ne_one ht), riemannZeta0, Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_cpow hs0, div_zero, add_zero, Nat.cast_add, Nat.cast_one]
  rfl

/-- `|a + b + c + d|² ≤ 4(|a|² + |b|² + |c|² + |d|²)`. -/
lemma norm_add4_sq_le (a b c d : ℂ) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have h : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := norm_add₄_le
  have h0 : 0 ≤ ‖a + b + c + d‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
    sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖), norm_nonneg a,
    norm_nonneg b, norm_nonneg c, norm_nonneg d]

lemma continuous_dirichlet (σ : ℝ) (N : ℕ) :
    Continuous fun t : ℝ => ‖∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I)‖ ^ 2 := by
  have e : (fun t : ℝ => ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I)) =
      fun t : ℝ => ∑ n ∈ Finset.range N, ((((n : ℝ) + 1) ^ (-σ) : ℝ) : ℂ) *
        cexp (((-Real.log ((n : ℝ) + 1) : ℝ) : ℂ) * t * I) := by
    funext t
    exact Finset.sum_congr rfl fun n _ => ZetaMeanSquare.term_eq n σ t
  have hc : Continuous fun t : ℝ =>
      ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I) := by
    rw [e]; exact continuous_finsetSum _ fun n _ => ZetaMeanSquare.continuous_term _ _
  exact hc.norm.pow 2

/-- **Mean square of `ζ` on `Re s = σ`, explicit.** For `1/2 < σ₁ ≤ σ ≤ σ₂` and `X ≥ 1`,
`∫₁^X |ζ(σ + it)|² dt ≤ (4 ∑_{n≥1} n^{−2σ₁} + 416 + 9 + 2π(σ₂² + 1)) X`. -/
theorem integral_norm_sq_zeta_le_explicit {σ₁ σ₂ : ℝ} (h₁ : 1 / 2 < σ₁) {σ : ℝ}
    (hσ : σ ∈ Icc σ₁ σ₂) {X : ℝ} (hX : 1 ≤ X) :
    ∫ t in (1 : ℝ)..X, ‖riemannZeta ((σ : ℂ) + t * I)‖ ^ 2 ≤
      (4 * ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(2 * σ₁)) + 416 + 9 + 2 * π * (σ₂ ^ 2 + 1)) * X := by
  have hsum : Summable fun n : ℕ => ((n : ℝ) + 1) ^ (-(2 * σ₁)) := by
    have := (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 2 * σ₁))
    have h' := (summable_nat_add_iff 1).mpr this
    refine h'.congr fun n => ?_
    push_cast
    rw [Real.rpow_neg (by positivity)]
  set S₁ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(2 * σ₁)) with hS₁
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hσh : 1 / 2 ≤ σ := by linarith [hσ.1]
  set N : ℕ := ⌈X⌉₊ with hNdef
  have hXN : X ≤ N := Nat.le_ceil X
  have hNX : (N : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hN1 : (1 : ℝ) ≤ N := le_trans hX hXN
  have hN : 0 < N := by exact_mod_cast (lt_of_lt_of_le one_pos hN1)
  have hNr : (0 : ℝ) < N := by linarith
  set A : ℝ → ℂ := fun t => ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I) with hA
  -- the pointwise bound on `[1, X]`
  have hpt : ∀ t ∈ Icc (1 : ℝ) X, ‖riemannZeta ((σ : ℂ) + t * I)‖ ^ 2 ≤
      4 * ‖A t‖ ^ 2 + 4 * ((N : ℝ) * (t ^ (-2 : ℝ))) + 1 +
        4 * (σ₂ ^ 2 + X ^ 2) * ‖tailFn N σ t‖ ^ 2 := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ht.1
    set s : ℂ := (σ : ℂ) + t * I with hs
    have hsre : s.re = σ := by simp [hs]
    have hsim : s.im = t := by simp [hs]
    rw [zeta_split hσ0 ht0.ne' hN]
    refine (norm_add4_sq_le _ _ _ _).trans ?_
    have hB : ‖(-((N : ℂ) ^ (1 - s))) / (1 - s)‖ ^ 2 ≤ (N : ℝ) * t ^ (-2 : ℝ) := by
      rw [norm_div, norm_neg, Complex.norm_natCast_cpow_of_pos hN]
      have h1s : t ≤ ‖1 - s‖ := by
        have := Complex.abs_im_le_norm (1 - s)
        simp [hs] at this
        rwa [abs_of_pos ht0] at this
      have hre1 : (1 - s).re = 1 - σ := by simp [hs]
      rw [hre1, div_pow, Real.rpow_neg ht0.le, Real.rpow_two]
      have hpow : ((N : ℝ) ^ (1 - σ)) ^ 2 ≤ N := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNr.le]
        calc (N : ℝ) ^ ((1 - σ) * ((2 : ℕ) : ℝ)) ≤ (N : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith)
          _ = N := Real.rpow_one _
      rw [div_eq_mul_inv]
      gcongr
    have hC : ‖(-((N : ℂ) ^ (-s))) / 2‖ ^ 2 ≤ 1 / 4 := by
      rw [norm_div, norm_neg, Complex.norm_natCast_cpow_of_pos hN]
      have : (N : ℝ) ^ (-s).re ≤ 1 := by
        apply Real.rpow_le_one_of_one_le_of_nonpos hN1
        simp [hs]; linarith
      have h0 : 0 ≤ (N : ℝ) ^ (-s).re := Real.rpow_nonneg hNr.le _
      rw [show ‖(2 : ℂ)‖ = 2 by simp, div_pow]
      nlinarith
    have hD : ‖s * tailFn N σ t‖ ^ 2 ≤ (σ₂ ^ 2 + X ^ 2) * ‖tailFn N σ t‖ ^ 2 := by
      rw [norm_mul, mul_pow]
      gcongr
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hsre]
      simp only [hs, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
      have h1 : σ * σ ≤ σ₂ ^ 2 := by nlinarith [hσ.2]
      have h2 : t * t ≤ X ^ 2 := by nlinarith [ht.2]
      linarith
    linarith
  -- integrability
  have hiA : IntervalIntegrable (fun t => 4 * ‖A t‖ ^ 2) volume 1 X :=
    ((continuous_dirichlet σ N).const_mul 4).intervalIntegrable _ _
  have hiB : IntervalIntegrable (fun t : ℝ => 4 * ((N : ℝ) * (t ^ (-2 : ℝ)))) volume 1 X := by
    refine (ContinuousOn.intervalIntegrable ?_)
    rw [uIcc_of_le hX]
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.mul continuousOn_const ?_)
    exact fun t ht => (Real.continuousAt_rpow_const _ _ (Or.inl
      (lt_of_lt_of_le one_pos ht.1).ne')).continuousWithinAt
  have hiD : IntervalIntegrable (fun t => 4 * (σ₂ ^ 2 + X ^ 2) * ‖tailFn N σ t‖ ^ 2) volume 1 X :=
    ((integrable_norm_sq_tailFn hσh hNr).const_mul _).intervalIntegrable
  have hiZ : IntervalIntegrable (fun t : ℝ => ‖riemannZeta ((σ : ℂ) + t * I)‖ ^ 2) volume 1 X := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hX]
    exact continuousOn_norm_sq_zeta_line σ one_pos
  have hmono := intervalIntegral.integral_mono_on hX hiZ
    (((hiA.add hiB).add intervalIntegrable_const).add hiD) hpt
  refine hmono.trans ?_
  rw [intervalIntegral.integral_add ((hiA.add hiB).add intervalIntegrable_const) hiD,
    intervalIntegral.integral_add (hiA.add hiB) intervalIntegrable_const,
    intervalIntegral.integral_add hiA hiB, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
  -- the four integrals
  have IA := integral_norm_sq_dirichlet_le hσh N 1 X
  have hSN : ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(2 * σ)) ≤ S₁ := by
    refine le_trans (Finset.sum_le_sum fun n _ => ?_) (hsum.sum_le_tsum _ fun n _ => by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
      (by linarith [hσ.1])
  have hS0 : 0 ≤ ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(2 * σ)) :=
    Finset.sum_nonneg fun n _ => by positivity
  have IB : ∫ t in (1 : ℝ)..X, t ^ (-2 : ℝ) ≤ 1 := by
    rw [integral_rpow (Or.inr ⟨by norm_num, by
      rw [uIcc_of_le hX]; exact fun h => by linarith [h.1]⟩)]
    norm_num
    have : 0 < X ^ (-1 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    linarith
  have ID := integral_norm_sq_tail_le hσh hNr hX
  have hND : (σ₂ ^ 2 + X ^ 2) * (π / 2 * (N : ℝ) ^ (-(2 * σ))) ≤ π / 2 * ((σ₂ ^ 2 + 1) * X) := by
    have hNp : (N : ℝ) ^ (-(2 * σ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
    have hX2 : X ^ 2 * (N : ℝ) ^ (-(2 * σ)) ≤ X := by
      have h1 : (N : ℝ) ^ (-(2 * σ)) ≤ X ^ (-(2 * σ)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hXN (by linarith)
      have h2 : X ^ 2 * X ^ (-(2 * σ)) = X ^ (2 - 2 * σ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith)]; push_cast; ring_nf
      have h3 : X ^ (2 - 2 * σ) ≤ X ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX (by linarith)
      rw [Real.rpow_one] at h3
      calc X ^ 2 * (N : ℝ) ^ (-(2 * σ)) ≤ X ^ 2 * X ^ (-(2 * σ)) := by gcongr
        _ ≤ X := by rw [h2]; exact h3
    have hNp0 : 0 ≤ (N : ℝ) ^ (-(2 * σ)) := Real.rpow_nonneg hNr.le _
    have hπ : 0 < π := Real.pi_pos
    have h4 : σ₂ ^ 2 * (N : ℝ) ^ (-(2 * σ)) ≤ σ₂ ^ 2 * X := by
      calc σ₂ ^ 2 * (N : ℝ) ^ (-(2 * σ)) ≤ σ₂ ^ 2 * 1 := by gcongr
        _ ≤ σ₂ ^ 2 * X := by gcongr
    calc (σ₂ ^ 2 + X ^ 2) * (π / 2 * (N : ℝ) ^ (-(2 * σ)))
        = π / 2 * (σ₂ ^ 2 * (N : ℝ) ^ (-(2 * σ)) + X ^ 2 * (N : ℝ) ^ (-(2 * σ))) := by ring
      _ ≤ π / 2 * (σ₂ ^ 2 * X + X) := by gcongr
      _ = π / 2 * ((σ₂ ^ 2 + 1) * X) := by ring
  have hπ : 0 < π := Real.pi_pos
  have hIDp : 0 ≤ ∫ t in (1 : ℝ)..X, ‖tailFn N σ t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hX fun t _ => by positivity
  have hS₁0 : 0 ≤ S₁ := tsum_nonneg fun n => by positivity
  have hD2 : 4 * (σ₂ ^ 2 + X ^ 2) * ∫ t in (1 : ℝ)..X, ‖tailFn N σ t‖ ^ 2 ≤
      4 * (π / 2 * ((σ₂ ^ 2 + 1) * X)) := by
    calc 4 * (σ₂ ^ 2 + X ^ 2) * ∫ t in (1 : ℝ)..X, ‖tailFn N σ t‖ ^ 2
        = 4 * ((σ₂ ^ 2 + X ^ 2) * ∫ t in (1 : ℝ)..X, ‖tailFn N σ t‖ ^ 2) := by ring
      _ ≤ 4 * ((σ₂ ^ 2 + X ^ 2) * (π / 2 * (N : ℝ) ^ (-(2 * σ)))) := by gcongr
      _ ≤ 4 * (π / 2 * ((σ₂ ^ 2 + 1) * X)) := by gcongr
  simp only [smul_eq_mul, mul_one]
  nlinarith

/-- **Mean square of `ζ` on `Re s = σ`, uniformly for `σ` in a compact subset of `(1/2, ∞)`.** -/
theorem integral_norm_sq_zeta_le {σ₁ σ₂ : ℝ} (h₁ : 1 / 2 < σ₁) :
    ∃ C : ℝ, ∀ σ ∈ Icc σ₁ σ₂, ∀ X : ℝ, 1 ≤ X →
      ∫ t in (1 : ℝ)..X, ‖riemannZeta ((σ : ℂ) + t * I)‖ ^ 2 ≤ C * X :=
  ⟨_, fun _ hσ _ hX => integral_norm_sq_zeta_le_explicit h₁ hσ hX⟩

end LeanClassics.Density
