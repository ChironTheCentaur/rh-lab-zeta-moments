/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/ZetaFourthMoment.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import LeanClassics.ZetaMeanSquare



/-!
# For `σ > 1`, `(1/T) ∫_0^T |ζ(σ + it)|⁴ dt → ζ(2σ)⁴/ζ(4σ)`

`tendsto_mean_fourth_zeta`: for `σ > 1`,
`(1/T) ∫_0^T |ζ(σ + it)|⁴ dt → ∑_{n ≥ 1} d(n)² n^{−2σ}` as `T → ∞`, where `d = σ₀` counts divisors;
`tendsto_mean_fourth_zeta'`: the limit is `|ζ(2σ)|⁴/|ζ(4σ)|`, by
`tsum_sigma_zero_sq`: `∑ d(n)² n^{−s} = ζ(s)⁴/ζ(2s)` for `Re s > 2` (only this range is proved
here).

Proof. `ζ(s)² = ∑ d(n) n^{−s}` for `Re s > 1` (`sq_zeta_eq`, from Mathlib's `LSeries_mul'` and
`zeta_mul_pow_eq_sigma`), then `ZetaMeanSquare.tendsto_mean_sq` with `a_n = d(n + 1)(n + 1)^{−σ}`,
`λ_n = −log(n + 1)`. For `tsum_sigma_zero_sq`, Mathlib's `EulerProduct.eulerProduct` with Euler
factor `∑_e (e + 1)² x^e = (1 + x)/(1 − x)³ = (1 − x²)/(1 − x)⁴`, `x = p^{−s}`, compared with
`riemannZeta_eulerProduct` at `s` and `2s`.
-/

@[expose] public section

open Complex Real Set Filter Topology ArithmeticFunction LSeries
open scoped LSeries.notation ArithmeticFunction.zeta

noncomputable section

namespace LeanClassics.ZetaFourthMoment

open LeanClassics.ZetaMeanSquare (term_eq tendsto_mean_sq)

/-- `ζ(s)² = ∑ d(n) n^{−s}` for `Re s > 1`, with the series absolutely convergent. -/
lemma sq_zeta_eq {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => ((sigma 0 n : ℕ) : ℂ)) s = riemannZeta s ^ 2 ∧
      LSeriesSummable (fun n => ((sigma 0 n : ℕ) : ℂ)) s := by
  set Z : ArithmeticFunction ℂ := ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)
  have hZ : ⇑Z = fun n => ((ζ n : ℕ) : ℂ) := by funext n; simp [Z]
  have h1 : (fun n => ((sigma 0 n : ℕ) : ℂ)) = ⇑(Z * Z) := by
    rw [← zeta_mul_pow_eq_sigma, pow_zero_eq_zeta]
    funext n; simp only [Z, ← natCoe_mul, natCoe_apply]
  have hsZ : LSeriesSummable ⇑Z s := by rw [hZ]; exact LSeriesSummable_zeta_iff.mpr hs
  refine ⟨?_, ?_⟩
  · rw [h1, LSeries_mul' hsZ hsZ, hZ, LSeries_zeta_eq_riemannZeta hs, sq]
  · rw [h1]; exact LSeriesSummable_mul hsZ hsZ

/-- `d(n + 1)(n + 1)^{−σ}` is summable for `σ > 1`. -/
lemma summable_sigma_zero {σ : ℝ} (hσ : 1 < σ) :
    Summable fun n : ℕ => ((sigma 0 (n + 1) : ℕ) : ℝ) * ((n : ℝ) + 1) ^ (-σ) := by
  have h := ((summable_nat_add_iff 1).mpr ((sq_zeta_eq (s := (σ : ℂ)) (by simpa using hσ)).2.norm))
  refine h.congr fun n => ?_
  rw [term_of_ne_zero (Nat.succ_ne_zero n), norm_div, Complex.norm_natCast,
    Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n), Complex.ofReal_re,
    Real.rpow_neg (by positivity), div_eq_mul_inv]
  push_cast; ring

/-- `ζ(s)² = ∑_{n ≥ 0} d(n + 1)/(n + 1)^s` for `Re s > 1`. -/
lemma sq_zeta_eq_tsum {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s ^ 2 = ∑' n : ℕ, ((sigma 0 (n + 1) : ℕ) : ℂ) * (1 / ((n : ℂ) + 1) ^ s) := by
  obtain ⟨h, hsum⟩ := sq_zeta_eq hs
  rw [← h, LSeries, hsum.tsum_eq_zero_add, term_zero, zero_add]
  refine tsum_congr fun n => ?_
  rw [term_of_ne_zero (Nat.succ_ne_zero n)]
  push_cast
  ring

/-- **For `σ > 1`, `(1/T) ∫_0^T |ζ(σ + it)|⁴ dt → ∑_{n ≥ 1} d(n)² n^{−2σ}`.** -/
theorem tendsto_mean_fourth_zeta {σ : ℝ} (hσ : 1 < σ) :
    Tendsto (fun T => (1 / T) * ∫ t in (0 : ℝ)..T, ‖riemannZeta ((σ : ℂ) + t * I)‖ ^ 4)
      atTop (𝓝 (∑' n : ℕ, ((sigma 0 (n + 1) : ℕ) : ℝ) ^ 2 * (((n : ℝ) + 1) ^ (-σ)) ^ 2)) := by
  set a : ℕ → ℂ := fun n => ((((sigma 0 (n + 1) : ℕ) : ℝ) * ((n : ℝ) + 1) ^ (-σ) : ℝ) : ℂ)
  set lam : ℕ → ℝ := fun n => -Real.log ((n : ℝ) + 1)
  have hinj : Function.Injective lam := by
    intro m n h
    have h' : Real.log ((m : ℝ) + 1) = Real.log ((n : ℝ) + 1) := by
      simpa [lam] using h
    have := Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < (m : ℝ) + 1))
      (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)) h'
    exact_mod_cast add_right_cancel this
  have hna : ∀ n, ‖a n‖ = ((sigma 0 (n + 1) : ℕ) : ℝ) * ((n : ℝ) + 1) ^ (-σ) := fun n => by
    simp only [a, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (by positivity)
  have ha : Summable fun n => ‖a n‖ := by
    simp only [hna]; exact summable_sigma_zero hσ
  have hne : ∀ t : ℝ, (σ : ℂ) + t * I ≠ 1 := fun t h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hFc : Continuous fun t : ℝ => riemannZeta ((σ : ℂ) + t * I) ^ 2 := by
    rw [continuous_iff_continuousAt]
    intro t
    exact ((differentiableAt_riemannZeta (hne t)).continuousAt.comp
      (f := fun t : ℝ => (σ : ℂ) + t * I) (by fun_prop)).pow 2
  have hF : ∀ t : ℝ, riemannZeta ((σ : ℂ) + t * I) ^ 2 =
      ∑' n, a n * cexp ((lam n : ℂ) * t * I) := fun t => by
    rw [sq_zeta_eq_tsum (by simpa using hσ)]
    refine tsum_congr fun n => ?_
    rw [term_eq n σ t]
    simp only [a, lam]
    push_cast
    ring
  have h := tendsto_mean_sq hinj ha hFc hF
  simp only [norm_pow, ← pow_mul] at h
  convert h using 2
  refine tsum_congr fun n => ?_
  rw [hna, mul_pow]

/-- `∑_e (e + 1)² x^e = (1 + x)/(1 − x)³` for `‖x‖ < 1`. -/
lemma hasSum_sq_geometric {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun e : ℕ => ((e : ℂ) + 1) ^ 2 * x ^ e) ((1 + x) / (1 - x) ^ 3) := by
  have h2 := hasSum_choose_mul_geometric_of_norm_lt_one 2 hx
  have h1 := hasSum_choose_mul_geometric_of_norm_lt_one 1 hx
  have h := (h2.mul_left 2).sub h1
  have hx1 : (1 : ℂ) - x ≠ 0 := by
    intro h0
    have : x = 1 := by linear_combination -h0
    rw [this, norm_one] at hx
    exact lt_irrefl _ hx
  have e1 : (fun e : ℕ => ((e : ℂ) + 1) ^ 2 * x ^ e) = fun b : ℕ =>
      2 * (((b + 2).choose 2 : ℕ) * x ^ b) - ((b + 1).choose 1 : ℕ) * x ^ b := by
    funext e
    rw [Nat.cast_choose_two, Nat.choose_one_right]
    push_cast
    ring
  have e2 : (1 + x) / (1 - x) ^ 3 = 2 * (1 / (1 - x) ^ (2 + 1)) - 1 / (1 - x) ^ (1 + 1) := by
    field_simp
    ring
  rw [e1, e2]
  exact h

/-- `∑ d(n)² n^{−s} = ζ(s)⁴/ζ(2s)` for `Re s > 2`. -/
lemma tsum_sigma_zero_sq {s : ℂ} (hs : 2 < s.re) :
    ∑' n : ℕ, ((sigma 0 n : ℕ) : ℂ) ^ 2 * (n : ℂ) ^ (-s) =
      riemannZeta s ^ 4 / riemannZeta (2 * s) := by
  set f : ℕ → ℂ := fun n => ((sigma 0 n : ℕ) : ℂ) ^ 2 * (n : ℂ) ^ (-s)
  have hf₁ : f 1 = 1 := by simp [f]
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := fun {m n} h => by
    simp only [f]
    rw [isMultiplicative_sigma.map_mul_of_coprime h, Nat.cast_mul, Nat.cast_mul,
      natCast_mul_natCast_cpow]
    ring
  have hf₀ : f 0 = 0 := by simp [f]
  -- summability, through `d(n) n^{−Re s/2}`
  set u : ℝ := s.re / 2
  have hu : 1 < u := by simp only [u]; linarith
  have hg := (sq_zeta_eq (s := (u : ℂ)) (by simpa using hu)).2.norm
  set S := ∑' n, ‖term (fun n => ((sigma 0 n : ℕ) : ℂ)) (u : ℂ) n‖
  have hgS : ∀ n, ‖term (fun n => ((sigma 0 n : ℕ) : ℂ)) (u : ℂ) n‖ ≤ S := fun n =>
    hg.le_tsum n fun _ _ => norm_nonneg _
  have hfn : ∀ n, ‖f n‖ = ‖term (fun n => ((sigma 0 n : ℕ) : ℂ)) (u : ℂ) n‖ ^ 2 := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hf₀]
    rw [norm_term_eq, if_neg hn]
    simp only [f, norm_mul, norm_pow, Complex.norm_natCast,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.neg_re,
      Complex.ofReal_re]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ u), ← Real.rpow_mul hn0.le,
      Real.rpow_neg hn0.le, div_eq_mul_inv]
    congr 3
    simp only [u]; push_cast; ring
  have hsum : Summable fun n => ‖f n‖ := by
    refine (hg.mul_left S).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    rw [hfn, sq]
    exact mul_le_mul_of_nonneg_right (hgS n) (norm_nonneg _)
  have hE := EulerProduct.eulerProduct hf₁ hmul hsum hf₀
  have hs1 : 1 < s.re := by linarith
  have hfac : ∀ p : ℕ, p.Prime → ∑' e : ℕ, f (p ^ e) =
      (1 + (p : ℂ) ^ (-s)) / (1 - (p : ℂ) ^ (-s)) ^ 3 := fun p hp => by
    have hxn : ‖(p : ℂ) ^ (-s)‖ < 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hp.pos]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt)
        (by simp; linarith)
    rw [← (hasSum_sq_geometric hxn).tsum_eq]
    refine tsum_congr fun e => ?_
    simp only [f]
    rw [sigma_zero_apply_prime_pow hp, Nat.cast_pow, ← cpow_nat_mul,
      ← natCast_cpow_natCast_mul]
    push_cast; ring_nf
  have hs2 : 1 < (2 * s).re := by simp; linarith
  have hz2 : riemannZeta (2 * s) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs2
  have hA := (riemannZeta_eulerProduct hs1).pow 4
  have hB := (riemannZeta_eulerProduct hs2).inv₀ hz2
  have hAB := hA.mul hB
  refine tendsto_nhds_unique (hE.congr fun n => ?_) (by simpa [div_eq_mul_inv] using hAB)
  rw [← Finset.prod_pow, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp := (Nat.mem_primesBelow.mp hp).2
  rw [hfac p hpp]
  have hx : (p : ℂ) ^ (-s) ≠ 1 := by
    intro h
    have := congrArg norm h
    rw [Complex.norm_natCast_cpow_of_pos hpp.pos, norm_one] at this
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
    have : (p : ℝ) ^ (-s).re < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by simp; linarith)
    linarith
  have e2 : (p : ℂ) ^ (-(2 * s)) = ((p : ℂ) ^ (-s)) ^ 2 := by
    rw [show -(2 * s) = ((2 : ℕ) : ℂ) * (-s) by push_cast; ring, cpow_nat_mul]
  rw [e2]
  have h1 : (1 : ℂ) - (p : ℂ) ^ (-s) ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp
  ring

/-- **For `σ > 1`, `(1/T) ∫_0^T |ζ(σ + it)|⁴ dt → |ζ(2σ)|⁴/|ζ(4σ)|`.** -/
theorem tendsto_mean_fourth_zeta' {σ : ℝ} (hσ : 1 < σ) :
    Tendsto (fun T => (1 / T) * ∫ t in (0 : ℝ)..T, ‖riemannZeta ((σ : ℂ) + t * I)‖ ^ 4)
      atTop (𝓝 (‖riemannZeta ((2 * σ : ℝ) : ℂ)‖ ^ 4 / ‖riemannZeta ((4 * σ : ℝ) : ℂ)‖)) := by
  convert tendsto_mean_fourth_zeta hσ using 2
  set Q := ∑' n : ℕ, ((sigma 0 (n + 1) : ℕ) : ℝ) ^ 2 * (((n : ℝ) + 1) ^ (-σ)) ^ 2
  have hQ0 : 0 ≤ Q := tsum_nonneg fun _ => by positivity
  have key : (Q : ℂ) =
      riemannZeta ((2 * σ : ℝ) : ℂ) ^ 4 / riemannZeta (2 * ((2 * σ : ℝ) : ℂ)) := by
    rw [← tsum_sigma_zero_sq (by simp; linarith), Complex.ofReal_tsum]
    have hsupp : Function.support (fun n : ℕ => ((sigma 0 n : ℕ) : ℂ) ^ 2 *
        (n : ℂ) ^ (-((2 * σ : ℝ) : ℂ))) ⊆ Set.range Nat.succ := by
      intro n hn
      rcases n with _ | n
      · simp at hn
      · exact ⟨n, rfl⟩
    rw [← (Nat.succ_injective).tsum_eq hsupp]
    refine tsum_congr fun n => ?_
    have hx : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have e : (((n : ℝ) + 1) ^ (-σ)) ^ 2 = ((n : ℝ) + 1) ^ (-(2 * σ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; congr 1; push_cast; ring
    rw [e, Complex.ofReal_mul, Complex.ofReal_cpow hx.le, Nat.succ_eq_add_one]
    push_cast
    ring
  rw [show (2 : ℂ) * ((2 * σ : ℝ) : ℂ) = ((4 * σ : ℝ) : ℂ) by push_cast; ring] at key
  rw [← norm_pow, ← norm_div, ← key, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hQ0]

end LeanClassics.ZetaFourthMoment
