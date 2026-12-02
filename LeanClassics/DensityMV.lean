/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/DensityMV.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import LeanClassics.ZetaMeanSquare
public import Zeta23.MV.Final



/-!
# Mean value of a Dirichlet polynomial on an interval (Montgomery–Vaughan form)

`integral_norm_sq_sum_le`: for distinct real frequencies `λ_r` with `δ_r ≤ |λ_r − λ_s|` (`s ≠ r`),
`∫_a^b |∑ x_r e^{iλ_r t}|² dt ≤ (b − a) ∑ |x_r|² + 26 ∑ |x_r|²/δ_r`.

`integral_norm_sq_dirichlet_le`: for `σ ≥ 1/2` and `N ≥ 1`,
`∫_a^b |∑_{n<N} (n+1)^{−σ−it}|² dt ≤ (b − a) ∑_{n<N} (n+1)^{−2σ} + 52 N`.

Proof. Expanding `|∑|²` leaves the diagonal `(b − a) ∑ |x_r|²` and the off-diagonal
`∑_{r≠s} x_r x̄_s (e^{ic b} − e^{ic a})/(ic)`, `c = λ_r − λ_s`. With `y_r(u) = x_r e^{iλ_r u}`,
`x_r x̄_s e^{icu} = y_r(u) ȳ_s(u)`, so the off-diagonal is `(B(b) − B(a))/i` with
`B(u) = ∑_{r≠s} y_r(u) ȳ_s(u)/(λ_r − λ_s)`. The Montgomery–Vaughan Hilbert inequality, as proved in
zeta23 (`Zeta23.MV.mvDiag_thirteen`: `|B(u)| ≤ 13 ∑ |y_r(u)|²/δ_r`), bounds each `B`. For the
Dirichlet polynomial, `λ_n = −log(n + 1)` and `δ_n = 1/(n + 2)` (from `log y ≥ 1 − 1/y`), and
`(n + 1)^{−2σ}(n + 2) ≤ 2`.
-/

@[expose] public section

open Complex Real Set Filter

noncomputable section

namespace LeanClassics.Density

open LeanClassics.ZetaMeanSquare

/-- `|∑ x_r e^{iλ_r t}|²` expanded, over any finite index type. -/
lemma sq_norm_sum' {ι : Type} [Fintype ι] (x : ι → ℂ) (lam : ι → ℝ) (t : ℝ) :
    ((‖∑ r, x r * cexp ((lam r : ℂ) * t * I)‖ ^ 2 : ℝ) : ℂ) =
      ∑ m, ∑ n, x m * (starRingEnd ℂ) (x n) * cexp (((lam m - lam n : ℝ) : ℂ) * t * I) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, ← exp_mul_conj]; ring

/-- **Mean value theorem with the Montgomery–Vaughan error** on an interval `[a, b]`. -/
theorem integral_norm_sq_sum_le {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℂ)
    {freq δ : ι → ℝ} (hinj : Function.Injective freq) (hδ : ∀ r, 0 < δ r)
    (hsep : ∀ r s, r ≠ s → δ r ≤ |freq r - freq s|) {a b : ℝ} :
    ∫ t in a..b, ‖∑ r, x r * cexp ((freq r : ℂ) * t * I)‖ ^ 2 ≤
      (b - a) * ∑ r, ‖x r‖ ^ 2 + 26 * ∑ r, ‖x r‖ ^ 2 / δ r := by
  set X := ∫ t in a..b, ‖∑ r, x r * cexp ((freq r : ℂ) * t * I)‖ ^ 2
  have hX : (X : ℂ) = ∑ m, ∑ n, x m * (starRingEnd ℂ) (x n) *
      ∫ t in a..b, cexp (((freq m - freq n : ℝ) : ℂ) * t * I) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [sq_norm_sum']
    rw [intervalIntegral.integral_finsetSum fun m _ => ?_]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_finsetSum fun n _ => ?_]
      · refine Finset.sum_congr rfl fun n _ => ?_
        exact intervalIntegral.integral_const_mul _ _
      · exact (continuous_term _ _).intervalIntegrable _ _
    · exact (continuous_finsetSum _ fun n _ => continuous_term _ _).intervalIntegrable _ _
  set y : ℝ → ι → ℂ := fun u r => x r * cexp ((freq r : ℂ) * u * I) with hy
  set B : ℝ → ℂ := fun u => ∑ r, ∑ s, if r = s then (0 : ℂ) else
    y u r * (starRingEnd ℂ) (y u s) / ((freq r - freq s : ℝ) : ℂ) with hB
  have hyn : ∀ u r, ‖y u r‖ = ‖x r‖ := fun u r => by
    simp only [hy, norm_mul, norm_cexp_mul, mul_one]
  have hBle : ∀ u, ‖B u‖ ≤ 13 * ∑ r, ‖x r‖ ^ 2 / δ r := fun u => by
    have := Zeta23.MV.mvDiag_thirteen ι freq δ (y u) hinj hδ hsep
    simpa [hB, hyn] using this
  have hyy : ∀ u m n, y u m * (starRingEnd ℂ) (y u n) =
      x m * (starRingEnd ℂ) (x n) * cexp (((freq m - freq n : ℝ) : ℂ) * u * I) := by
    intro u m n
    simp only [hy, map_mul]
    rw [← exp_mul_conj]; ring
  have hoff : ∀ m n, m ≠ n → x m * (starRingEnd ℂ) (x n) *
      ∫ t in a..b, cexp (((freq m - freq n : ℝ) : ℂ) * t * I) =
      (y b m * (starRingEnd ℂ) (y b n) / ((freq m - freq n : ℝ) : ℂ) -
        y a m * (starRingEnd ℂ) (y a n) / ((freq m - freq n : ℝ) : ℂ)) * (-I) := by
    intro m n hmn
    have hc : ((freq m - freq n : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr fun e => hmn (hinj e)
    have hcI : ((freq m - freq n : ℝ) : ℂ) * I ≠ 0 := mul_ne_zero hc I_ne_zero
    have e : (fun t : ℝ => cexp (((freq m - freq n : ℝ) : ℂ) * t * I)) =
        fun t : ℝ => cexp (((freq m - freq n : ℝ) : ℂ) * I * t) := by
      funext t; ring_nf
    rw [e, integral_exp_mul_complex hcI, hyy, hyy]
    field_simp
    ring_nf
    rw [I_sq]; ring
  have hdiag : ((b - a) * ∑ r, ‖x r‖ ^ 2 : ℝ) = ∑ m, ∑ n,
      (if m = n then x m * (starRingEnd ℂ) (x n) *
        ∫ t in a..b, cexp (((freq m - freq n : ℝ) : ℂ) * t * I) else 0) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true, sub_self, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, mul_one, Complex.real_smul]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have hsplit : (X : ℂ) - ((b - a) * ∑ r, ‖x r‖ ^ 2 : ℝ) = (B b - B a) * (-I) := by
    rw [hX, hdiag, ← Finset.sum_sub_distrib, hB]
    simp only
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs with h
    · simp
    · rw [sub_zero, hoff m n h]
  have hnorm : ‖(X : ℂ) - ((b - a) * ∑ r, ‖x r‖ ^ 2 : ℝ)‖ ≤ 26 * ∑ r, ‖x r‖ ^ 2 / δ r := by
    rw [hsplit, norm_mul, norm_neg, Complex.norm_I, mul_one]
    calc ‖B b - B a‖ ≤ ‖B b‖ + ‖B a‖ := norm_sub_le _ _
      _ ≤ 13 * ∑ r, ‖x r‖ ^ 2 / δ r + 13 * ∑ r, ‖x r‖ ^ 2 / δ r := add_le_add (hBle b) (hBle a)
      _ = 26 * ∑ r, ‖x r‖ ^ 2 / δ r := by ring
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hnorm
  have := (abs_le.mp hnorm).2
  linarith

lemma log_sep {r s : ℕ} (h : r ≠ s) :
    1 / ((r : ℝ) + 2) ≤ |-Real.log ((r : ℝ) + 1) - -Real.log ((s : ℝ) + 1)| := by
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  rcases Nat.lt_or_gt_of_ne h with hrs | hrs
  · -- s ≥ r + 1
    have hs : (r : ℝ) + 2 ≤ (s : ℝ) + 1 := by
      have : (r : ℝ) + 1 ≤ s := by exact_mod_cast hrs
      linarith
    have h1 : Real.log ((r : ℝ) + 2) ≤ Real.log ((s : ℝ) + 1) := Real.log_le_log (by positivity) hs
    have h2 := Real.one_sub_inv_le_log_of_pos (x := ((r : ℝ) + 2) / ((r : ℝ) + 1)) (by positivity)
    rw [Real.log_div (by positivity) hr1.ne', inv_div] at h2
    have h3 : 1 - ((r : ℝ) + 1) / ((r : ℝ) + 2) = 1 / ((r : ℝ) + 2) := by field_simp; ring
    rw [h3] at h2
    have hp : 0 < 1 / ((r : ℝ) + 2) := by positivity
    rw [abs_of_nonneg (by linarith)]
    linarith
  · -- s + 1 ≤ r
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have hs : (s : ℝ) + 1 ≤ r := by exact_mod_cast hrs
    have h1 : Real.log ((s : ℝ) + 1) ≤ Real.log (r : ℝ) := Real.log_le_log (by positivity) hs
    have h2 := Real.one_sub_inv_le_log_of_pos (x := ((r : ℝ) + 1) / (r : ℝ)) (by positivity)
    rw [Real.log_div hr1.ne' hr0.ne', inv_div] at h2
    have h3 : 1 - (r : ℝ) / ((r : ℝ) + 1) = 1 / ((r : ℝ) + 1) := by field_simp; ring
    rw [h3] at h2
    have h4 : 1 / ((r : ℝ) + 2) ≤ 1 / ((r : ℝ) + 1) :=
      one_div_le_one_div_of_le hr1 (by linarith)
    have hp : 0 < 1 / ((r : ℝ) + 1) := by positivity
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- **Mean square of `∑_{n<N} (n + 1)^{−s}` on `Re s = σ ≥ 1/2`**, on any interval `[a, b]`. -/
theorem integral_norm_sq_dirichlet_le {σ : ℝ} (hσ : 1 / 2 ≤ σ) (N : ℕ) (a b : ℝ) :
    ∫ t in a..b, ‖∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I)‖ ^ 2 ≤
      (b - a) * ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(2 * σ)) + 52 * N := by
  set x : Fin N → ℂ := fun i => (((((i : ℕ) : ℝ) + 1) ^ (-σ) : ℝ) : ℂ)
  set freq : Fin N → ℝ := fun i => -Real.log (((i : ℕ) : ℝ) + 1)
  set δ : Fin N → ℝ := fun i => 1 / (((i : ℕ) : ℝ) + 2)
  have hinj : Function.Injective freq := by
    intro i j hij
    simp only [freq, neg_inj] at hij
    have := Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity : (0:ℝ) < ((i : ℕ) : ℝ) + 1))
      (Set.mem_Ioi.mpr (by positivity : (0:ℝ) < ((j : ℕ) : ℝ) + 1)) hij
    exact Fin.ext (by exact_mod_cast (add_right_cancel this))
  have hδ : ∀ r, 0 < δ r := fun r => by positivity
  have hsep : ∀ r s, r ≠ s → δ r ≤ |freq r - freq s| := fun r s h =>
    log_sep (fun e => h (Fin.ext e))
  have hmv := integral_norm_sq_sum_le x hinj hδ hsep (a := a) (b := b)
  have hfun : ∀ t : ℝ, ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I) =
      ∑ r, x r * cexp ((freq r : ℂ) * t * I) := fun t => by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [term_eq]
  have hxn : ∀ r : Fin N, ‖x r‖ ^ 2 = (((r : ℕ) : ℝ) + 1) ^ (-(2 * σ)) := fun r => by
    simp only [x, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  have hdiag : ∑ r, ‖x r‖ ^ 2 = ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(2 * σ)) := by
    simp_rw [hxn]
    exact Fin.sum_univ_eq_sum_range (fun n => ((n : ℝ) + 1) ^ (-(2 * σ))) N
  have hoff : ∑ r, ‖x r‖ ^ 2 / δ r ≤ 2 * N := by
    calc ∑ r, ‖x r‖ ^ 2 / δ r ≤ ∑ _r : Fin N, (2 : ℝ) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [hxn]
          have hr1 : (1 : ℝ) ≤ ((r : ℕ) : ℝ) + 1 := by
            linarith [(Nat.cast_nonneg (r : ℕ) : (0:ℝ) ≤ _)]
          have hp : (((r : ℕ) : ℝ) + 1) ^ (-(2 * σ)) ≤ (((r : ℕ) : ℝ) + 1) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
          rw [Real.rpow_neg_one] at hp
          simp only [δ, div_div_eq_mul_div, div_one]
          calc (((r : ℕ) : ℝ) + 1) ^ (-(2 * σ)) * (((r : ℕ) : ℝ) + 2)
              ≤ (((r : ℕ) : ℝ) + 1)⁻¹ * (((r : ℕ) : ℝ) + 2) := by gcongr
            _ ≤ 2 := by
              rw [inv_mul_le_iff₀ (by linarith)]; linarith
      _ = 2 * N := by simp [mul_comm]
  calc ∫ t in a..b, ‖∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I)‖ ^ 2
      = ∫ t in a..b, ‖∑ r, x r * cexp ((freq r : ℂ) * t * I)‖ ^ 2 := by
        simp_rw [hfun]
    _ ≤ (b - a) * ∑ r, ‖x r‖ ^ 2 + 26 * ∑ r, ‖x r‖ ^ 2 / δ r := hmv
    _ ≤ (b - a) * ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(2 * σ)) + 52 * N := by
        rw [hdiag]; linarith

end LeanClassics.Density
