/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/DensityHypMV.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import LeanClassics.DensityMV
public import LeanClassics.DensityHypRight



/-!
# Mean square of the mollifier on a vertical line

`integral_norm_sq_coeff_le`: for `σ ≥ 1/2`, coefficients `|c_n| ≤ 1`, `N` and `a ≤ b`,
`∫_a^b |∑_{n<N} c_n (n+1)^{−σ−it}|² dt ≤ (b − a) ∑_{n<N} (n+1)^{−2σ} + 52 N`
(`Density.integral_norm_sq_sum_le`, Montgomery–Vaughan, as in `Density.integral_norm_sq_dirichlet_le`).

`integral_norm_sq_moll_le`: for `σ > 1/2` there is `C` with
`∫_a^b |M_N(σ + it)|² dt ≤ C (b − a) + 52 N` for every `N` and `a ≤ b`.
-/

@[expose] public section

open Complex Real Set

noncomputable section

namespace LeanClassics.DensityHyp

open LeanClassics.Density LeanClassics.ZetaMeanSquare
open scoped ArithmeticFunction.Moebius

/-- **Montgomery–Vaughan mean value for coefficients bounded by `1`.** -/
theorem integral_norm_sq_coeff_le {σ : ℝ} (hσ : 1 / 2 ≤ σ) (N : ℕ) (c : ℕ → ℂ)
    (hc : ∀ n, ‖c n‖ ≤ 1) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, ‖∑ n ∈ Finset.range N, c n / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I)‖ ^ 2 ≤
      (b - a) * ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(2 * σ)) + 52 * N := by
  set x : Fin N → ℂ := fun i => c i * (((((i : ℕ) : ℝ) + 1) ^ (-σ) : ℝ) : ℂ)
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
  have hfun : ∀ t : ℝ, ∑ n ∈ Finset.range N, c n / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I) =
      ∑ r, x r * cexp ((freq r : ℂ) * t * I) := fun t => by
    rw [← Fin.sum_univ_eq_sum_range (fun n => c n / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I))]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [div_eq_mul_one_div, term_eq]
    simp only [x, freq]; ring
  have hxn : ∀ r : Fin N, ‖x r‖ ^ 2 ≤ (((r : ℕ) : ℝ) + 1) ^ (-(2 * σ)) := fun r => by
    simp only [x, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
    have hp : (((r : ℕ) : ℝ) + 1) ^ (-(2 * σ)) = ((((r : ℕ) : ℝ) + 1) ^ (-σ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
    rw [hp, mul_pow]
    have h1 : ‖c r‖ ^ 2 ≤ 1 := by
      have := hc r; nlinarith [norm_nonneg (c r)]
    have h2 : 0 ≤ ((((r : ℕ) : ℝ) + 1) ^ (-σ)) ^ 2 := by positivity
    nlinarith
  have hdiag : ∑ r, ‖x r‖ ^ 2 ≤ ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(2 * σ)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun n => ((n : ℝ) + 1) ^ (-(2 * σ))) N]
    exact Finset.sum_le_sum fun r _ => hxn r
  have hoff : ∑ r, ‖x r‖ ^ 2 / δ r ≤ 2 * N := by
    calc ∑ r, ‖x r‖ ^ 2 / δ r ≤ ∑ _r : Fin N, (2 : ℝ) := by
          refine Finset.sum_le_sum fun r _ => ?_
          have hr1 : (1 : ℝ) ≤ ((r : ℕ) : ℝ) + 1 := by
            linarith [(Nat.cast_nonneg (r : ℕ) : (0:ℝ) ≤ _)]
          have hp : (((r : ℕ) : ℝ) + 1) ^ (-(2 * σ)) ≤ (((r : ℕ) : ℝ) + 1) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
          rw [Real.rpow_neg_one] at hp
          simp only [δ, div_div_eq_mul_div, div_one]
          calc ‖x r‖ ^ 2 * (((r : ℕ) : ℝ) + 2)
              ≤ (((r : ℕ) : ℝ) + 1)⁻¹ * (((r : ℕ) : ℝ) + 2) := by
                gcongr; exact (hxn r).trans hp
            _ ≤ 2 := by
              rw [inv_mul_le_iff₀ (by linarith)]; linarith
      _ = 2 * N := by simp [mul_comm]
  have hba : 0 ≤ b - a := by linarith
  calc ∫ t in a..b, ‖∑ n ∈ Finset.range N, c n / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I)‖ ^ 2
      = ∫ t in a..b, ‖∑ r, x r * cexp ((freq r : ℂ) * t * I)‖ ^ 2 := by
        simp_rw [hfun]
    _ ≤ (b - a) * ∑ r, ‖x r‖ ^ 2 + 26 * ∑ r, ‖x r‖ ^ 2 / δ r := hmv
    _ ≤ (b - a) * ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(2 * σ)) + 52 * N := by
        have := mul_le_mul_of_nonneg_left hdiag hba
        linarith

/-- **Mean square of the mollifier on `Re s = σ > 1/2`.** -/
theorem integral_norm_sq_moll_le {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (a b : ℝ), a ≤ b →
      ∫ t in a..b, ‖moll N ((σ : ℂ) + t * I)‖ ^ 2 ≤ C * (b - a) + 52 * N := by
  have hsum : Summable fun n : ℕ => ((n : ℝ) + 1) ^ (-(2 * σ)) := by
    have := (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 2 * σ))
    have h' := (summable_nat_add_iff 1).mpr this
    refine h'.congr fun n => ?_
    push_cast
    rw [Real.rpow_neg (by positivity)]
  set S := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(2 * σ))
  have hS0 : 0 ≤ S := tsum_nonneg fun n => by positivity
  refine ⟨S, hS0, fun N a b hab => ?_⟩
  have h := integral_norm_sq_coeff_le hσ.le N (fun n => (μ (n + 1) : ℂ)) (fun n => by
    rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one) hab
  have hfin : ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(2 * σ)) ≤ S :=
    hsum.sum_le_tsum _ fun n _ => by positivity
  have hba : 0 ≤ b - a := by linarith
  calc ∫ t in a..b, ‖moll N ((σ : ℂ) + t * I)‖ ^ 2
      = ∫ t in a..b, ‖∑ n ∈ Finset.range N,
          (μ (n + 1) : ℂ) / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I)‖ ^ 2 := rfl
    _ ≤ (b - a) * ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(2 * σ)) + 52 * N := h
    _ ≤ S * (b - a) + 52 * N := by nlinarith [mul_le_mul_of_nonneg_left hfin hba]

end LeanClassics.DensityHyp
