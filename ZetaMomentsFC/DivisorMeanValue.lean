/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/zeta_moments_fc/ZetaMomentsFC/DivisorMeanValue.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import ZetaMomentsFC.InghamReduction
public import LeanClassics.SquaredDivisorLSeries
public import LeanClassics.ZetaSecondMoment



/-!
# Rung 3a: Divisor-sum bound and Montgomery–Vaughan mean value for `divPoly`

Proves:
* `sum_sigma_zero_sq_le`: `∑_{1 ≤ n ≤ N} d(n)² ≤ N (1 + log N)³` for `N ≥ 1`.
* `divisorDirichletMeanValue`: `InghamR1.DivisorDirichletMeanValue` with `C = 52`.
-/

@[expose] public section

open Complex Real Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.sigma ArithmeticFunction.omega

noncomputable section

namespace InghamR3a

/-- For `d ≠ 0`, `2^{ω(d)} ≤ (ζ * ζ)(d)`. -/
private lemma two_pow_omega_le_zeta_mul_zeta {d : ℕ} (hd : d ≠ 0) :
    2 ^ ω d ≤ ((ζ : ArithmeticFunction ℕ) * ζ) d := by
  have h1 := LeanClassics.TwoPowOmega.two_pow_omega_eq hd
  have h2 : ∑ e ∈ d.divisors, (ArithmeticFunction.moebius e : ℝ) ^ 2 ≤
      ∑ e ∈ d.divisors, (((ζ : ArithmeticFunction ℕ) e : ℕ) : ℝ) := by
    refine sum_le_sum fun e he => ?_
    have he0 : e ≠ 0 := (Nat.pos_of_mem_divisors he).ne'
    rw [zeta_apply_ne he0, Nat.cast_one]
    have habs : |(ArithmeticFunction.moebius e : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) habs
  rw [zeta_mul_apply]
  have hcast : ((2 ^ ω d : ℕ) : ℝ) ≤ ((∑ e ∈ d.divisors, (ζ : ArithmeticFunction ℕ) e : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum]
    exact h1.le.trans h2
  exact_mod_cast hcast

/-- Pointwise bound `d(n)² ≤ (ζ * (ζ * (ζ * ζ)))(n)` for every `n : ℕ`. -/
private lemma sigma_zero_sq_le_zeta4 (n : ℕ) :
    σ 0 n ^ 2 ≤ ((ζ : ArithmeticFunction ℕ) * (ζ * (ζ * ζ))) n := by
  rw [LeanClassics.SquaredDivisorLSeries.sq_sigma_zero_eq, zeta_mul_apply]
  refine sum_le_sum fun m _ => ?_
  rw [LeanClassics.DivisorSquareLSeries.sigma_zero_sq_eq, zeta_mul_apply]
  refine sum_le_sum fun d hd => ?_
  exact two_pow_omega_le_zeta_mul_zeta (Nat.pos_of_mem_divisors hd).ne'

/-- One-step divisor convolution upper bound on `Finset.Icc 1 N`. -/
private lemma sum_zeta_mul_le {f : ArithmeticFunction ℕ} {B : ℕ → ℝ}
    (hB_nn : ∀ M, 1 ≤ M → 0 ≤ B M)
    (hB_mono : ∀ M₁ M₂, 1 ≤ M₁ → M₁ ≤ M₂ → B M₁ ≤ B M₂)
    (hf : ∀ M, 1 ≤ M → ∑ m ∈ Icc 1 M, ((f m : ℕ) : ℝ) ≤ (M : ℝ) * B M)
    {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Icc 1 N, ((((ζ : ArithmeticFunction ℕ) * f) n : ℕ) : ℝ) ≤
      (N : ℝ) * ((1 + Real.log N) * B N) := by
  have hIcc : ∀ M : ℕ, Icc 1 M = Ioc 0 M := fun M => by ext; simp; omega
  have hconv : ∑ n ∈ Icc 1 N, ((ζ : ArithmeticFunction ℕ) * f) n =
      ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N / a), f b := by
    simp only [hIcc]
    rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [zeta_apply_ne (mem_Ioc.mp ha).1.ne', one_mul]
  have hconv_r : ∑ n ∈ Icc 1 N, ((((ζ : ArithmeticFunction ℕ) * f) n : ℕ) : ℝ) =
      ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N / a), ((f b : ℕ) : ℝ) := by
    exact_mod_cast hconv
  rw [hconv_r]
  have hBN_nn : 0 ≤ B N := hB_nn N hN
  have hstep : ∀ a ∈ Icc 1 N,
      ∑ b ∈ Icc 1 (N / a), ((f b : ℕ) : ℝ) ≤ (N : ℝ) * B N * (1 / (a : ℝ)) := by
    intro a ha
    obtain ⟨ha1, haN⟩ := mem_Icc.mp ha
    have hdiv1 : 1 ≤ N / a := Nat.div_pos haN ha1
    have hdivN : N / a ≤ N := Nat.div_le_self N a
    calc ∑ b ∈ Icc 1 (N / a), ((f b : ℕ) : ℝ)
        ≤ ((N / a : ℕ) : ℝ) * B (N / a) := hf (N / a) hdiv1
      _ ≤ ((N : ℝ) / (a : ℝ)) * B N :=
          mul_le_mul Nat.cast_div_le (hB_mono (N / a) N hdiv1 hdivN)
            (hB_nn (N / a) hdiv1) (by positivity)
      _ = (N : ℝ) * B N * (1 / (a : ℝ)) := by ring
  have hH : ∑ a ∈ Icc 1 N, (1 / (a : ℝ)) = (harmonic N : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    simp [one_div]
  calc ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N / a), ((f b : ℕ) : ℝ)
      ≤ ∑ a ∈ Icc 1 N, (N : ℝ) * B N * (1 / (a : ℝ)) := sum_le_sum hstep
    _ = (N : ℝ) * B N * ∑ a ∈ Icc 1 N, (1 / (a : ℝ)) := by rw [← mul_sum]
    _ = (N : ℝ) * B N * (harmonic N : ℝ) := by rw [hH]
    _ ≤ (N : ℝ) * B N * (1 + Real.log N) :=
        mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (by positivity)
    _ = (N : ℝ) * ((1 + Real.log N) * B N) := by ring

/-- `∑_{1 ≤ n ≤ N} d(n)² ≤ N (1 + log N)³` for every `N ≥ 1`. -/
theorem sum_sigma_zero_sq_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 ≤
      N * (1 + Real.log N) ^ 3 := by
  have h1log_nn : ∀ M : ℕ, 1 ≤ M → 0 ≤ 1 + Real.log (M : ℝ) := fun M hM => by
    have := Real.log_nonneg (by exact_mod_cast hM : (1 : ℝ) ≤ M)
    linarith only [this]
  have h1log_mono : ∀ M₁ M₂ : ℕ, 1 ≤ M₁ → M₁ ≤ M₂ →
      1 + Real.log (M₁ : ℝ) ≤ 1 + Real.log (M₂ : ℝ) := fun M₁ M₂ hM₁ hle => by
    have hpos : (0 : ℝ) < M₁ := by exact_mod_cast hM₁
    have := Real.log_le_log hpos (Nat.cast_le.mpr hle)
    linarith only [this]
  have hf0 : ∀ M : ℕ, 1 ≤ M → ∑ m ∈ Icc 1 M, (((ζ : ArithmeticFunction ℕ) m : ℕ) : ℝ) ≤
      (M : ℝ) * 1 := fun M _ => by
    have heq : ∑ m ∈ Icc 1 M, (((ζ : ArithmeticFunction ℕ) m : ℕ) : ℝ) =
        ∑ _m ∈ Icc 1 M, (1 : ℝ) :=
      sum_congr rfl fun m hm => by
        have hm0 : m ≠ 0 := by have := (mem_Icc.mp hm).1; omega
        rw [zeta_apply_ne hm0, Nat.cast_one]
    rw [heq, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  have hf1 : ∀ M : ℕ, 1 ≤ M →
      ∑ m ∈ Icc 1 M, ((((ζ : ArithmeticFunction ℕ) * ζ) m : ℕ) : ℝ) ≤
        (M : ℝ) * (1 + Real.log M) := fun M hM => by
    have h := sum_zeta_mul_le (fun _ _ => zero_le_one) (fun _ _ _ _ => le_rfl) hf0 hM
    simpa only [mul_one] using h
  have hf2 : ∀ M : ℕ, 1 ≤ M →
      ∑ m ∈ Icc 1 M, ((((ζ : ArithmeticFunction ℕ) * (ζ * ζ)) m : ℕ) : ℝ) ≤
        (M : ℝ) * (1 + Real.log M) ^ 2 := fun M hM => by
    have h := sum_zeta_mul_le h1log_nn h1log_mono hf1 hM
    simpa only [sq] using h
  have hf3 : ∑ n ∈ Icc 1 N, ((((ζ : ArithmeticFunction ℕ) * (ζ * (ζ * ζ))) n : ℕ) : ℝ) ≤
      (N : ℝ) * (1 + Real.log N) ^ 3 := by
    have h := sum_zeta_mul_le
      (fun M hM => pow_nonneg (h1log_nn M hM) 2)
      (fun M₁ M₂ hM₁ hle => pow_le_pow_left₀ (h1log_nn M₁ hM₁) (h1log_mono M₁ M₂ hM₁ hle) 2)
      hf2 hN
    simpa only [pow_succ'] using h
  refine (sum_le_sum fun n _ => ?_).trans hf3
  rw [← Nat.cast_pow]
  exact_mod_cast sigma_zero_sq_le_zeta4 n

/-- Helper reindexing `Finset.Icc 1 N` to `Fin N`. -/
private lemma sum_Icc_one_eq_sum_fin {α : Type*} [AddCommMonoid α] (g : ℕ → α) (N : ℕ) :
    ∑ n ∈ Icc 1 N, g n = ∑ i : Fin N, g ((i : ℕ) + 1) := by
  have hI : Icc 1 N = Ico 1 (N + 1) := by ext; simp
  rw [hI, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => congrArg g (add_comm 1 (i : ℕ))

/-- Montgomery–Vaughan mean value theorem for `InghamR1.divPoly N` on `[a, b]`. -/
theorem divisorDirichletMeanValue : InghamR1.DivisorDirichletMeanValue := by
  refine ⟨52, by norm_num, fun N a b hN _hab => ?_⟩
  set x : Fin N → ℂ := fun i =>
    ((((ArithmeticFunction.sigma 0 ((i : ℕ) + 1) : ℕ) : ℝ) *
      (((i : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  set freq : Fin N → ℝ := fun i => -Real.log (((i : ℕ) : ℝ) + 1)
  set δ : Fin N → ℝ := fun i => 1 / (((i : ℕ) : ℝ) + 2)
  have hinj : Function.Injective freq := by
    intro i j hij
    simp only [freq, neg_inj] at hij
    have := Real.log_injOn_pos
      (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < ((i : ℕ) : ℝ) + 1))
      (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < ((j : ℕ) : ℝ) + 1)) hij
    exact Fin.ext (by exact_mod_cast (add_right_cancel this))
  have hδ : ∀ r, 0 < δ r := fun _ => by positivity
  have hsep : ∀ r s, r ≠ s → δ r ≤ |freq r - freq s| := fun r s h =>
    LeanClassics.Density.log_sep (fun e => h (Fin.ext e))
  have hmv := LeanClassics.ZetaSecondMoment.abs_integral_norm_sq_sum_sub_le
    x hinj hδ hsep (a := a) (b := b)
  have hfun : ∀ t : ℝ, InghamR1.divPoly N t =
      ∑ r : Fin N, x r * cexp ((freq r : ℂ) * t * I) := fun t => by
    unfold InghamR1.divPoly
    rw [sum_Icc_one_eq_sum_fin]
    refine sum_congr rfl fun r _ => ?_
    have hexp : ((1 / 2 : ℂ) + I * t) = (((1 / 2 : ℝ) : ℂ) + t * I) := by push_cast; ring
    have hbase : ((((r : ℕ) + 1 : ℕ) : ℂ)) = ((r : ℕ) : ℂ) + 1 := by push_cast; rfl
    rw [hbase, hexp, div_eq_mul_one_div, LeanClassics.ZetaMeanSquare.term_eq (r : ℕ) (1 / 2) t]
    simp only [x, freq]
    push_cast
    ring
  have hxn : ∀ r : Fin N, ‖x r‖ ^ 2 =
      ((ArithmeticFunction.sigma 0 ((r : ℕ) + 1) : ℕ) : ℝ) ^ 2 / (((r : ℕ) + 1 : ℕ) : ℝ) := by
    intro r
    have hpos : (0 : ℝ) < ((r : ℕ) : ℝ) + 1 := by positivity
    simp only [x, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity), mul_pow, ← Real.rpow_natCast ((((r : ℕ) : ℝ) + 1) ^ _),
      ← Real.rpow_mul hpos.le,
      show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by push_cast; ring,
      Real.rpow_neg_one, ← div_eq_mul_inv]
    push_cast
    rfl
  have hdiag : ∑ r : Fin N, ‖x r‖ ^ 2 =
      ∑ n ∈ Icc 1 N, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 / (n : ℝ) := by
    rw [sum_Icc_one_eq_sum_fin]
    exact sum_congr rfl fun r _ => hxn r
  have hoff : ∑ r : Fin N, ‖x r‖ ^ 2 / δ r ≤
      2 * ∑ n ∈ Icc 1 N, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 := by
    rw [sum_Icc_one_eq_sum_fin, mul_sum]
    refine sum_le_sum fun r _ => ?_
    rw [hxn r]
    simp only [δ]
    have hr1 : (0 : ℝ) < ((r : ℕ) : ℝ) + 1 := by positivity
    have hrat : (((r : ℕ) : ℝ) + 2) / (((r : ℕ) : ℝ) + 1) ≤ 2 := by
      rw [div_le_iff₀ hr1]
      linarith [(Nat.cast_nonneg (r : ℕ) : (0 : ℝ) ≤ (r : ℕ))]
    have heq : ((ArithmeticFunction.sigma 0 ((r : ℕ) + 1) : ℕ) : ℝ) ^ 2 /
        (((r : ℕ) + 1 : ℕ) : ℝ) / (1 / (((r : ℕ) : ℝ) + 2)) =
        ((ArithmeticFunction.sigma 0 ((r : ℕ) + 1) : ℕ) : ℝ) ^ 2 *
          ((((r : ℕ) : ℝ) + 2) / (((r : ℕ) : ℝ) + 1)) := by
      push_cast
      field_simp
    rw [heq]
    calc ((ArithmeticFunction.sigma 0 ((r : ℕ) + 1) : ℕ) : ℝ) ^ 2 *
          ((((r : ℕ) : ℝ) + 2) / (((r : ℕ) : ℝ) + 1))
        ≤ ((ArithmeticFunction.sigma 0 ((r : ℕ) + 1) : ℕ) : ℝ) ^ 2 * 2 :=
          mul_le_mul_of_nonneg_left hrat (sq_nonneg _)
      _ = 2 * ((ArithmeticFunction.sigma 0 ((r : ℕ) + 1) : ℕ) : ℝ) ^ 2 := mul_comm _ _
  have hint : (∫ t in a..b, ‖InghamR1.divPoly N t‖ ^ 2) =
      ∫ t in a..b, ‖∑ r : Fin N, x r * cexp ((freq r : ℂ) * t * I)‖ ^ 2 := by
    simp_rw [hfun]
  have hsq := sum_sigma_zero_sq_le hN
  rw [hint, ← hdiag]
  calc |(∫ t in a..b, ‖∑ r : Fin N, x r * cexp ((freq r : ℂ) * t * I)‖ ^ 2) -
        (b - a) * ∑ r : Fin N, ‖x r‖ ^ 2|
      ≤ 26 * ∑ r : Fin N, ‖x r‖ ^ 2 / δ r := hmv
    _ ≤ 26 * (2 * ∑ n ∈ Icc 1 N, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hoff (by norm_num)
    _ ≤ 26 * (2 * ((N : ℝ) * (1 + Real.log N) ^ 3)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by norm_num)) (by norm_num)
    _ = 52 * (N : ℝ) * (1 + Real.log N) ^ 3 := by ring

end InghamR3a
