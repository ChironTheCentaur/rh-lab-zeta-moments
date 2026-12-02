/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/DivisorSquareLSeries.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import LeanClassics.SquarefreeLSeries



/-!
# `d(n²) = ∑_{d ∣ n} 2^{ω(d)}` and `∑ d(n²)/n^s = ζ(s)³/ζ(2s)` for `Re s > 1`

`sigma_zero_sq_eq`: for every natural `n`, `d(n²) = ∑_{d ∣ n} 2^{ω(d)}`, where `d` is the number
of divisors (Mathlib's `ArithmeticFunction.sigma 0`) and `ω` the number of distinct prime factors
(`ArithmeticFunction.cardDistinctFactors`).

`LSeries_sigma_zero_sq`: for `Re s > 1`, `∑_{n ≥ 1} d(n²) n^{−s} = ζ(s)³/ζ(2s)`, and the series
converges absolutely.

Proof. Both sides of `sigma_zero_sq_eq` are multiplicative and agree on prime powers:
`d(p^{2i}) = 2i + 1 = 1 + 2 + ⋯ + 2` (Mathlib's `IsMultiplicative.eq_iff_eq_on_prime_powers`).
With `2^{ω} = ζ * μ²` (`TwoPowOmega.two_pow_omega_eq`), `d(n²)` is `ζ * ζ * μ²`, and
`SquarefreeLSeries.LSeries_moebius_sq` with Mathlib's `LSeries_mul'` finishes.
-/

@[expose] public section

open Complex ArithmeticFunction LSeries Finset
open scoped LSeries.notation ArithmeticFunction.zeta ArithmeticFunction.Moebius
  ArithmeticFunction.sigma ArithmeticFunction.omega

noncomputable section

namespace LeanClassics.DivisorSquareLSeries

open LeanClassics.SquarefreeLSeries (Msq LSeries_moebius_sq)

/-- `2^{ω(n)}` as an arithmetic function over `ℕ` (`0` at `0`). -/
def W : ArithmeticFunction ℕ := ⟨fun n => if n = 0 then 0 else 2 ^ ω n, by simp⟩

lemma W_apply {n : ℕ} (hn : n ≠ 0) : W n = 2 ^ ω n := if_neg hn

lemma isMultiplicative_W : IsMultiplicative W := by
  refine ⟨by simp [W], fun {m n} h => ?_⟩
  by_cases hm : m = 0
  · subst hm; simp [W]
  by_cases hn : n = 0
  · subst hn; simp [W]
  rw [W_apply (mul_ne_zero hm hn), W_apply hm, W_apply hn, cardDistinctFactors_mul h, pow_add]

/-- `n ↦ d(n²)` as an arithmetic function. -/
def D : ArithmeticFunction ℕ := ⟨fun n => σ 0 (n ^ 2), by simp⟩

lemma isMultiplicative_D : IsMultiplicative D := by
  refine ⟨by simp [D], fun {m n} h => ?_⟩
  change σ 0 ((m * n) ^ 2) = σ 0 (m ^ 2) * σ 0 (n ^ 2)
  rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime (h.pow 2 2)]

lemma sum_W_prime_pow {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ k ∈ range (i + 1), W (p ^ k) = 2 * i + 1 := by
  induction i with
  | zero => simp [W]
  | succ i ih =>
    rw [sum_range_succ, ih, W_apply (pow_ne_zero _ hp.ne_zero),
      cardDistinctFactors_apply_prime_pow hp (Nat.succ_ne_zero i)]
    ring

/-- `d(n²) = ∑_{d ∣ n} 2^{ω(d)}`. -/
theorem sigma_zero_sq_eq (n : ℕ) : σ 0 (n ^ 2) = ∑ d ∈ n.divisors, 2 ^ ω d := by
  have h : D = (ζ : ArithmeticFunction ℕ) * W := by
    rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ isMultiplicative_D _
      (isMultiplicative_zeta.mul isMultiplicative_W)]
    intro p i hp
    change σ 0 ((p ^ i) ^ 2) = _
    rw [← pow_mul, sigma_zero_apply_prime_pow hp, zeta_mul_apply,
      Nat.sum_divisors_prime_pow hp, sum_W_prime_pow hp]
    ring
  have h1 := congrArg (fun f : ArithmeticFunction ℕ => f n) h
  change σ 0 (n ^ 2) = ((ζ : ArithmeticFunction ℕ) * W) n at h1
  rw [h1, zeta_mul_apply]
  exact sum_congr rfl fun d hd => W_apply (Nat.pos_of_mem_divisors hd).ne'

/-- `∑ d(n²) n^{−s} = ζ(s)³/ζ(2s)` for `Re s > 1`, with the series absolutely convergent. -/
theorem LSeries_sigma_zero_sq {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => ((σ 0 (n ^ 2) : ℕ) : ℂ)) s = riemannZeta s ^ 3 / riemannZeta (2 * s) ∧
      LSeriesSummable (fun n => ((σ 0 (n ^ 2) : ℕ) : ℂ)) s := by
  set Z : ArithmeticFunction ℂ := ((ζ : ArithmeticFunction ℤ) : ArithmeticFunction ℂ)
  set M : ArithmeticFunction ℂ := ((Msq : ArithmeticFunction ℤ) : ArithmeticFunction ℂ)
  have hZ : ⇑Z = fun n => ((ζ n : ℕ) : ℂ) := by
    funext n; simp only [Z, intCoe_apply]; rw [natCoe_apply]; push_cast; rfl
  have hM : ⇑M = fun n => ((μ n ^ 2 : ℤ) : ℂ) := by funext n; simp only [M, intCoe_apply]; rfl
  obtain ⟨hLM, hsM'⟩ := LSeries_moebius_sq hs
  have hsZ : LSeriesSummable ⇑Z s := by rw [hZ]; exact LSeriesSummable_zeta_iff.mpr hs
  have hsM : LSeriesSummable ⇑M s := by rw [hM]; exact hsM'
  have hsZM := LSeriesSummable_mul hsZ hsM
  have key : ∀ {n : ℕ}, n ≠ 0 → ((σ 0 (n ^ 2) : ℕ) : ℂ) = (Z * (Z * M)) n := fun {n} hn => by
    have h1 : ((ζ : ArithmeticFunction ℤ) * ((ζ : ArithmeticFunction ℤ) * Msq)) n =
        ((σ 0 (n ^ 2) : ℕ) : ℤ) := by
      rw [coe_zeta_mul_apply, sigma_zero_sq_eq]
      push_cast
      refine sum_congr rfl fun d hd => ?_
      rw [coe_zeta_mul_apply]
      have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
      have h := LeanClassics.TwoPowOmega.two_pow_omega_eq hd0
      show ∑ e ∈ d.divisors, μ e ^ 2 = 2 ^ ω d
      exact_mod_cast h.symm
    rw [show Z * (Z * M) = (((ζ : ArithmeticFunction ℤ) * ((ζ : ArithmeticFunction ℤ) * Msq) :
      ArithmeticFunction ℤ) : ArithmeticFunction ℂ) by rw [intCoe_mul, intCoe_mul],
      intCoe_apply, h1]
    push_cast
    rfl
  refine ⟨?_, ?_⟩
  · rw [LSeries_congr key s, LSeries_mul' hsZ hsZM, LSeries_mul' hsZ hsM, hZ, hM,
      LSeries_zeta_eq_riemannZeta hs, hLM]
    ring
  · rw [LSeriesSummable_congr s key]
    exact LSeriesSummable_mul hsZ hsZM

end LeanClassics.DivisorSquareLSeries
