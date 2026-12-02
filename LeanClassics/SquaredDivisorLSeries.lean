/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/SquaredDivisorLSeries.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import LeanClassics.DivisorSquareLSeries



/-!
# `d(n)² = ∑_{m ∣ n} d(m²)` and `∑ d(n)²/n^s = ζ(s)⁴/ζ(2s)` for `Re s > 1`

`sq_sigma_zero_eq`: for every natural `n`, `d(n)² = ∑_{m ∣ n} d(m²)`, where `d` is the number of
divisors (Mathlib's `ArithmeticFunction.sigma 0`).

`LSeries_sq_sigma_zero`: for `Re s > 1`, `∑_{n ≥ 1} d(n)² n^{−s} = ζ(s)⁴/ζ(2s)`, and the series
converges absolutely.

Proof. Both sides of `sq_sigma_zero_eq` are multiplicative and agree on prime powers:
`(i + 1)² = 1 + 3 + ⋯ + (2i + 1)` (Mathlib's `IsMultiplicative.eq_iff_eq_on_prime_powers`).
Then `DivisorSquareLSeries.LSeries_sigma_zero_sq` and Mathlib's `LSeries_mul'`.
-/

@[expose] public section

open Complex ArithmeticFunction LSeries Finset
open scoped LSeries.notation ArithmeticFunction.zeta ArithmeticFunction.sigma

noncomputable section

namespace LeanClassics.SquaredDivisorLSeries

open LeanClassics.DivisorSquareLSeries (D isMultiplicative_D LSeries_sigma_zero_sq)

/-- `n ↦ d(n)²` as an arithmetic function. -/
def E : ArithmeticFunction ℕ := ⟨fun n => σ 0 n ^ 2, by simp⟩

lemma isMultiplicative_E : IsMultiplicative E := by
  refine ⟨by simp [E], fun {m n} h => ?_⟩
  change σ 0 (m * n) ^ 2 = σ 0 m ^ 2 * σ 0 n ^ 2
  rw [isMultiplicative_sigma.map_mul_of_coprime h, mul_pow]

lemma sum_D_prime_pow {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ k ∈ range (i + 1), D (p ^ k) = (i + 1) ^ 2 := by
  induction i with
  | zero => simp [D]
  | succ i ih =>
    rw [sum_range_succ, ih]
    change _ + σ 0 ((p ^ (i + 1)) ^ 2) = _
    rw [← pow_mul, sigma_zero_apply_prime_pow hp]
    ring

lemma E_eq : E = (ζ : ArithmeticFunction ℕ) * D := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ isMultiplicative_E _
    (isMultiplicative_zeta.mul isMultiplicative_D)]
  intro p i hp
  change σ 0 (p ^ i) ^ 2 = _
  rw [sigma_zero_apply_prime_pow hp, zeta_mul_apply, Nat.sum_divisors_prime_pow hp,
    sum_D_prime_pow hp]

/-- `d(n)² = ∑_{m ∣ n} d(m²)`. -/
theorem sq_sigma_zero_eq (n : ℕ) : σ 0 n ^ 2 = ∑ m ∈ n.divisors, σ 0 (m ^ 2) := by
  have h1 := congrArg (fun f : ArithmeticFunction ℕ => f n) E_eq
  change σ 0 n ^ 2 = ((ζ : ArithmeticFunction ℕ) * D) n at h1
  rw [h1, zeta_mul_apply]
  rfl

/-- `∑ d(n)² n^{−s} = ζ(s)⁴/ζ(2s)` for `Re s > 1`, with the series absolutely convergent. -/
theorem LSeries_sq_sigma_zero {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => ((σ 0 n ^ 2 : ℕ) : ℂ)) s = riemannZeta s ^ 4 / riemannZeta (2 * s) ∧
      LSeriesSummable (fun n => ((σ 0 n ^ 2 : ℕ) : ℂ)) s := by
  set Z : ArithmeticFunction ℂ := ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)
  set F : ArithmeticFunction ℂ := ((D : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)
  have hZ : ⇑Z = fun n => ((ζ n : ℕ) : ℂ) := by funext n; simp [Z]
  have hF : ⇑F = fun n => ((σ 0 (n ^ 2) : ℕ) : ℂ) := by
    funext n; simp only [F, natCoe_apply]; rfl
  obtain ⟨hLD, hsD'⟩ := LSeries_sigma_zero_sq hs
  have hsZ : LSeriesSummable ⇑Z s := by rw [hZ]; exact LSeriesSummable_zeta_iff.mpr hs
  have hsF : LSeriesSummable ⇑F s := by rw [hF]; exact hsD'
  have h1 : (fun n => ((σ 0 n ^ 2 : ℕ) : ℂ)) = ⇑(Z * F) := by
    funext n
    simp only [Z, F, ← natCoe_mul, natCoe_apply, ← E_eq]
    rfl
  refine ⟨?_, ?_⟩
  · rw [h1, LSeries_mul' hsZ hsF, hZ, hF, LSeries_zeta_eq_riemannZeta hs, hLD]
    ring
  · rw [h1]; exact LSeriesSummable_mul hsZ hsF

end LeanClassics.SquaredDivisorLSeries
