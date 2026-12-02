/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/DivisorBound.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import Mathlib



/-!
# The divisor bound `d(n) ≤ C(ε) n^ε`

`sigma_zero_le_rpow`: for every real `ε > 0` there is a constant `C` such that for every natural
`n ≠ 0`, `d(n) ≤ C n^ε`, where `d(n)` is the number of divisors (Mathlib's
`ArithmeticFunction.sigma 0`). The constant is `K^B` with `K = max 1 (1/(ε log 2))` and
`B = ⌈2^{1/ε}⌉` (`divC`, `sigma_zero_le_divC`); nothing sharper is proved here.

Proof. `d(n) = ∏_{p ∣ n} (a_p + 1)` (Mathlib's `Nat.card_divisors`) and
`n^ε = ∏_{p ∣ n} (p^ε)^{a_p}`. For `p ≥ B`, `p^ε ≥ 2` and `a + 1 ≤ 2^a ≤ (p^ε)^a`
(`large_prime_bound`). For every prime, `(p^ε)^a ≥ (1 + ε log 2)^a ≥ 1 + a ε log 2`, so
`a + 1 ≤ K (p^ε)^a` (`prime_pow_bound`). At most `B` primes are below `B`.
-/

@[expose] public section

open Real Finset

noncomputable section

namespace LeanClassics.DivisorBound

/-- For a prime `p` and `ε > 0`, `a + 1 ≤ max 1 (1/(ε log 2)) (p^ε)^a`. -/
lemma prime_pow_bound {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (a + 1 : ℝ) ≤ max 1 (1 / (ε * Real.log 2)) * ((p : ℝ) ^ ε) ^ a := by
  set K := max 1 (1 / (ε * Real.log 2))
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx : 0 < ε * Real.log 2 := mul_pos hε hl
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpe : (2 : ℝ) ^ ε ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) h2 hε.le
  have hexp : 1 + ε * Real.log 2 ≤ (2 : ℝ) ^ ε := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2)]
    linarith [Real.add_one_le_exp (ε * Real.log 2)]
  have hb : 1 + a * (ε * Real.log 2) ≤ ((p : ℝ) ^ ε) ^ a :=
    (one_add_mul_le_pow (by linarith) a).trans
      (pow_le_pow_left₀ (by linarith) (hexp.trans hpe) a)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK2 : 1 ≤ K * (ε * Real.log 2) := (div_le_iff₀ hx).mp (le_max_right _ _)
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  calc (a + 1 : ℝ) ≤ K * (1 + a * (ε * Real.log 2)) := by nlinarith
    _ ≤ K * ((p : ℝ) ^ ε) ^ a := mul_le_mul_of_nonneg_left hb (by linarith)

/-- For a prime `p ≥ ⌈2^{1/ε}⌉`, `a + 1 ≤ (p^ε)^a`. -/
lemma large_prime_bound {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hpB : ⌈(2 : ℝ) ^ (1 / ε)⌉₊ ≤ p) (a : ℕ) :
    (a + 1 : ℝ) ≤ ((p : ℝ) ^ ε) ^ a := by
  have h1 : (2 : ℝ) ^ (1 / ε) ≤ p :=
    (Nat.le_ceil _).trans (by exact_mod_cast hpB)
  have h2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
    calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
      _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) h1 hε.le
  have h3 : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
  calc (a + 1 : ℝ) ≤ (2 : ℝ) ^ a := by exact_mod_cast h3
    _ ≤ ((p : ℝ) ^ ε) ^ a := pow_le_pow_left₀ (by norm_num) h2 a

/-- The explicit divisor-bound constant `K^B`, `K = max 1 (1/(ε log 2))`, `B = ⌈2^{1/ε}⌉`. -/
def divC (ε : ℝ) : ℝ := max 1 (1 / (ε * Real.log 2)) ^ ⌈(2 : ℝ) ^ (1 / ε)⌉₊

lemma one_le_divC (ε : ℝ) : 1 ≤ divC ε := one_le_pow₀ (le_max_left _ _)

/-- `d(n) ≤ divC ε · n^ε` for every `n ≠ 0`. -/
theorem sigma_zero_le_divC {ε : ℝ} (hε : 0 < ε) (n : ℕ) (hn : n ≠ 0) :
    (ArithmeticFunction.sigma 0 n : ℝ) ≤ divC ε * (n : ℝ) ^ ε := by
  unfold divC
  set K := max 1 (1 / (ε * Real.log 2))
  set B := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  have hK1 : 1 ≤ K := le_max_left _ _
  have hd : (ArithmeticFunction.sigma 0 n : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [ArithmeticFunction.sigma_zero_apply, Nat.card_divisors hn]
    push_cast
    rfl
  have hn' : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ n.factorization p := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
    push_cast
    rw [← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine prod_congr rfl fun p _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]
  have hfac : ∀ p ∈ n.primeFactors, (n.factorization p : ℝ) + 1 ≤
      (if p < B then K else 1) * ((p : ℝ) ^ ε) ^ n.factorization p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    split_ifs with h
    · exact prime_pow_bound hε hpp _
    · rw [one_mul]
      exact large_prime_bound hε (not_lt.mp h) _
  have hc : ∏ p ∈ n.primeFactors, (if p < B then K else 1) ≤ K ^ B := by
    rw [prod_ite, prod_const, prod_const_one, mul_one]
    refine pow_le_pow_right₀ hK1 ?_
    calc #{p ∈ n.primeFactors | p < B} ≤ #(range B) :=
          card_le_card fun p hp => mem_range.mpr (mem_filter.mp hp).2
      _ = B := card_range B
  have hq : 0 ≤ ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ n.factorization p :=
    prod_nonneg fun p _ => by positivity
  rw [hd, hn']
  calc ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1)
      ≤ ∏ p ∈ n.primeFactors, ((if p < B then K else 1) * ((p : ℝ) ^ ε) ^ n.factorization p) :=
        prod_le_prod₀ (fun p _ => by positivity) hfac
    _ = (∏ p ∈ n.primeFactors, (if p < B then K else 1)) *
          ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ n.factorization p := prod_mul_distrib
    _ ≤ K ^ B * ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ n.factorization p :=
        mul_le_mul_of_nonneg_right hc hq

/-- `d(n) ≤ C n^ε` for every `n ≠ 0`. -/
theorem sigma_zero_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → (ArithmeticFunction.sigma 0 n : ℝ) ≤ C * (n : ℝ) ^ ε :=
  ⟨divC ε, sigma_zero_le_divC hε⟩

end LeanClassics.DivisorBound
