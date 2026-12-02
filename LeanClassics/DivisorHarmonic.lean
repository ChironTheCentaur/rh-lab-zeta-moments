/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/DivisorHarmonic.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import LeanClassics.SquarefreeHarmonic



/-!
# `∑_{n ≤ N} d(n)/n = (1/2) log² N + O(log N)`

`abs_sum_sigma_zero_div_sub_le`: for `N ≥ 1`, `|∑_{1 ≤ n ≤ N} d(n)/n − (log N)²/2| ≤ 2 log N + 1`,
where `d(n)` is the number of divisors (Mathlib's `ArithmeticFunction.sigma 0`).

Proof. `∑_{n ≤ N} d(n)/n = ∑_{a ≤ N} H(⌊N/a⌋)/a` (`SquarefreeHarmonic.sum_dvd_inv`), and
`log(N/a) ≤ H(⌊N/a⌋) ≤ 1 + log(N/a)` (Mathlib's `log_le_harmonic_floor` and
`harmonic_le_one_add_log`). For `A(N) = ∑_{a ≤ N} log(N/a)/a`,
`A(N + 1) = A(N) + log((N + 1)/N) H(N)` (`logSum_succ`), and induction with
`log(N + 1) ≤ H(N) ≤ 1 + log N` gives `(log N)²/2 ≤ A(N) ≤ (log N)²/2 + log N`
(`logSum_bounds`).
-/

@[expose] public section

open Real Finset

noncomputable section

namespace LeanClassics.DivisorHarmonic

/-- `A(N) = ∑_{a ≤ N} log(N/a)/a`. -/
def logSum (N : ℕ) : ℝ := ∑ a ∈ Ioc 0 N, Real.log ((N : ℝ) / a) / a

lemma harmonic_eq_sum (N : ℕ) : (harmonic N : ℝ) = ∑ a ∈ Ioc 0 N, 1 / (a : ℝ) := by
  rw [harmonic_eq_sum_Icc, show Icc 1 N = Ioc 0 N by ext; simp; omega]
  push_cast
  simp [one_div]

lemma logSum_succ {N : ℕ} (hN : 1 ≤ N) :
    logSum (N + 1) = logSum N + Real.log (((N + 1 : ℕ) : ℝ) / N) * (harmonic N : ℝ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [logSum, logSum, sum_Ioc_succ_top (Nat.zero_le N), div_self (by positivity),
    Real.log_one, zero_div, add_zero, harmonic_eq_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  have har : (0 : ℝ) < a := by exact_mod_cast (mem_Ioc.mp ha).1
  rw [Real.log_div (by positivity) har.ne', Real.log_div hNr.ne' har.ne',
    Real.log_div (by positivity) hNr.ne']
  ring

lemma logSum_bounds {N : ℕ} (hN : 1 ≤ N) :
    Real.log N ^ 2 / 2 ≤ logSum N ∧ logSum N ≤ Real.log N ^ 2 / 2 + Real.log N := by
  induction N, hN using Nat.le_induction with
  | base => simp [logSum]
  | succ N hN ih =>
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hle : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
    set δ := Real.log (((N + 1 : ℕ) : ℝ) / N)
    have hδ : δ = Real.log ((N + 1 : ℕ) : ℝ) - Real.log N := Real.log_div hN1.ne' hNr.ne'
    have hδ0 : 0 ≤ δ := by
      rw [hδ]; linarith [Real.log_le_log hNr hle]
    have hlN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
    have hH1 : Real.log ((N + 1 : ℕ) : ℝ) ≤ (harmonic N : ℝ) := log_add_one_le_harmonic N
    have hH2 : (harmonic N : ℝ) ≤ 1 + Real.log N := harmonic_le_one_add_log N
    rw [logSum_succ hN]
    obtain ⟨ih1, ih2⟩ := ih
    constructor
    · have h1 : δ * Real.log ((N + 1 : ℕ) : ℝ) ≤ δ * (harmonic N : ℝ) :=
        mul_le_mul_of_nonneg_left hH1 hδ0
      nlinarith
    · have h1 : δ * (harmonic N : ℝ) ≤ δ * (1 + Real.log N) :=
        mul_le_mul_of_nonneg_left hH2 hδ0
      nlinarith

/-- `∑_{n ≤ N} d(n)/n = ∑_{a ≤ N} H(⌊N/a⌋)/a`. -/
lemma sum_sigma_zero_div_eq (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (ArithmeticFunction.sigma 0 n : ℝ) / n =
      ∑ a ∈ Ioc 0 N, 1 / (a : ℝ) * (harmonic (N / a) : ℝ) := by
  have h1 : ∀ n ∈ Ioc 0 N, (ArithmeticFunction.sigma 0 n : ℝ) / n =
      ∑ a ∈ Ioc 0 N, if a ∣ n then 1 / (n : ℝ) else 0 := fun n hn => by
    obtain ⟨hn0, hnN⟩ := mem_Ioc.mp hn
    rw [← sum_filter, sum_const, nsmul_eq_mul, ArithmeticFunction.sigma_zero_apply]
    have hf : {a ∈ Ioc 0 N | a ∣ n} = n.divisors := by
      ext a
      simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
      constructor
      · rintro ⟨-, h⟩
        exact ⟨h, hn0.ne'⟩
      · rintro ⟨h, -⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h hn0, (Nat.le_of_dvd hn0 h).trans hnN⟩, h⟩
    rw [hf]
    ring
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [← sum_filter]
  exact LeanClassics.SquarefreeHarmonic.sum_dvd_inv (mem_Ioc.mp ha).1 N

theorem abs_sum_sigma_zero_div_sub_le {N : ℕ} (hN : 1 ≤ N) :
    |∑ n ∈ Ioc 0 N, (ArithmeticFunction.sigma 0 n : ℝ) / n - Real.log N ^ 2 / 2| ≤
      2 * Real.log N + 1 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨hA1, hA2⟩ := logSum_bounds hN
  have hlN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  rw [sum_sigma_zero_div_eq]
  have hlo : logSum N ≤ ∑ a ∈ Ioc 0 N, 1 / (a : ℝ) * (harmonic (N / a) : ℝ) := by
    refine sum_le_sum fun a ha => ?_
    have har : (0 : ℝ) < a := by exact_mod_cast (mem_Ioc.mp ha).1
    have h := log_le_harmonic_floor ((N : ℝ) / a) (by positivity)
    rw [Nat.floor_div_eq_div] at h
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hhi : ∑ a ∈ Ioc 0 N, 1 / (a : ℝ) * (harmonic (N / a) : ℝ) ≤
      logSum N + (1 + Real.log N) := by
    have hH : ∑ a ∈ Ioc 0 N, 1 / (a : ℝ) ≤ 1 + Real.log N := by
      rw [← harmonic_eq_sum]; exact harmonic_le_one_add_log N
    have h : ∑ a ∈ Ioc 0 N, 1 / (a : ℝ) * (harmonic (N / a) : ℝ) ≤
        ∑ a ∈ Ioc 0 N, (Real.log ((N : ℝ) / a) / a + 1 / (a : ℝ)) := by
      refine sum_le_sum fun a ha => ?_
      obtain ⟨ha0, haN⟩ := mem_Ioc.mp ha
      have har : (0 : ℝ) < a := by exact_mod_cast ha0
      have hK : 1 ≤ N / a := (Nat.one_le_div_iff ha0).mpr haN
      have hKr : (0 : ℝ) < ((N / a : ℕ) : ℝ) := by exact_mod_cast hK
      have h2 := harmonic_le_one_add_log (N / a)
      have h3 : Real.log ((N / a : ℕ) : ℝ) ≤ Real.log ((N : ℝ) / a) :=
        Real.log_le_log hKr Nat.cast_div_le
      calc 1 / (a : ℝ) * (harmonic (N / a) : ℝ) ≤ 1 / (a : ℝ) * (1 + Real.log ((N : ℝ) / a)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = Real.log ((N : ℝ) / a) / a + 1 / (a : ℝ) := by ring
    rw [sum_add_distrib] at h
    rw [logSum]
    linarith
  rw [abs_le]
  constructor <;> linarith

end LeanClassics.DivisorHarmonic
