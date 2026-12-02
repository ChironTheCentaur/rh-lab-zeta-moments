/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/zeta_moments_fc/ZetaMomentsFC/DivisorFourth.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import ZetaMomentsFC.InghamReduction
public import LeanClassics.SquaredDivisorLSeries
public import LeanClassics.DivisorHarmonic



/-!
# Rung 2: Fourth-moment divisor harmonic sum `∑_{n ≤ N} d(n)² / n`

Proves `InghamR2.divisorSqHarmonicAsymp : InghamR1.DivisorSqHarmonicAsymp`:
`∑_{1 ≤ n ≤ N} d(n)² / n = (1 / (4 π²)) (log N)⁴ + O((log N)³)` for `N ≥ 2`.

## Proof outline
1. Pointwise division by `n` (`divId`) is multiplicative under Dirichlet convolution, so
   `H (f * g) N = ∑_{1 ≤ a ≤ N} (f(a)/a) H g ⌊N/a⌋` for `H f M = ∑_{1 ≤ m ≤ M} f(m)/m`.
2. Applying `AntitoneOn.integral_le_sum_Ico` and `AntitoneOn.sum_le_integral_Ico` to
   `x ↦ (log N - log x)^k / x` on `[1, N]` yields tight bounds for `∑_{a ≤ N} log(N/a)^k / a`.
3. Iterating convolution with `ζ` three times from `H ζ` gives
   `H d₄ M = (1/24) (log M)⁴ + O((log M + 1)³)` for `d₄ = ζ^4`.
4. Combining `SquaredDivisorLSeries.E_eq`, `DivisorSquareLSeries.sigma_zero_sq_eq`,
   `TwoPowOmega.two_pow_omega_eq`, and `SquarefreeLSeries.zeta_mul_Q` yields `E = Q * d₄`, so
   `∑_{n ≤ N} d(n)²/n = ∑_{k ≤ N} (μ(k)/k²) H d₄ ⌊N/k²⌋`.
5. Substituting the `H d₄` asymptotic, `SquarefreeCount.tail_le` (`∑ μ(k)/k² = 6/π² + O(1/N)`),
   and convergence of `∑ (log k)^m / k²` gives `(1/24)(6/π²)(log N)⁴ + O((log N)³)`.
-/

@[expose] public section

open Real Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius ArithmeticFunction.sigma

noncomputable section

namespace InghamR2

/-! ### Harmonic partial sums and Dirichlet convolution -/

/-- Harmonic partial sum `H f M = ∑_{1 ≤ m ≤ M} f(m) / m`. -/
def H (f : ℕ → ℝ) (M : ℕ) : ℝ :=
  ∑ m ∈ Ioc 0 M, f m / (m : ℝ)

@[simp]
lemma H_zero (f : ℕ → ℝ) : H f 0 = 0 := by
  simp [H]

/-- Pointwise division by `n` on `ArithmeticFunction ℝ`. -/
def divId (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => f n / (n : ℝ), by simp⟩

@[simp]
lemma divId_apply (f : ArithmeticFunction ℝ) (n : ℕ) : divId f n = f n / (n : ℝ) := rfl

lemma divId_mul (f g : ArithmeticFunction ℝ) : divId (f * g) = divId f * divId g := by
  ext n
  simp only [divId_apply, ArithmeticFunction.mul_apply, sum_div]
  refine sum_congr rfl fun x hx => ?_
  have hmul : (x.1 : ℝ) * (x.2 : ℝ) = (n : ℝ) := by
    exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hx).1
  rw [div_mul_div_comm, hmul]

lemma H_mul (f g : ArithmeticFunction ℝ) (N : ℕ) :
    H (f * g : ArithmeticFunction ℝ) N = ∑ a ∈ Ioc 0 N, (f a / (a : ℝ)) * H g (N / a) := by
  unfold H
  have h1 : ∑ m ∈ Ioc 0 N, (f * g : ArithmeticFunction ℝ) m / (m : ℝ) =
      ∑ m ∈ Ioc 0 N, (divId f * divId g) m := by
    refine sum_congr rfl fun m _ => ?_
    rw [← divId_mul, divId_apply]
  rw [h1, ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  rfl

/-! ### Sum-integral bounds for `∑_{1 ≤ a ≤ N} log(N/a)^k / a` -/

private lemma sum_Icc_one_eq_add_sum_Ico {N : ℕ} (hN : 1 ≤ N) (g : ℕ → ℝ) :
    ∑ a ∈ Icc 1 N, g a = g 1 + ∑ i ∈ Ico 1 N, g (i + 1) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    have h1 : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have h2 : Ico 1 (m + 1) = insert m (Ico 1 m) := by
      ext x; simp only [mem_Ico, mem_insert]; omega
    have hm1 : m + 1 ∉ Icc 1 m := by simp only [mem_Icc]; omega
    have hm2 : m ∉ Ico 1 m := by simp only [mem_Ico]; omega
    rw [h1, h2, sum_insert hm1, sum_insert hm2, ih]
    ring

/-- Tight bounds on `∑_{1 ≤ a ≤ N} log(N/a)^k / a` for every `k : ℕ` and `N ≥ 1`. -/
lemma logPowSum_bounds (k : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    Real.log N ^ (k + 1) / ((k : ℝ) + 1) ≤
      ∑ a ∈ Ioc 0 N, Real.log ((N : ℝ) / a) ^ k / (a : ℝ) ∧
    ∑ a ∈ Ioc 0 N, Real.log ((N : ℝ) / a) ^ k / (a : ℝ) ≤
      Real.log N ^ (k + 1) / ((k : ℝ) + 1) + Real.log N ^ k := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set f : ℝ → ℝ := fun x => (Real.log N - Real.log x) ^ k / x
  set F : ℝ → ℝ := fun x => (-1 / ((k : ℝ) + 1)) * (Real.log N - Real.log x) ^ (k + 1)
  have hsum_eq : ∑ a ∈ Ioc 0 N, Real.log ((N : ℝ) / a) ^ k / (a : ℝ) =
      ∑ a ∈ Icc 1 N, f a := by
    have hI : Ioc 0 N = Icc 1 N := by ext a; simp only [mem_Ioc, mem_Icc]; omega
    rw [hI]
    refine sum_congr rfl fun a ha => ?_
    have har : (0 : ℝ) < a := by exact_mod_cast (mem_Icc.mp ha).1
    simp only [f]
    rw [Real.log_div hNr.ne' har.ne']
  have hf : AntitoneOn f (Set.Icc ((1 : ℕ) : ℝ) (N : ℝ)) := by
    intro x hx y hy hxy
    have hx1 : (1 : ℝ) ≤ x := by simpa using hx.1
    have hyN : y ≤ (N : ℝ) := hy.2
    have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
    have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
    have hlxy : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
    have hlyN : Real.log y ≤ Real.log N := Real.log_le_log hy0 hyN
    have hpow : (Real.log N - Real.log y) ^ k ≤ (Real.log N - Real.log x) ^ k :=
      pow_le_pow_left₀ (by linarith only [hlyN]) (by linarith only [hlxy]) k
    simp only [f]
    exact (div_le_div_of_nonneg_right hpow hy0.le).trans
      (div_le_div_of_nonneg_left (pow_nonneg (by linarith only [hlxy, hlyN]) k) hx0 hxy)
  have hab : ((1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hcont : ContinuousOn f (Set.uIcc ((1 : ℕ) : ℝ) (N : ℝ)) := by
    rw [Set.uIcc_of_le hab]
    have hne : ∀ x ∈ Set.Icc ((1 : ℕ) : ℝ) (N : ℝ), x ≠ 0 := fun x hx => by
      have hx1 : (1 : ℝ) ≤ x := by simpa using hx.1
      linarith only [hx1]
    exact ((continuousOn_const.sub (Real.continuousOn_log.mono hne)).pow k).div₀
      continuousOn_id hne
  have hderiv : ∀ x ∈ Set.uIcc ((1 : ℕ) : ℝ) (N : ℝ), HasDerivAt F (f x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx1 : (1 : ℝ) ≤ x := by simpa using hx.1
    have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
    have hd1 : HasDerivAt (fun y : ℝ => Real.log N - Real.log y) (0 - x⁻¹) x :=
      (hasDerivAt_const x (Real.log N)).sub (Real.hasDerivAt_log hx0.ne')
    have hd2 := (hd1.pow (k + 1)).const_mul (-1 / ((k : ℝ) + 1))
    convert hd2 using 1
    simp only [f]
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hxne : x ≠ 0 := hx0.ne'
    push_cast
    field_simp
    ring
  have hint : ∫ x in ((1 : ℕ) : ℝ)..(N : ℝ), f x = Real.log N ^ (k + 1) / ((k : ℝ) + 1) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    simp only [F, Nat.cast_one, Real.log_one, sub_zero, sub_self,
      zero_pow (Nat.succ_ne_zero k), mul_zero, zero_sub]
    ring
  rw [hsum_eq]
  refine ⟨?_, ?_⟩
  · rw [← hint]
    refine (hf.integral_le_sum_Ico hN).trans ?_
    refine sum_le_sum_of_subset_of_nonneg Ico_subset_Icc_self fun a ha _ => ?_
    obtain ⟨ha1, haN⟩ := mem_Icc.mp ha
    have har : (0 : ℝ) < a := by exact_mod_cast ha1
    have hle : Real.log a ≤ Real.log N := Real.log_le_log har (by exact_mod_cast haN)
    exact div_nonneg (pow_nonneg (by linarith only [hle]) k) har.le
  · rw [sum_Icc_one_eq_add_sum_Ico hN (fun a => f a)]
    simp only [Nat.cast_one, f, Real.log_one, sub_zero, div_one]
    have h2 : ∑ i ∈ Ico 1 N, (Real.log N - Real.log ((i + 1 : ℕ) : ℝ)) ^ k / ((i + 1 : ℕ) : ℝ) ≤
        Real.log N ^ (k + 1) / ((k : ℝ) + 1) := by
      rw [← hint]
      exact hf.sum_le_integral_Ico hN
    linarith only [h2]

/-! ### Iterating convolution with `ζ` up to `d₄ = ζ^4` -/

lemma pow_succ_sub_pow_succ_le {u v B : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hvB : v ≤ B) :
    ∀ m : ℕ, v ^ (m + 1) - u ^ (m + 1) ≤ ((m : ℝ) + 1) * B ^ m * (v - u)
  | 0 => by simp
  | m + 1 => by
    have hB0 : 0 ≤ B := hu.trans (huv.trans hvB)
    have huB : u ≤ B := huv.trans hvB
    have hv0 : 0 ≤ v := hu.trans huv
    have hvu : 0 ≤ v - u := sub_nonneg.mpr huv
    have ih := pow_succ_sub_pow_succ_le hu huv hvB m
    have hsplit : v ^ (m + 2) - u ^ (m + 2) =
        (v - u) * v ^ (m + 1) + u * (v ^ (m + 1) - u ^ (m + 1)) := by ring
    have h1 : (v - u) * v ^ (m + 1) ≤ (v - u) * B ^ (m + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv0 hvB (m + 1)) hvu
    have h2 : u * (v ^ (m + 1) - u ^ (m + 1)) ≤ B * (((m : ℝ) + 1) * B ^ m * (v - u)) :=
      mul_le_mul huB ih (sub_nonneg.mpr (pow_le_pow_left₀ hu huv (m + 1))) hB0
    rw [hsplit]
    calc (v - u) * v ^ (m + 1) + u * (v ^ (m + 1) - u ^ (m + 1))
        ≤ (v - u) * B ^ (m + 1) + B * (((m : ℝ) + 1) * B ^ m * (v - u)) := add_le_add h1 h2
      _ = (((m + 1 : ℕ) : ℝ) + 1) * B ^ (m + 1) * (v - u) := by push_cast; ring

lemma log_nat_div_bounds {N d : ℕ} (hd : d ∈ Ioc 0 N) :
    0 ≤ Real.log ((N / d : ℕ) : ℝ) ∧
    Real.log ((N / d : ℕ) : ℝ) ≤ Real.log ((N : ℝ) / d) ∧
    Real.log ((N : ℝ) / d) - Real.log ((N / d : ℕ) : ℝ) ≤ 1 ∧
    Real.log ((N : ℝ) / d) ≤ Real.log N := by
  obtain ⟨hd0, hdN⟩ := mem_Ioc.mp hd
  have hN1 : 1 ≤ N := le_trans hd0 hdN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  set M : ℕ := N / d
  have hM1 : 1 ≤ M := (Nat.one_le_div_iff hd0).mpr hdN
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM1
  have hu0 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
  have huv : Real.log (M : ℝ) ≤ Real.log ((N : ℝ) / d) :=
    Real.log_le_log hMr Nat.cast_div_le
  have hvN : Real.log ((N : ℝ) / d) ≤ Real.log N :=
    Real.log_le_log (by positivity) (div_le_self hNr.le hd1)
  have h2M_nat : N ≤ 2 * M * d := by
    calc N = d * M + N % d := (Nat.div_add_mod N d).symm
      _ ≤ d * M + d := Nat.add_le_add_left (Nat.mod_lt N hd0).le _
      _ = d * M + d * 1 := by rw [mul_one]
      _ ≤ d * M + d * M := Nat.add_le_add_left (Nat.mul_le_mul_left d hM1) _
      _ = 2 * M * d := by ring
  have hdiv_le : (N : ℝ) / d ≤ 2 * (M : ℝ) := by
    rw [div_le_iff₀ hdr]
    exact_mod_cast h2M_nat
  have hv_hi : Real.log ((N : ℝ) / d) ≤ Real.log (M : ℝ) + 1 := by
    have hlog2M := Real.log_le_log (by positivity) hdiv_le
    rw [Real.log_mul two_ne_zero hMr.ne'] at hlog2M
    have hl2 : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos two_pos
    linarith only [hlog2M, hl2]
  exact ⟨hu0, huv, by linarith only [hv_hi], hvN⟩

/-- Real-valued zeta arithmetic function `n ↦ 1` (`0` at `0`). -/
def Z : ArithmeticFunction ℝ := ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℝ)

/-- Four-fold divisor function `d₄ = ζ * (ζ * (ζ * ζ))` over `ℝ`. -/
def d4R : ArithmeticFunction ℝ := Z * (Z * (Z * Z))

lemma Z_apply_ne {a : ℕ} (ha : a ≠ 0) : Z a = 1 := by
  simp [Z, zeta_apply_ne ha]

private lemma H_Z_eq_sum (M : ℕ) : H Z M = ∑ a ∈ Ioc 0 M, 1 / (a : ℝ) := by
  unfold H
  refine sum_congr rfl fun a ha => ?_
  rw [Z_apply_ne (mem_Ioc.mp ha).1.ne']

lemma H_Z_bounds {M : ℕ} (hM : 1 ≤ M) :
    Real.log M ≤ H Z M ∧ H Z M ≤ Real.log M + 1 := by
  have hb := logPowSum_bounds 0 hM
  simpa [H_Z_eq_sum] using hb

lemma H_zeta_mul_step (f : ArithmeticFunction ℝ) (j : ℕ) (c C : ℝ)
    (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hf : ∀ M : ℕ, 1 ≤ M → |H f M - c * Real.log M ^ (j + 1)| ≤ C * (Real.log M + 1) ^ j) :
    ∀ N : ℕ, 1 ≤ N →
      |H (Z * f : ArithmeticFunction ℝ) N - (c / ((j : ℝ) + 2)) * Real.log N ^ (j + 2)| ≤
        (C + c * ((j : ℝ) + 2)) * (Real.log N + 1) ^ (j + 1) := by
  intro N hN
  have hlN0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hHZ : H (Z * f : ArithmeticFunction ℝ) N = ∑ a ∈ Ioc 0 N, (1 / (a : ℝ)) * H f (N / a) := by
    rw [H_mul]
    refine sum_congr rfl fun a ha => ?_
    rw [Z_apply_ne (mem_Ioc.mp ha).1.ne']
  set LP : ℝ := ∑ a ∈ Ioc 0 N, Real.log ((N : ℝ) / a) ^ (j + 1) / (a : ℝ)
  set K : ℝ := C + c * ((j : ℝ) + 1)
  have hK0 : 0 ≤ K := by positivity
  have h_step1 : |H (Z * f : ArithmeticFunction ℝ) N - c * LP| ≤ K * (Real.log N + 1) ^ (j + 1) := by
    have hcLP : c * LP = ∑ a ∈ Ioc 0 N, (1 / (a : ℝ)) * (c * Real.log ((N : ℝ) / a) ^ (j + 1)) := by
      simp only [LP, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      ring
    rw [hHZ, hcLP, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ a ∈ Ioc 0 N,
        |(1 / (a : ℝ)) * H f (N / a) - (1 / (a : ℝ)) * (c * Real.log ((N : ℝ) / a) ^ (j + 1))| ≤
          (1 / (a : ℝ)) * (K * (Real.log N + 1) ^ j) := by
      intro a ha
      obtain ⟨ha0, haN⟩ := mem_Ioc.mp ha
      have har : (0 : ℝ) < a := by exact_mod_cast ha0
      have hMa : 1 ≤ N / a := (Nat.one_le_div_iff ha0).mpr haN
      obtain ⟨hu0, huv, hvu1, hvN⟩ := log_nat_div_bounds ha
      set u : ℝ := Real.log ((N / a : ℕ) : ℝ)
      set v : ℝ := Real.log ((N : ℝ) / a)
      have hvB : v ≤ Real.log N + 1 := by linarith only [hvN]
      have hf_a := hf (N / a) hMa
      have huN : (u + 1) ^ j ≤ (Real.log N + 1) ^ j :=
        pow_le_pow_left₀ (by linarith only [hu0]) (by linarith only [huv, hvN]) j
      have herr1 : |H f (N / a) - c * u ^ (j + 1)| ≤ C * (Real.log N + 1) ^ j :=
        hf_a.trans (mul_le_mul_of_nonneg_left huN hC)
      have hpow_diff : v ^ (j + 1) - u ^ (j + 1) ≤ ((j : ℝ) + 1) * (Real.log N + 1) ^ j := by
        have hp := pow_succ_sub_pow_succ_le hu0 huv hvB j
        calc v ^ (j + 1) - u ^ (j + 1)
            ≤ ((j : ℝ) + 1) * (Real.log N + 1) ^ j * (v - u) := hp
          _ ≤ ((j : ℝ) + 1) * (Real.log N + 1) ^ j * 1 :=
              mul_le_mul_of_nonneg_left hvu1 (by positivity)
          _ = ((j : ℝ) + 1) * (Real.log N + 1) ^ j := mul_one _
      have herr2 : |c * u ^ (j + 1) - c * v ^ (j + 1)| ≤
          c * (((j : ℝ) + 1) * (Real.log N + 1) ^ j) := by
        have heq : c * u ^ (j + 1) - c * v ^ (j + 1) = -(c * (v ^ (j + 1) - u ^ (j + 1))) := by
          ring
        have hnn : 0 ≤ v ^ (j + 1) - u ^ (j + 1) :=
          sub_nonneg.mpr (pow_le_pow_left₀ hu0 huv (j + 1))
        rw [heq, abs_neg, abs_mul, abs_of_nonneg hc, abs_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_left hpow_diff hc
      have herr : |H f (N / a) - c * v ^ (j + 1)| ≤ K * (Real.log N + 1) ^ j := by
        calc |H f (N / a) - c * v ^ (j + 1)|
            ≤ |H f (N / a) - c * u ^ (j + 1)| + |c * u ^ (j + 1) - c * v ^ (j + 1)| :=
              abs_sub_le _ _ _
          _ ≤ C * (Real.log N + 1) ^ j + c * (((j : ℝ) + 1) * (Real.log N + 1) ^ j) :=
              add_le_add herr1 herr2
          _ = K * (Real.log N + 1) ^ j := by simp only [K]; ring
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / a)]
      exact mul_le_mul_of_nonneg_left herr (by positivity)
    refine (sum_le_sum hterm).trans ?_
    rw [← sum_mul, ← H_Z_eq_sum]
    calc H Z N * (K * (Real.log N + 1) ^ j)
        ≤ (Real.log N + 1) * (K * (Real.log N + 1) ^ j) :=
          mul_le_mul_of_nonneg_right (H_Z_bounds hN).2 (by positivity)
      _ = K * (Real.log N + 1) ^ (j + 1) := by ring
  have h_step2 : |c * LP - (c / ((j : ℝ) + 2)) * Real.log N ^ (j + 2)| ≤
      c * (Real.log N + 1) ^ (j + 1) := by
    obtain ⟨hlo, hhi⟩ := logPowSum_bounds (j + 1) hN
    have hj2 : ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 := by push_cast; ring
    rw [hj2] at hlo hhi
    have hLP : |LP - Real.log N ^ (j + 2) / ((j : ℝ) + 2)| ≤ (Real.log N + 1) ^ (j + 1) := by
      have hpow : Real.log N ^ (j + 1) ≤ (Real.log N + 1) ^ (j + 1) :=
        pow_le_pow_left₀ hlN0 (by linarith only [hlN0]) (j + 1)
      rw [abs_le]
      constructor <;> linarith only [hlo, hhi, hpow]
    have heq : c * LP - (c / ((j : ℝ) + 2)) * Real.log N ^ (j + 2) =
        c * (LP - Real.log N ^ (j + 2) / ((j : ℝ) + 2)) := by ring
    rw [heq, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hLP hc
  calc |H (Z * f : ArithmeticFunction ℝ) N - (c / ((j : ℝ) + 2)) * Real.log N ^ (j + 2)|
      ≤ |H (Z * f : ArithmeticFunction ℝ) N - c * LP| +
          |c * LP - (c / ((j : ℝ) + 2)) * Real.log N ^ (j + 2)| :=
        abs_sub_le _ _ _
    _ ≤ K * (Real.log N + 1) ^ (j + 1) + c * (Real.log N + 1) ^ (j + 1) :=
        add_le_add h_step1 h_step2
    _ = (C + c * ((j : ℝ) + 2)) * (Real.log N + 1) ^ (j + 1) := by simp only [K]; ring

/-- Asymptotic for `H d₄ M = ∑_{1 ≤ m ≤ M} d₄(m) / m`. -/
lemma H_d4_asymp :
    ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ M : ℕ, 1 ≤ M →
      |H d4R M - (1 / 24 : ℝ) * Real.log M ^ 4| ≤ C₄ * (Real.log M + 1) ^ 3 := by
  have h1 : ∀ M : ℕ, 1 ≤ M → |H Z M - (1 : ℝ) * Real.log M ^ 1| ≤ (1 : ℝ) * (Real.log M + 1) ^ 0 := by
    intro M hM
    obtain ⟨hlo, hhi⟩ := H_Z_bounds hM
    simp only [pow_one, pow_zero, one_mul, mul_one]
    rw [abs_le]
    constructor <;> linarith only [hlo, hhi]
  have h2 : ∀ M : ℕ, 1 ≤ M →
      |H (Z * Z : ArithmeticFunction ℝ) M - (1 / 2 : ℝ) * Real.log M ^ 2| ≤
        (3 : ℝ) * (Real.log M + 1) ^ 1 := by
    intro M hM
    have h := H_zeta_mul_step Z 0 1 1 (by norm_num) (by norm_num) h1 M hM
    norm_num at h ⊢
    exact h
  have h3 : ∀ M : ℕ, 1 ≤ M →
      |H (Z * (Z * Z) : ArithmeticFunction ℝ) M - (1 / 6 : ℝ) * Real.log M ^ 3| ≤
        (9 / 2 : ℝ) * (Real.log M + 1) ^ 2 := by
    intro M hM
    have h := H_zeta_mul_step (Z * Z) 1 (1 / 2) 3 (by norm_num) (by norm_num) h2 M hM
    norm_num at h ⊢
    exact h
  refine ⟨31 / 6, by norm_num, fun M hM => ?_⟩
  have h4 := H_zeta_mul_step (Z * (Z * Z)) 2 (1 / 6) (9 / 2) (by norm_num) (by norm_num) h3 M hM
  change |H (Z * (Z * (Z * Z)) : ArithmeticFunction ℝ) M - (1 / 24 : ℝ) * Real.log M ^ 4| ≤ _
  norm_num at h4 ⊢
  exact h4

/-! ### Convolution identity `E = Q * d₄` and square-divisor sum -/

/-- `n ↦ d(n)²` as a real-valued arithmetic function. -/
def ER : ArithmeticFunction ℝ :=
  ((LeanClassics.SquaredDivisorLSeries.E : ArithmeticFunction ℕ) : ArithmeticFunction ℝ)

/-- `Q(k²) = μ(k)` (`0` off squares) as a real-valued arithmetic function. -/
def QR : ArithmeticFunction ℝ :=
  ((LeanClassics.SquarefreeLSeries.Q : ArithmeticFunction ℤ) : ArithmeticFunction ℝ)

private lemma DZ_eq :
    ((LeanClassics.DivisorSquareLSeries.D : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) =
      (ζ : ArithmeticFunction ℤ) *
        ((ζ : ArithmeticFunction ℤ) * LeanClassics.SquarefreeLSeries.Msq) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [natCoe_apply, coe_zeta_mul_apply]
  change ((ArithmeticFunction.sigma 0 (n ^ 2) : ℕ) : ℤ) = _
  rw [LeanClassics.DivisorSquareLSeries.sigma_zero_sq_eq]
  push_cast
  refine sum_congr rfl fun d hd => ?_
  rw [coe_zeta_mul_apply]
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  have h := LeanClassics.TwoPowOmega.two_pow_omega_eq hd0
  show (2 : ℤ) ^ ArithmeticFunction.cardDistinctFactors d = ∑ e ∈ d.divisors, μ e ^ 2
  exact_mod_cast h

private lemma EZ_eq :
    ((LeanClassics.SquaredDivisorLSeries.E : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) =
      LeanClassics.SquarefreeLSeries.Q *
        ((ζ : ArithmeticFunction ℤ) *
          ((ζ : ArithmeticFunction ℤ) *
            ((ζ : ArithmeticFunction ℤ) * (ζ : ArithmeticFunction ℤ)))) := by
  rw [LeanClassics.SquaredDivisorLSeries.E_eq, natCoe_mul, DZ_eq,
    ← LeanClassics.SquarefreeLSeries.zeta_mul_Q]
  ring

lemma ER_eq : ER = QR * d4R := by
  have hZ : (((ζ : ArithmeticFunction ℤ) : ArithmeticFunction ℝ)) = Z := by
    ext n; simp [Z]
  have hE : ((((LeanClassics.SquaredDivisorLSeries.E : ArithmeticFunction ℕ) :
      ArithmeticFunction ℤ) : ArithmeticFunction ℝ)) = ER := by
    ext n; simp [ER]
  have h := congrArg (fun f : ArithmeticFunction ℤ => (f : ArithmeticFunction ℝ)) EZ_eq
  simp only [intCoe_mul, hZ, hE] at h
  exact h

/-- Exact decomposition `∑_{1 ≤ n ≤ N} d(n)² / n = ∑_{1 ≤ k ≤ N} (μ(k) / k²) H d₄ ⌊N / k²⌋`. -/
lemma H_ER_eq_sum_moebius (N : ℕ) :
    H ER N = ∑ k ∈ Ioc 0 N, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 *
      H d4R (N / (k * k)) := by
  rw [ER_eq, H_mul]
  set S_sq := (Ioc 0 N).filter (fun k => k * k ≤ N)
  have hsub : S_sq.image (fun k => k * k) ⊆ Ioc 0 N := by
    intro d hd
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hd
    obtain ⟨hkI, hkkN⟩ := mem_filter.mp hk
    have hk0 : 0 < k := (mem_Ioc.mp hkI).1
    exact mem_Ioc.mpr ⟨Nat.mul_pos hk0 hk0, hkkN⟩
  have hzero : ∀ d ∈ Ioc 0 N, d ∉ S_sq.image (fun k => k * k) →
      (QR d / (d : ℝ)) * H d4R (N / d) = 0 := by
    intro d hd hnd
    have hq : LeanClassics.SquarefreeLSeries.Q d = 0 := by
      by_contra hne
      obtain ⟨k, hk0, rfl⟩ := LeanClassics.SquarefreeLSeries.Q_support hne
      have hkkN : k * k ≤ N := (mem_Ioc.mp hd).2
      have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hkN : k ≤ N := (Nat.le_mul_of_pos_right k hkpos).trans hkkN
      have hkS : k ∈ S_sq := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hkpos, hkN⟩, hkkN⟩
      exact hnd (mem_image_of_mem _ hkS)
    simp [QR, hq]
  rw [← sum_subset hsub hzero]
  have hinj : Set.InjOn (fun k : ℕ => k * k) (S_sq : Set ℕ) :=
    fun a _ b _ h => Nat.mul_self_inj.mp h
  rw [sum_image hinj]
  have hcongr : ∑ k ∈ S_sq, (QR (k * k) / ((k * k : ℕ) : ℝ)) * H d4R (N / (k * k)) =
      ∑ k ∈ S_sq, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 * H d4R (N / (k * k)) := by
    refine sum_congr rfl fun k hk => ?_
    have hk0 : k ≠ 0 := (mem_Ioc.mp (mem_filter.mp hk).1).1.ne'
    have hQ : QR (k * k) = (ArithmeticFunction.moebius k : ℝ) := by
      simp [QR, LeanClassics.SquarefreeLSeries.Q_sq hk0]
    rw [hQ]
    push_cast
    ring
  rw [hcongr]
  refine sum_subset (filter_subset _ _) fun k hk hnk => ?_
  have hlt : N < k * k := by
    simp only [S_sq, mem_filter, hk, true_and, not_le] at hnk
    exact hnk
  rw [Nat.div_eq_of_lt hlt, H_zero, mul_zero]

/-! ### Weighted Möbius-log series and final asymptotic -/

lemma summable_log_pow_div_sq (m : ℕ) :
    Summable fun d : ℕ => Real.log d ^ m / (d : ℝ) ^ 2 := by
  rcases m with _ | m
  · simp
  · set ε : ℝ := 1 / (2 * ((m : ℝ) + 1))
    have hε : 0 < ε := by positivity
    refine (((summable_nat_rpow_inv (p := 3 / 2)).mpr (by norm_num)).mul_left
      (1 / ε ^ (m + 1))).of_nonneg_of_le
      (fun d => by
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · simp
        · exact div_nonneg (pow_nonneg (Real.log_nonneg (by exact_mod_cast hd)) (m + 1))
            (by positivity))
      fun d => ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd
    have hl0 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
    have hl := Real.log_le_rpow_div hdr.le hε
    have hpow : Real.log d ^ (m + 1) ≤ ((d : ℝ) ^ ε / ε) ^ (m + 1) :=
      pow_le_pow_left₀ hl0 hl (m + 1)
    have hrpow : ((d : ℝ) ^ ε) ^ (m + 1) = (d : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hdr.le]
      congr 1
      simp only [ε]
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp
    have hd2 : (d : ℝ) ^ 2 = (d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_add hdr]
      norm_num
    rw [div_pow, hrpow] at hpow
    rw [hd2, div_le_iff₀ (by positivity)]
    have h32 : 0 < (d : ℝ) ^ (3 / 2 : ℝ) := by positivity
    have hεp : 0 < ε ^ (m + 1) := by positivity
    calc Real.log d ^ (m + 1) ≤ (d : ℝ) ^ (1 / 2 : ℝ) / ε ^ (m + 1) := hpow
      _ = 1 / ε ^ (m + 1) * ((d : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
            ((d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (3 / 2 : ℝ)) := by
          field_simp

private lemma H_d4_sq_sub_le {C₄ : ℝ} (hC₄0 : 0 ≤ C₄)
    (hC₄ : ∀ M : ℕ, 1 ≤ M → |H d4R M - (1 / 24 : ℝ) * Real.log M ^ 4| ≤ C₄ * (Real.log M + 1) ^ 3)
    {N k : ℕ} (hN : 1 ≤ N) (hk : k ∈ Ioc 0 N) :
    |H d4R (N / (k * k)) - (1 / 24 : ℝ) * (Real.log N - 2 * Real.log k) ^ 4| ≤
      (C₄ + 1) * (Real.log N + 1) ^ 3 + Real.log k ^ 4 := by
  have hk0 : 0 < k := (mem_Ioc.mp hk).1
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlk0 : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk0)
  have hlN0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  by_cases hkk : k * k ≤ N
  · have hd : k * k ∈ Ioc 0 N := mem_Ioc.mpr ⟨Nat.mul_pos hk0 hk0, hkk⟩
    obtain ⟨hu0, huv, hvu1, hvN⟩ := log_nat_div_bounds hd
    set u : ℝ := Real.log ((N / (k * k) : ℕ) : ℝ)
    set v : ℝ := Real.log ((N : ℝ) / ((k * k : ℕ) : ℝ))
    have hv_eq : v = Real.log N - 2 * Real.log k := by
      simp only [v]
      rw [Real.log_div hNr.ne' (by positivity), Nat.cast_mul, Real.log_mul hkr.ne' hkr.ne']
      ring
    have hM1 : 1 ≤ N / (k * k) := (Nat.one_le_div_iff (Nat.mul_pos hk0 hk0)).mpr hkk
    have huN : (u + 1) ^ 3 ≤ (Real.log N + 1) ^ 3 :=
      pow_le_pow_left₀ (by linarith only [hu0]) (by linarith only [huv, hvN]) 3
    have herr1 : |H d4R (N / (k * k)) - (1 / 24 : ℝ) * u ^ 4| ≤ C₄ * (Real.log N + 1) ^ 3 :=
      (hC₄ _ hM1).trans (mul_le_mul_of_nonneg_left huN hC₄0)
    have hpow4 : v ^ 4 - u ^ 4 ≤ 4 * (Real.log N + 1) ^ 3 := by
      have hp := pow_succ_sub_pow_succ_le hu0 huv (by linarith only [hvN] : v ≤ Real.log N + 1) 3
      calc v ^ 4 - u ^ 4
          ≤ ((3 : ℕ) + 1 : ℝ) * (Real.log N + 1) ^ 3 * (v - u) := hp
        _ ≤ 4 * (Real.log N + 1) ^ 3 * 1 := by
            have h4 : ((3 : ℕ) + 1 : ℝ) = 4 := by norm_num
            rw [h4]
            exact mul_le_mul_of_nonneg_left hvu1 (by positivity)
        _ = 4 * (Real.log N + 1) ^ 3 := mul_one _
    have herr2 : |(1 / 24 : ℝ) * u ^ 4 - (1 / 24 : ℝ) * v ^ 4| ≤ (Real.log N + 1) ^ 3 := by
      have heq : (1 / 24 : ℝ) * u ^ 4 - (1 / 24 : ℝ) * v ^ 4 = -((1 / 24 : ℝ) * (v ^ 4 - u ^ 4)) := by
        ring
      have hnn : 0 ≤ v ^ 4 - u ^ 4 := sub_nonneg.mpr (pow_le_pow_left₀ hu0 huv 4)
      have hB_nn : 0 ≤ (Real.log N + 1) ^ 3 := by positivity
      rw [heq, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 24), abs_of_nonneg hnn]
      linarith only [hpow4, hB_nn]
    rw [← hv_eq]
    have hlk4 : 0 ≤ Real.log k ^ 4 := by positivity
    calc |H d4R (N / (k * k)) - (1 / 24 : ℝ) * v ^ 4|
        ≤ |H d4R (N / (k * k)) - (1 / 24 : ℝ) * u ^ 4| +
            |(1 / 24 : ℝ) * u ^ 4 - (1 / 24 : ℝ) * v ^ 4| := abs_sub_le _ _ _
      _ ≤ C₄ * (Real.log N + 1) ^ 3 + (Real.log N + 1) ^ 3 := add_le_add herr1 herr2
      _ ≤ (C₄ + 1) * (Real.log N + 1) ^ 3 + Real.log k ^ 4 := by linarith only [hlk4]
  · replace hkk := not_le.mp hkk
    rw [Nat.div_eq_of_lt hkk, H_zero, zero_sub, abs_neg]
    have hlt : Real.log N ≤ 2 * Real.log k := by
      have h1 : (N : ℝ) ≤ (k : ℝ) ^ 2 := by rw [sq]; exact_mod_cast hkk.le
      have h2 := Real.log_le_log hNr h1
      rw [Real.log_pow] at h2
      push_cast at h2
      linarith only [h2]
    have hpow : (Real.log N - 2 * Real.log k) ^ 4 ≤ (2 * Real.log k) ^ 4 := by
      have hneg : (Real.log N - 2 * Real.log k) ^ 4 = (2 * Real.log k - Real.log N) ^ 4 := by ring
      rw [hneg]
      exact pow_le_pow_left₀ (by linarith only [hlt]) (by linarith only [hlN0]) 4
    have hnonneg : 0 ≤ (1 / 24 : ℝ) * (Real.log N - 2 * Real.log k) ^ 4 := by positivity
    rw [abs_of_nonneg hnonneg]
    have hC_nn : 0 ≤ (C₄ + 1) * (Real.log N + 1) ^ 3 := by positivity
    have hlk4 : 0 ≤ Real.log k ^ 4 := by positivity
    have h16 : (2 * Real.log k) ^ 4 = 16 * Real.log k ^ 4 := by ring
    rw [h16] at hpow
    linarith only [hpow, hC_nn, hlk4]

/-- **Rung 2 theorem**: `∑_{1 ≤ n ≤ N} d(n)² / n = (1 / (4 π²)) (log N)⁴ + O((log N)³)`. -/
theorem divisorSqHarmonicAsymp : InghamR1.DivisorSqHarmonicAsymp := by
  obtain ⟨C₄, hC₄0, hC₄⟩ := H_d4_asymp
  set L1 : ℝ := ∑' d : ℕ, Real.log d ^ 1 / (d : ℝ) ^ 2
  set L2 : ℝ := ∑' d : ℕ, Real.log d ^ 2 / (d : ℝ) ^ 2
  set L3 : ℝ := ∑' d : ℕ, Real.log d ^ 3 / (d : ℝ) ^ 2
  set L4 : ℝ := ∑' d : ℕ, Real.log d ^ 4 / (d : ℝ) ^ 2
  have hLm_nn : ∀ m : ℕ, 0 ≤ ∑' d : ℕ, Real.log d ^ m / (d : ℝ) ^ 2 := fun m =>
    tsum_nonneg fun d => by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · exact div_nonneg (pow_nonneg (Real.log_nonneg (by exact_mod_cast hd)) m) (by positivity)
  have hL1_nn : 0 ≤ L1 := hLm_nn 1
  have hL2_nn : 0 ≤ L2 := hLm_nn 2
  have hL3_nn : 0 ≤ L3 := hLm_nn 3
  have hL4_nn : 0 ≤ L4 := hLm_nn 4
  have hl2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set c₀ : ℝ := 1 / Real.log 2
  have hc₀_pos : 0 < c₀ := by positivity
  set C : ℝ :=
    (π ^ 2 / 6) * (C₄ + 1) * (1 + c₀) ^ 3 +
    L4 * c₀ ^ 3 +
    1 +
    (1 / 3) * L1 +
    L2 * c₀ +
    (4 / 3) * L3 * c₀ ^ 2 +
    (2 / 3) * L4 * c₀ ^ 3
  refine ⟨C, by positivity, fun N hN2 => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  have hlN_ge : Real.log 2 ≤ Real.log N := Real.log_le_log two_pos (by exact_mod_cast hN2)
  have hlN_pos : 0 < Real.log N := lt_of_lt_of_le hl2_pos hlN_ge
  have hc₀u : 1 ≤ c₀ * Real.log N := by
    simp only [c₀]
    rw [one_div_mul_eq_div, one_le_div hl2_pos]
    exact hlN_ge
  have hu0_le : 1 ≤ c₀ ^ 3 * Real.log N ^ 3 := by
    calc (1 : ℝ) ≤ (c₀ * Real.log N) ^ 3 := one_le_pow₀ hc₀u
      _ = c₀ ^ 3 * Real.log N ^ 3 := mul_pow _ _ 3
  have hu1_le : Real.log N ≤ c₀ ^ 2 * Real.log N ^ 3 := by
    have hsq : 1 ≤ (c₀ * Real.log N) ^ 2 := one_le_pow₀ hc₀u
    calc Real.log N = 1 * Real.log N := (one_mul _).symm
      _ ≤ (c₀ * Real.log N) ^ 2 * Real.log N := mul_le_mul_of_nonneg_right hsq hlN_pos.le
      _ = c₀ ^ 2 * Real.log N ^ 3 := by ring
  have hu2_le : Real.log N ^ 2 ≤ c₀ * Real.log N ^ 3 := by
    calc Real.log N ^ 2 = 1 * Real.log N ^ 2 := (one_mul _).symm
      _ ≤ (c₀ * Real.log N) * Real.log N ^ 2 :=
          mul_le_mul_of_nonneg_right hc₀u (by positivity)
      _ = c₀ * Real.log N ^ 3 := by ring
  have hu13_le : (Real.log N + 1) ^ 3 ≤ (1 + c₀) ^ 3 * Real.log N ^ 3 := by
    have hadd : Real.log N + 1 ≤ (1 + c₀) * Real.log N := by linarith only [hc₀u]
    calc (Real.log N + 1) ^ 3 ≤ ((1 + c₀) * Real.log N) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hadd 3
      _ = (1 + c₀) ^ 3 * Real.log N ^ 3 := mul_pow _ _ 3
  have hsum_eq : (∑ n ∈ Icc 1 N, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 / n) = H ER N := by
    have hI : Icc 1 N = Ioc 0 N := by ext n; simp only [mem_Icc, mem_Ioc]; omega
    rw [hI, H]
    refine sum_congr rfl fun n _ => ?_
    simp only [ER, natCoe_apply]
    change _ = ((ArithmeticFunction.sigma 0 n ^ 2 : ℕ) : ℝ) / n
    push_cast
    rfl
  rw [hsum_eq, H_ER_eq_sum_moebius]
  have hμ : ∀ k : ℕ, |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := fun k => by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hZs : ∑ k ∈ Ioc 0 N, 1 / (k : ℝ) ^ 2 ≤ π ^ 2 / 6 := by
    rw [← hasSum_zeta_two.tsum_eq]
    exact hasSum_zeta_two.summable.sum_le_tsum _ fun d _ => by positivity
  have hLs : ∀ m : ℕ, ∑ k ∈ Ioc 0 N, Real.log k ^ m / (k : ℝ) ^ 2 ≤
      ∑' d : ℕ, Real.log d ^ m / (d : ℝ) ^ 2 := fun m =>
    (summable_log_pow_div_sq m).sum_le_tsum _ fun d _ => by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · exact div_nonneg (pow_nonneg (Real.log_nonneg (by exact_mod_cast hd)) m) (by positivity)
  set Approx : ℝ := ∑ k ∈ Ioc 0 N,
    (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 *
      ((1 / 24 : ℝ) * (Real.log N - 2 * Real.log k) ^ 4)
  have h_err1 : |∑ k ∈ Ioc 0 N, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 *
        H d4R (N / (k * k)) - Approx| ≤
      ((π ^ 2 / 6) * (C₄ + 1) * (1 + c₀) ^ 3 + L4 * c₀ ^ 3) * Real.log N ^ 3 := by
    simp only [Approx, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hb : ∀ k ∈ Ioc 0 N,
        |(ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 * H d4R (N / (k * k)) -
          (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 *
            ((1 / 24 : ℝ) * (Real.log N - 2 * Real.log k) ^ 4)| ≤
          ((C₄ + 1) * (Real.log N + 1) ^ 3) * (1 / (k : ℝ) ^ 2) +
            Real.log k ^ 4 / (k : ℝ) ^ 2 := by
      intro k hk
      rw [← mul_sub, abs_mul, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2)]
      calc |(ArithmeticFunction.moebius k : ℝ)| / (k : ℝ) ^ 2 *
            |H d4R (N / (k * k)) - (1 / 24 : ℝ) * (Real.log N - 2 * Real.log k) ^ 4|
          ≤ 1 / (k : ℝ) ^ 2 * ((C₄ + 1) * (Real.log N + 1) ^ 3 + Real.log k ^ 4) :=
            mul_le_mul (div_le_div_of_nonneg_right (hμ k) (by positivity))
              (H_d4_sq_sub_le hC₄0 hC₄ hN1 hk) (abs_nonneg _) (by positivity)
        _ = ((C₄ + 1) * (Real.log N + 1) ^ 3) * (1 / (k : ℝ) ^ 2) +
              Real.log k ^ 4 / (k : ℝ) ^ 2 := by ring
    refine (sum_le_sum hb).trans ?_
    rw [sum_add_distrib, ← mul_sum]
    have hp1 : ((C₄ + 1) * (Real.log N + 1) ^ 3) * (∑ k ∈ Ioc 0 N, 1 / (k : ℝ) ^ 2) ≤
        (π ^ 2 / 6) * (C₄ + 1) * (1 + c₀) ^ 3 * Real.log N ^ 3 := by
      calc ((C₄ + 1) * (Real.log N + 1) ^ 3) * (∑ k ∈ Ioc 0 N, 1 / (k : ℝ) ^ 2)
          ≤ ((C₄ + 1) * ((1 + c₀) ^ 3 * Real.log N ^ 3)) * (π ^ 2 / 6) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hu13_le (by positivity)) hZs
              (sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = (π ^ 2 / 6) * (C₄ + 1) * (1 + c₀) ^ 3 * Real.log N ^ 3 := by ring
    have hp2 : ∑ k ∈ Ioc 0 N, Real.log k ^ 4 / (k : ℝ) ^ 2 ≤ L4 * c₀ ^ 3 * Real.log N ^ 3 := by
      calc ∑ k ∈ Ioc 0 N, Real.log k ^ 4 / (k : ℝ) ^ 2
          ≤ L4 := hLs 4
        _ = L4 * 1 := (mul_one _).symm
        _ ≤ L4 * (c₀ ^ 3 * Real.log N ^ 3) := mul_le_mul_of_nonneg_left hu0_le hL4_nn
        _ = L4 * c₀ ^ 3 * Real.log N ^ 3 := by ring
    linarith only [hp1, hp2]
  set S0 : ℝ := ∑ k ∈ Ioc 0 N, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2
  set Sm : ℕ → ℝ := fun m =>
    ∑ k ∈ Ioc 0 N, (ArithmeticFunction.moebius k : ℝ) * Real.log k ^ m / (k : ℝ) ^ 2
  have hSm_le : ∀ m : ℕ, |Sm m| ≤ ∑' d : ℕ, Real.log d ^ m / (d : ℝ) ^ 2 := by
    intro m
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k hk => ?_).trans (hLs m))
    have hlk : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (mem_Ioc.mp hk).1)
    rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg hlk m),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2)]
    calc |(ArithmeticFunction.moebius k : ℝ)| * Real.log k ^ m / (k : ℝ) ^ 2
        ≤ 1 * Real.log k ^ m / (k : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hμ k) (pow_nonneg hlk m)) (by positivity)
      _ = Real.log k ^ m / (k : ℝ) ^ 2 := by ring
  have hApprox_expand : Approx =
      (1 / 24 : ℝ) * Real.log N ^ 4 * S0 -
      (1 / 3 : ℝ) * Real.log N ^ 3 * Sm 1 +
      Real.log N ^ 2 * Sm 2 -
      (4 / 3 : ℝ) * Real.log N * Sm 3 +
      (2 / 3 : ℝ) * Sm 4 := by
    simp only [Approx, S0, Sm, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    ring
  have h_tail0 : |(1 / 24 : ℝ) * Real.log N ^ 4 * S0 - (1 / (4 * π ^ 2)) * Real.log N ^ 4| ≤
      Real.log N ^ 3 := by
    have heq : (1 / 24 : ℝ) * Real.log N ^ 4 * S0 - (1 / (4 * π ^ 2)) * Real.log N ^ 4 =
        -((1 / 24 : ℝ) * Real.log N ^ 4 * (6 / π ^ 2 - S0)) := by ring
    rw [heq, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 24 : ℝ) * Real.log N ^ 4)]
    have hT := LeanClassics.SquarefreeCount.tail_le hN1
    have hlN_N : Real.log N ≤ N := (Real.log_le_sub_one_of_pos hNr).trans (by linarith only [hNr])
    have hdiv1 : Real.log N / N ≤ 1 := (div_le_one hNr).mpr hlN_N
    calc (1 / 24 : ℝ) * Real.log N ^ 4 * |6 / π ^ 2 - S0|
        ≤ (1 / 24 : ℝ) * Real.log N ^ 4 * (1 / N) :=
          mul_le_mul_of_nonneg_left hT (by positivity)
      _ = (1 / 24 : ℝ) * (Real.log N / N) * Real.log N ^ 3 := by ring
      _ ≤ (1 / 24 : ℝ) * 1 * Real.log N ^ 3 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdiv1 (by norm_num)) (by positivity)
      _ ≤ Real.log N ^ 3 := by linarith only [ (by positivity : (0 : ℝ) ≤ Real.log N ^ 3) ]
  have hb1 : |-(1 / 3 : ℝ) * Real.log N ^ 3 * Sm 1| ≤ (1 / 3) * L1 * Real.log N ^ 3 := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.log N ^ 3)]
    calc (1 / 3 : ℝ) * Real.log N ^ 3 * |Sm 1|
        ≤ (1 / 3 : ℝ) * Real.log N ^ 3 * L1 :=
          mul_le_mul_of_nonneg_left (hSm_le 1) (by positivity)
      _ = (1 / 3) * L1 * Real.log N ^ 3 := by ring
  have hb2 : |Real.log N ^ 2 * Sm 2| ≤ L2 * c₀ * Real.log N ^ 3 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.log N ^ 2)]
    calc Real.log N ^ 2 * |Sm 2|
        ≤ (c₀ * Real.log N ^ 3) * L2 :=
          mul_le_mul hu2_le (hSm_le 2) (abs_nonneg _) (by positivity)
      _ = L2 * c₀ * Real.log N ^ 3 := by ring
  have hb3 : |-(4 / 3 : ℝ) * Real.log N * Sm 3| ≤ (4 / 3) * L3 * c₀ ^ 2 * Real.log N ^ 3 := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3),
      abs_of_nonneg hlN_pos.le]
    calc (4 / 3 : ℝ) * Real.log N * |Sm 3|
        ≤ (4 / 3 : ℝ) * (c₀ ^ 2 * Real.log N ^ 3) * L3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hu1_le (by norm_num)) (hSm_le 3)
            (abs_nonneg _) (by positivity)
      _ = (4 / 3) * L3 * c₀ ^ 2 * Real.log N ^ 3 := by ring
  have hb4 : |(2 / 3 : ℝ) * Sm 4| ≤ (2 / 3) * L4 * c₀ ^ 3 * Real.log N ^ 3 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    calc (2 / 3 : ℝ) * |Sm 4|
        ≤ (2 / 3 : ℝ) * L4 := mul_le_mul_of_nonneg_left (hSm_le 4) (by norm_num)
      _ = (2 / 3 : ℝ) * L4 * 1 := (mul_one _).symm
      _ ≤ (2 / 3 : ℝ) * L4 * (c₀ ^ 3 * Real.log N ^ 3) :=
          mul_le_mul_of_nonneg_left hu0_le (by positivity)
      _ = (2 / 3) * L4 * c₀ ^ 3 * Real.log N ^ 3 := by ring
  have h_err2 : |Approx - (1 / (4 * π ^ 2)) * Real.log N ^ 4| ≤
      (1 + (1 / 3) * L1 + L2 * c₀ + (4 / 3) * L3 * c₀ ^ 2 + (2 / 3) * L4 * c₀ ^ 3) *
        Real.log N ^ 3 := by
    have hsplit : Approx - (1 / (4 * π ^ 2)) * Real.log N ^ 4 =
        (((1 / 24 : ℝ) * Real.log N ^ 4 * S0 - (1 / (4 * π ^ 2)) * Real.log N ^ 4) +
          (-(1 / 3 : ℝ) * Real.log N ^ 3 * Sm 1)) +
        ((Real.log N ^ 2 * Sm 2 + (-(4 / 3 : ℝ) * Real.log N * Sm 3)) +
          (2 / 3 : ℝ) * Sm 4) := by
      rw [hApprox_expand]; ring
    rw [hsplit]
    have htri : |(((1 / 24 : ℝ) * Real.log N ^ 4 * S0 - (1 / (4 * π ^ 2)) * Real.log N ^ 4) +
          (-(1 / 3 : ℝ) * Real.log N ^ 3 * Sm 1)) +
        ((Real.log N ^ 2 * Sm 2 + (-(4 / 3 : ℝ) * Real.log N * Sm 3)) +
          (2 / 3 : ℝ) * Sm 4)| ≤
        |(1 / 24 : ℝ) * Real.log N ^ 4 * S0 - (1 / (4 * π ^ 2)) * Real.log N ^ 4| +
        |-(1 / 3 : ℝ) * Real.log N ^ 3 * Sm 1| +
        |Real.log N ^ 2 * Sm 2| +
        |-(4 / 3 : ℝ) * Real.log N * Sm 3| +
        |(2 / 3 : ℝ) * Sm 4| := by
      have t1 := abs_add_le
        (((1 / 24 : ℝ) * Real.log N ^ 4 * S0 - (1 / (4 * π ^ 2)) * Real.log N ^ 4) +
          (-(1 / 3 : ℝ) * Real.log N ^ 3 * Sm 1))
        ((Real.log N ^ 2 * Sm 2 + (-(4 / 3 : ℝ) * Real.log N * Sm 3)) +
          (2 / 3 : ℝ) * Sm 4)
      have t2 := abs_add_le
        ((1 / 24 : ℝ) * Real.log N ^ 4 * S0 - (1 / (4 * π ^ 2)) * Real.log N ^ 4)
        (-(1 / 3 : ℝ) * Real.log N ^ 3 * Sm 1)
      have t3 := abs_add_le
        (Real.log N ^ 2 * Sm 2 + (-(4 / 3 : ℝ) * Real.log N * Sm 3))
        ((2 / 3 : ℝ) * Sm 4)
      have t4 := abs_add_le
        (Real.log N ^ 2 * Sm 2)
        (-(4 / 3 : ℝ) * Real.log N * Sm 3)
      linarith only [t1, t2, t3, t4]
    refine htri.trans ?_
    have hcomb : Real.log N ^ 3 + (1 / 3) * L1 * Real.log N ^ 3 + L2 * c₀ * Real.log N ^ 3 +
        (4 / 3) * L3 * c₀ ^ 2 * Real.log N ^ 3 + (2 / 3) * L4 * c₀ ^ 3 * Real.log N ^ 3 =
        (1 + (1 / 3) * L1 + L2 * c₀ + (4 / 3) * L3 * c₀ ^ 2 + (2 / 3) * L4 * c₀ ^ 3) *
          Real.log N ^ 3 := by ring
    linarith only [h_tail0, hb1, hb2, hb3, hb4, hcomb]
  calc |∑ k ∈ Ioc 0 N, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 *
          H d4R (N / (k * k)) - (1 / (4 * π ^ 2)) * Real.log N ^ 4|
      ≤ |∑ k ∈ Ioc 0 N, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 *
          H d4R (N / (k * k)) - Approx| +
        |Approx - (1 / (4 * π ^ 2)) * Real.log N ^ 4| := abs_sub_le _ _ _
    _ ≤ ((π ^ 2 / 6) * (C₄ + 1) * (1 + c₀) ^ 3 + L4 * c₀ ^ 3) * Real.log N ^ 3 +
        (1 + (1 / 3) * L1 + L2 * c₀ + (4 / 3) * L3 * c₀ ^ 2 + (2 / 3) * L4 * c₀ ^ 3) *
          Real.log N ^ 3 := add_le_add h_err1 h_err2
    _ = C * Real.log N ^ 3 := by simp only [C]; ring

end InghamR2
