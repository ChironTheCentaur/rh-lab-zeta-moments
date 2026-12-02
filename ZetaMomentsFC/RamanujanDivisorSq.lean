/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/zeta_moments_fc/ZetaMomentsFC/RamanujanDivisorSq.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import ZetaMomentsFC.DivisorFourth



/-!
# Ramanujan (1916): `∑_{n ≤ N} d(n)² = (1/π²) N (log N)³ + O(N (log N)²)`

`sum_sigma_zero_sq_asymp`: there is `C` with, for every `N ≥ 1`,
`|∑_{1 ≤ n ≤ N} d(n)² − (1/π²) N (log N)³| ≤ C N (log N + 1)²`, where `d = σ₀` is the number of divisors.
`sum_sigma_zero_sq_isEquiv`: hence `∑_{n ≤ N} d(n)² ∼ (1/π²) N (log N)³`.

This is the summatory (unweighted) companion of Ingham's divisor input `InghamR2.divisorSqHarmonicAsymp`
(`∑ d(n)²/n ∼ (log N)⁴/(4π²)`), and it reuses that file's machinery: `d(n)² = (Q * d₄)(n)` with `Q(k²) = μ(k)`
(`InghamR2.ER_eq`), and the harmonic asymptotics of `d₁, d₂, d₃` (`InghamR2.H_zeta_mul_step`).

Proof. Write `S f M = ∑_{1 ≤ m ≤ M} f(m)`.
1. `S (ζ * f) N = ∑_{a ≤ N} f(a) ⌊N/a⌋`, so for `f ≥ 0`, `0 ≤ N · H f N − S (ζ * f) N ≤ S f N`
   (`S_zeta_mul_step`). Iterating from `S ζ M = M` gives `S d₄ M = M (log M)³/6 + O(M (log M + 1)²)`
   (`S_d4_asymp`, constant `11`).
2. `S (d²) N = ∑_{k ≤ N} μ(k) S d₄ ⌊N/k²⌋` (`S_ER_eq_sum_moebius`).
3. Each term is `μ(k) (N/k²)(log N − 2 log k)³/6` up to `(25/2)(N/k²)(log N + 1)² + (4/3) N (log k)³/k²`
   (`term_bound`; the floor costs `(log(N/k²))³ ≤ 6 N/k²`, from `x³/3! ≤ eˣ`).
4. Expanding the cube, `∑ μ(k)/k² = 6/π² + O(1/N)` (`SquarefreeCount.tail_le`) and the convergent series
   `∑ (log k)^m / k²` give the main term `(1/π²) N (log N)³` with error `O(N (log N + 1)²)`.
-/

@[expose] public section

open Real Finset ArithmeticFunction Filter
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius ArithmeticFunction.sigma Asymptotics

noncomputable section

namespace RamanujanSq

open InghamR2

/-- Summatory function `S f M = ∑_{1 ≤ m ≤ M} f(m)`. -/
def S (f : ℕ → ℝ) (M : ℕ) : ℝ :=
  ∑ m ∈ Ioc 0 M, f m

@[simp]
lemma S_zero (f : ℕ → ℝ) : S f 0 = 0 := by
  simp [S]

lemma S_mul (f g : ArithmeticFunction ℝ) (N : ℕ) :
    S (f * g : ArithmeticFunction ℝ) N = ∑ a ∈ Ioc 0 N, f a * S g (N / a) := by
  unfold S
  exact ArithmeticFunction.sum_Ioc_mul_eq_sum_sum f g N

lemma S_Z (M : ℕ) : S Z M = M := by
  unfold S
  rw [sum_congr rfl fun m hm => Z_apply_ne (mem_Ioc.mp hm).1.ne']
  simp

lemma Z_nonneg (n : ℕ) : 0 ≤ Z n := by
  simp [Z]
  split_ifs <;> norm_num

lemma mul_nonneg_af {f g : ArithmeticFunction ℝ} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (n : ℕ) :
    0 ≤ (f * g : ArithmeticFunction ℝ) n := by
  rw [mul_apply]
  exact sum_nonneg fun x _ => mul_nonneg (hf _) (hg _)

/-- `0 ≤ N/a − ⌊N/a⌋ ≤ 1`. -/
lemma div_sub_floor_bounds {N a : ℕ} (ha : 0 < a) :
    0 ≤ (N : ℝ) / a - ((N / a : ℕ) : ℝ) ∧ (N : ℝ) / a - ((N / a : ℕ) : ℝ) ≤ 1 := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hdm := Nat.div_add_mod N a
  have hr : N % a < a := Nat.mod_lt _ ha
  have hr' : ((N % a : ℕ) : ℝ) ≤ a := by exact_mod_cast hr.le
  have hNr : (N : ℝ) = a * ((N / a : ℕ) : ℝ) + ((N % a : ℕ) : ℝ) := by exact_mod_cast hdm.symm
  rw [hNr, add_div, mul_div_cancel_left₀ _ ha0.ne']
  have h1 : ((N % a : ℕ) : ℝ) / a ≤ 1 := (div_le_one ha0).mpr hr'
  have h0 : 0 ≤ ((N % a : ℕ) : ℝ) / a := by positivity
  constructor <;> linarith

/-- **Step 1.** From the harmonic asymptotic of `f ≥ 0` and an upper bound for `S f`, the summatory asymptotic
of `ζ * f`. -/
lemma S_zeta_mul_step (f : ArithmeticFunction ℝ) (hf0 : ∀ n, 0 ≤ f n) (j : ℕ) (c C B : ℝ)
    (hH : ∀ M : ℕ, 1 ≤ M → |H f M - c * Real.log M ^ (j + 1)| ≤ C * (Real.log M + 1) ^ j)
    (hS : ∀ M : ℕ, 1 ≤ M → S f M ≤ B * M * (Real.log M + 1) ^ j) :
    ∀ N : ℕ, 1 ≤ N →
      |S (Z * f : ArithmeticFunction ℝ) N - c * N * Real.log N ^ (j + 1)| ≤
        (C + B) * N * (Real.log N + 1) ^ j := by
  intro N hN
  have h1 : S (Z * f : ArithmeticFunction ℝ) N = ∑ a ∈ Ioc 0 N, f a * ((N / a : ℕ) : ℝ) := by
    rw [mul_comm, S_mul]
    exact sum_congr rfl fun a _ => by rw [S_Z]
  have h2 : (N : ℝ) * H f N = ∑ a ∈ Ioc 0 N, f a * ((N : ℝ) / a) := by
    unfold H
    rw [mul_sum]
    exact sum_congr rfl fun a _ => by ring
  have hdiff : (N : ℝ) * H f N - S (Z * f : ArithmeticFunction ℝ) N =
      ∑ a ∈ Ioc 0 N, f a * ((N : ℝ) / a - ((N / a : ℕ) : ℝ)) := by
    rw [h1, h2, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by ring
  have hlo : 0 ≤ (N : ℝ) * H f N - S (Z * f : ArithmeticFunction ℝ) N := by
    rw [hdiff]
    exact sum_nonneg fun a ha => mul_nonneg (hf0 a) (div_sub_floor_bounds (mem_Ioc.mp ha).1).1
  have hhi : (N : ℝ) * H f N - S (Z * f : ArithmeticFunction ℝ) N ≤ S f N := by
    rw [hdiff]
    unfold S
    exact sum_le_sum fun a ha =>
      mul_le_of_le_one_right (hf0 a) (div_sub_floor_bounds (mem_Ioc.mp ha).1).2
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hHN := hH N hN
  have hSN := hS N hN
  have hmain : |(N : ℝ) * H f N - c * N * Real.log N ^ (j + 1)| ≤ C * N * (Real.log N + 1) ^ j := by
    have heq : (N : ℝ) * H f N - c * N * Real.log N ^ (j + 1) =
        N * (H f N - c * Real.log N ^ (j + 1)) := by ring
    rw [heq, abs_mul, abs_of_nonneg hNr]
    calc (N : ℝ) * |H f N - c * Real.log N ^ (j + 1)| ≤ N * (C * (Real.log N + 1) ^ j) :=
          mul_le_mul_of_nonneg_left hHN hNr
      _ = C * N * (Real.log N + 1) ^ j := by ring
  have hsplit : S (Z * f : ArithmeticFunction ℝ) N - c * N * Real.log N ^ (j + 1) =
      ((N : ℝ) * H f N - c * N * Real.log N ^ (j + 1)) -
        ((N : ℝ) * H f N - S (Z * f : ArithmeticFunction ℝ) N) := by ring
  rw [hsplit]
  calc |((N : ℝ) * H f N - c * N * Real.log N ^ (j + 1)) -
        ((N : ℝ) * H f N - S (Z * f : ArithmeticFunction ℝ) N)|
      ≤ |(N : ℝ) * H f N - c * N * Real.log N ^ (j + 1)| +
          |(N : ℝ) * H f N - S (Z * f : ArithmeticFunction ℝ) N| := abs_sub _ _
    _ ≤ C * N * (Real.log N + 1) ^ j + B * N * (Real.log N + 1) ^ j := by
        rw [abs_of_nonneg hlo]
        exact add_le_add hmain (hhi.trans hSN)
    _ = (C + B) * N * (Real.log N + 1) ^ j := by ring

/-- The summatory asymptotic gives an upper bound of the next shape. -/
lemma S_upper_of_asymp {g : ℕ → ℝ} {j : ℕ} {c K : ℝ} (hc : 0 ≤ c)
    (h : ∀ N : ℕ, 1 ≤ N → |g N - c * N * Real.log N ^ (j + 1)| ≤ K * N * (Real.log N + 1) ^ j) :
    ∀ N : ℕ, 1 ≤ N → g N ≤ (c + K) * N * (Real.log N + 1) ^ (j + 1) := by
  intro N hN
  have hl0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hK : 0 ≤ K := by
    have := (abs_nonneg _).trans (h N hN)
    have hp : 0 < (N : ℝ) * (Real.log N + 1) ^ j := by
      have : (0 : ℝ) < N := by exact_mod_cast hN
      positivity
    nlinarith
  have h1 := (le_abs_self _).trans (h N hN)
  have hp1 : Real.log N ^ (j + 1) ≤ (Real.log N + 1) ^ (j + 1) :=
    pow_le_pow_left₀ hl0 (by linarith) _
  have hp2 : (Real.log N + 1) ^ j ≤ (Real.log N + 1) ^ (j + 1) :=
    pow_le_pow_right₀ (by linarith) (Nat.le_succ j)
  have e1 : c * N * Real.log N ^ (j + 1) ≤ c * N * (Real.log N + 1) ^ (j + 1) := by gcongr
  have e2 : K * N * (Real.log N + 1) ^ j ≤ K * N * (Real.log N + 1) ^ (j + 1) := by gcongr
  nlinarith

/-- **`∑_{m ≤ M} d₄(m) = M (log M)³ / 6 + O(M (log M + 1)²)`**, constant `11`. -/
lemma S_d4_asymp :
    ∀ M : ℕ, 1 ≤ M → |S d4R M - (1 / 6 : ℝ) * M * Real.log M ^ 3| ≤ 11 * M * (Real.log M + 1) ^ 2 := by
  -- harmonic asymptotics of `d₁ = ζ`, `d₂`, `d₃` (as in `InghamR2.H_d4_asymp`)
  have h1 : ∀ M : ℕ, 1 ≤ M → |H Z M - (1 : ℝ) * Real.log M ^ (0 + 1)| ≤ (1 : ℝ) * (Real.log M + 1) ^ 0 := by
    intro M hM
    obtain ⟨hlo, hhi⟩ := H_Z_bounds hM
    simp only [zero_add, pow_one, pow_zero, one_mul]
    rw [abs_le]
    constructor <;> linarith only [hlo, hhi]
  have h2 : ∀ M : ℕ, 1 ≤ M →
      |H (Z * Z : ArithmeticFunction ℝ) M - (1 / 2 : ℝ) * Real.log M ^ (1 + 1)| ≤
        (3 : ℝ) * (Real.log M + 1) ^ 1 := by
    intro M hM
    have h := H_zeta_mul_step Z 0 1 1 (by norm_num) (by norm_num) (by simpa using h1) M hM
    norm_num at h ⊢
    exact h
  have h3 : ∀ M : ℕ, 1 ≤ M →
      |H (Z * (Z * Z) : ArithmeticFunction ℝ) M - (1 / 6 : ℝ) * Real.log M ^ (2 + 1)| ≤
        (9 / 2 : ℝ) * (Real.log M + 1) ^ 2 := by
    intro M hM
    have h := H_zeta_mul_step (Z * Z) 1 (1 / 2) 3 (by norm_num) (by norm_num) h2 M hM
    norm_num at h ⊢
    exact h
  -- summatory chain
  have hZ0 : ∀ n, 0 ≤ Z n := Z_nonneg
  have hZZ0 : ∀ n, 0 ≤ (Z * Z : ArithmeticFunction ℝ) n := mul_nonneg_af hZ0 hZ0
  have hZZZ0 : ∀ n, 0 ≤ (Z * (Z * Z) : ArithmeticFunction ℝ) n := mul_nonneg_af hZ0 hZZ0
  have s1 : ∀ M : ℕ, 1 ≤ M → S Z M ≤ 1 * M * (Real.log M + 1) ^ 0 := by
    intro M _; rw [S_Z]; simp
  have s2 := S_zeta_mul_step Z hZ0 0 1 1 1 h1 s1
  have s2u := S_upper_of_asymp (by norm_num) s2
  have s3 := S_zeta_mul_step (Z * Z) hZZ0 1 (1 / 2) 3 (1 + (1 + 1)) h2 s2u
  have s3u := S_upper_of_asymp (by norm_num) s3
  have s4 := S_zeta_mul_step (Z * (Z * Z)) hZZZ0 2 (1 / 6) (9 / 2) (1 / 2 + (3 + (1 + (1 + 1)))) h3 s3u
  intro M hM
  have h := s4 M hM
  change |S (Z * (Z * (Z * Z)) : ArithmeticFunction ℝ) M - (1 / 6 : ℝ) * M * Real.log M ^ 3| ≤ _
  norm_num at h ⊢
  exact h

/-! ### `S (d²) N = ∑_{k ≤ N} μ(k) S d₄ ⌊N/k²⌋` -/

lemma S_ER_eq_sum_moebius (N : ℕ) :
    S ER N = ∑ k ∈ Ioc 0 N, (ArithmeticFunction.moebius k : ℝ) * S d4R (N / (k * k)) := by
  rw [ER_eq, S_mul]
  set S_sq := (Ioc 0 N).filter (fun k => k * k ≤ N)
  have hsub : S_sq.image (fun k => k * k) ⊆ Ioc 0 N := by
    intro d hd
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hd
    obtain ⟨hkI, hkkN⟩ := mem_filter.mp hk
    have hk0 : 0 < k := (mem_Ioc.mp hkI).1
    exact mem_Ioc.mpr ⟨Nat.mul_pos hk0 hk0, hkkN⟩
  have hzero : ∀ d ∈ Ioc 0 N, d ∉ S_sq.image (fun k => k * k) → QR d * S d4R (N / d) = 0 := by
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
  have hcongr : ∑ k ∈ S_sq, QR (k * k) * S d4R (N / (k * k)) =
      ∑ k ∈ S_sq, (ArithmeticFunction.moebius k : ℝ) * S d4R (N / (k * k)) := by
    refine sum_congr rfl fun k hk => ?_
    have hk0 : k ≠ 0 := (mem_Ioc.mp (mem_filter.mp hk).1).1.ne'
    have hQ : QR (k * k) = (ArithmeticFunction.moebius k : ℝ) := by
      simp [QR, LeanClassics.SquarefreeLSeries.Q_sq hk0]
    rw [hQ]
  rw [hcongr]
  refine sum_subset (filter_subset _ _) fun k hk hnk => ?_
  have hlt : N < k * k := by
    simp only [S_sq, mem_filter, hk, true_and, not_le] at hnk
    exact hnk
  rw [Nat.div_eq_of_lt hlt, S_zero, mul_zero]

/-! ### One term -/

/-- `(log y)³ ≤ 6 y` for `y ≥ 1`, from `x³/3! ≤ eˣ`. -/
lemma log_cube_le {y : ℝ} (hy : 1 ≤ y) : Real.log y ^ 3 ≤ 6 * y := by
  have hl0 : 0 ≤ Real.log y := Real.log_nonneg hy
  have h := Real.pow_div_factorial_le_exp _ hl0 3
  rw [Real.exp_log (by linarith)] at h
  norm_num [Nat.factorial] at h
  linarith

lemma term_bound {N k : ℕ} (hN : 1 ≤ N) (hk : k ∈ Ioc 0 N) :
    |S d4R (N / (k * k)) - (N : ℝ) / (k : ℝ) ^ 2 * (1 / 6) * (Real.log N - 2 * Real.log k) ^ 3| ≤
      (25 / 2) * ((N : ℝ) / (k : ℝ) ^ 2) * (Real.log N + 1) ^ 2 +
        (4 / 3) * N * Real.log k ^ 3 / (k : ℝ) ^ 2 := by
  have hk0 : 0 < k := (mem_Ioc.mp hk).1
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlk0 : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk0)
  have hlN0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  set y : ℝ := (N : ℝ) / (k : ℝ) ^ 2 with hy
  have hy0 : 0 ≤ y := by positivity
  have hT2 : 0 ≤ (4 / 3) * N * Real.log k ^ 3 / (k : ℝ) ^ 2 := by positivity
  have hkk2 : ((k * k : ℕ) : ℝ) = (k : ℝ) ^ 2 := by push_cast; ring
  by_cases hkk : k * k ≤ N
  · have hd : k * k ∈ Ioc 0 N := mem_Ioc.mpr ⟨Nat.mul_pos hk0 hk0, hkk⟩
    obtain ⟨hu0, huv, hvu1, hvN⟩ := log_nat_div_bounds hd
    set M : ℕ := N / (k * k) with hM
    set u : ℝ := Real.log (M : ℝ) with hu
    set v : ℝ := Real.log ((N : ℝ) / ((k * k : ℕ) : ℝ)) with hv
    have hv_eq : v = Real.log N - 2 * Real.log k := by
      rw [hv, Real.log_div hNr.ne' (by positivity), Nat.cast_mul, Real.log_mul hkr.ne' hkr.ne']
      ring
    have hyv : (N : ℝ) / ((k * k : ℕ) : ℝ) = y := by rw [hkk2]
    have hM1 : 1 ≤ M := (Nat.one_le_div_iff (Nat.mul_pos hk0 hk0)).mpr hkk
    obtain ⟨hfl0, hfl1⟩ := div_sub_floor_bounds (N := N) (Nat.mul_pos hk0 hk0)
    rw [hyv] at hfl0 hfl1
    have hMy : (M : ℝ) ≤ y := by linarith
    have hy1 : 1 ≤ y := le_trans (by exact_mod_cast hM1) hMy
    have hv0 : 0 ≤ v := hu0.trans huv
    have hB : v ≤ Real.log N + 1 := by linarith
    -- (a) `S d₄ M` against `M u³ / 6`
    have ha := S_d4_asymp M hM1
    have hu1 : (u + 1) ^ 2 ≤ (Real.log N + 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have ha' : |S d4R M - (1 / 6 : ℝ) * M * u ^ 3| ≤ 11 * y * (Real.log N + 1) ^ 2 := by
      refine ha.trans ?_
      have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      calc 11 * (M : ℝ) * (u + 1) ^ 2 ≤ 11 * y * (u + 1) ^ 2 := by gcongr
        _ ≤ 11 * y * (Real.log N + 1) ^ 2 := by gcongr
    -- (b) `M u³` against `y v³`
    have hcube : v ^ 3 - u ^ 3 ≤ 3 * (Real.log N + 1) ^ 2 := by
      have hp := pow_succ_sub_pow_succ_le hu0 huv hB 2
      have h3 : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
      rw [h3] at hp
      calc v ^ 3 - u ^ 3 ≤ 3 * (Real.log N + 1) ^ 2 * (v - u) := hp
        _ ≤ 3 * (Real.log N + 1) ^ 2 * 1 := by gcongr
        _ = 3 * (Real.log N + 1) ^ 2 := mul_one _
    have hvy : v ^ 3 ≤ 6 * y := by
      have h := log_cube_le hy1
      rw [← hyv] at h
      calc v ^ 3 = Real.log ((N : ℝ) / ((k * k : ℕ) : ℝ)) ^ 3 := by rw [hv]
        _ ≤ 6 * ((N : ℝ) / ((k * k : ℕ) : ℝ)) := h
        _ = 6 * y := by rw [hyv]
    have hb : |(1 / 6 : ℝ) * M * u ^ 3 - y * (1 / 6) * v ^ 3| ≤ (3 / 2) * y * (Real.log N + 1) ^ 2 := by
      have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      have hu3 : u ^ 3 ≤ v ^ 3 := pow_le_pow_left₀ hu0 huv 3
      have hnn : 0 ≤ y * v ^ 3 - M * u ^ 3 := by
        have : (M : ℝ) * u ^ 3 ≤ y * v ^ 3 :=
          mul_le_mul hMy hu3 (by positivity) hy0
        linarith
      have heq : (1 / 6 : ℝ) * M * u ^ 3 - y * (1 / 6) * v ^ 3 = -((1 / 6) * (y * v ^ 3 - M * u ^ 3)) := by
        ring
      rw [heq, abs_neg, abs_of_nonneg (by positivity)]
      have hsplit : y * v ^ 3 - M * u ^ 3 = (y - M) * v ^ 3 + M * (v ^ 3 - u ^ 3) := by ring
      have hL1 : 1 ≤ (Real.log N + 1) ^ 2 := one_le_pow₀ (by linarith)
      have e1 : (y - M) * v ^ 3 ≤ 6 * y := by
        have : (y - M) * v ^ 3 ≤ 1 * v ^ 3 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
        linarith
      have e2 : (M : ℝ) * (v ^ 3 - u ^ 3) ≤ y * (3 * (Real.log N + 1) ^ 2) :=
        mul_le_mul hMy hcube (by linarith) hy0
      have e3 : 6 * y ≤ 6 * y * (Real.log N + 1) ^ 2 := by nlinarith
      rw [hsplit]
      nlinarith
    rw [← hv_eq]
    calc |S d4R M - y * (1 / 6) * v ^ 3|
        ≤ |S d4R M - (1 / 6 : ℝ) * M * u ^ 3| + |(1 / 6 : ℝ) * M * u ^ 3 - y * (1 / 6) * v ^ 3| :=
          abs_sub_le _ _ _
      _ ≤ 11 * y * (Real.log N + 1) ^ 2 + (3 / 2) * y * (Real.log N + 1) ^ 2 := add_le_add ha' hb
      _ = (25 / 2) * y * (Real.log N + 1) ^ 2 := by ring
      _ ≤ (25 / 2) * y * (Real.log N + 1) ^ 2 + (4 / 3) * N * Real.log k ^ 3 / (k : ℝ) ^ 2 := by
          linarith
  · replace hkk := not_le.mp hkk
    rw [Nat.div_eq_of_lt hkk, S_zero, zero_sub, abs_neg]
    have hlt : Real.log N ≤ 2 * Real.log k := by
      have h1 : (N : ℝ) ≤ (k : ℝ) ^ 2 := by rw [sq]; exact_mod_cast hkk.le
      have h2 := Real.log_le_log hNr h1
      rw [Real.log_pow] at h2
      push_cast at h2
      linarith only [h2]
    set w : ℝ := 2 * Real.log k - Real.log N with hw
    have hw0 : 0 ≤ w := by rw [hw]; linarith
    have hw1 : w ≤ 2 * Real.log k := by rw [hw]; linarith
    have hneg : (Real.log N - 2 * Real.log k) ^ 3 = -(w ^ 3) := by rw [hw]; ring
    rw [hneg]
    have hw3 : w ^ 3 ≤ 8 * Real.log k ^ 3 := by
      have := pow_le_pow_left₀ hw0 hw1 3
      nlinarith
    have habs : |y * (1 / 6) * -w ^ 3| = y * (1 / 6) * w ^ 3 := by
      rw [abs_of_nonpos (by
        have : 0 ≤ y * (1 / 6) * w ^ 3 := by positivity
        linarith)]
      ring
    rw [habs]
    have hT1 : 0 ≤ (25 / 2) * y * (Real.log N + 1) ^ 2 := by positivity
    have hyeq : (4 / 3) * N * Real.log k ^ 3 / (k : ℝ) ^ 2 = y * (1 / 6) * (8 * Real.log k ^ 3) := by
      rw [hy]; field_simp; ring
    have : y * (1 / 6) * w ^ 3 ≤ y * (1 / 6) * (8 * Real.log k ^ 3) := by gcongr
    linarith

/-! ### Main theorem -/

/-- **Ramanujan (1916).** `∑_{1 ≤ n ≤ N} d(n)² = (1/π²) N (log N)³ + O(N (log N + 1)²)` for `N ≥ 1`. -/
theorem sum_sigma_zero_sq_asymp :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      |(∑ n ∈ Icc 1 N, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2) -
        (1 / π ^ 2) * N * Real.log N ^ 3| ≤ C * N * (Real.log N + 1) ^ 2 := by
  set L : ℕ → ℝ := fun m => ∑' d : ℕ, Real.log d ^ m / (d : ℝ) ^ 2 with hLdef
  have hL_nn : ∀ m : ℕ, 0 ≤ L m := fun m =>
    tsum_nonneg fun d => by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · exact div_nonneg (pow_nonneg (Real.log_nonneg (by exact_mod_cast hd)) m) (by positivity)
  set C : ℝ := (25 / 2) * (π ^ 2 / 6) + (4 / 3) * L 3 + 1 + L 1 + 2 * L 2 + (4 / 3) * L 3 with hC
  refine ⟨C, by positivity, fun N hN => ?_⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlN0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  set ℓ := Real.log N with hℓ
  have hP1 : 1 ≤ (ℓ + 1) ^ 2 := one_le_pow₀ (by linarith)
  have hsum_eq : (∑ n ∈ Icc 1 N, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2) = S ER N := by
    have hI : Icc 1 N = Ioc 0 N := by ext n; simp only [mem_Icc, mem_Ioc]; omega
    rw [hI, S]
    refine sum_congr rfl fun n _ => ?_
    simp only [ER, natCoe_apply]
    change _ = ((ArithmeticFunction.sigma 0 n ^ 2 : ℕ) : ℝ)
    push_cast
    rfl
  rw [hsum_eq, S_ER_eq_sum_moebius]
  have hμ : ∀ k : ℕ, |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := fun k => by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hZs : ∑ k ∈ Ioc 0 N, 1 / (k : ℝ) ^ 2 ≤ π ^ 2 / 6 := by
    have hs : Summable fun k : ℕ => 1 / (k : ℝ) ^ 2 := by
      simpa using Real.summable_one_div_nat_pow.mpr one_lt_two
    rw [← hasSum_zeta_two.tsum_eq]
    exact hs.sum_le_tsum _ fun k _ => by positivity
  have hLs : ∀ m : ℕ, ∑ k ∈ Ioc 0 N, Real.log k ^ m / (k : ℝ) ^ 2 ≤ L m := fun m =>
    (summable_log_pow_div_sq m).sum_le_tsum _ fun k _ => by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · exact div_nonneg (pow_nonneg (Real.log_nonneg (by exact_mod_cast hk)) m) (by positivity)
  set Approx : ℝ := ∑ k ∈ Ioc 0 N,
    (ArithmeticFunction.moebius k : ℝ) * ((N : ℝ) / (k : ℝ) ^ 2 * (1 / 6) * (ℓ - 2 * Real.log k) ^ 3)
    with hApprox
  -- error 1: replace `S d₄ ⌊N/k²⌋` by the smooth main term
  have h_err1 : |∑ k ∈ Ioc 0 N, (ArithmeticFunction.moebius k : ℝ) * S d4R (N / (k * k)) - Approx| ≤
      ((25 / 2) * (π ^ 2 / 6) + (4 / 3) * L 3) * N * (ℓ + 1) ^ 2 := by
    rw [hApprox, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hb : ∀ k ∈ Ioc 0 N,
        |(ArithmeticFunction.moebius k : ℝ) * S d4R (N / (k * k)) -
          (ArithmeticFunction.moebius k : ℝ) * ((N : ℝ) / (k : ℝ) ^ 2 * (1 / 6) * (ℓ - 2 * Real.log k) ^ 3)| ≤
        (25 / 2) * (N * (ℓ + 1) ^ 2) * (1 / (k : ℝ) ^ 2) +
          (4 / 3) * N * (Real.log k ^ 3 / (k : ℝ) ^ 2) := by
      intro k hk
      rw [← mul_sub, abs_mul]
      have ht := term_bound hN hk
      have hnn : 0 ≤ |S d4R (N / (k * k)) - (N : ℝ) / (k : ℝ) ^ 2 * (1 / 6) * (ℓ - 2 * Real.log k) ^ 3| :=
        abs_nonneg _
      calc |(ArithmeticFunction.moebius k : ℝ)| *
            |S d4R (N / (k * k)) - (N : ℝ) / (k : ℝ) ^ 2 * (1 / 6) * (ℓ - 2 * Real.log k) ^ 3|
          ≤ 1 * |S d4R (N / (k * k)) - (N : ℝ) / (k : ℝ) ^ 2 * (1 / 6) * (ℓ - 2 * Real.log k) ^ 3| :=
            mul_le_mul_of_nonneg_right (hμ k) hnn
        _ ≤ (25 / 2) * ((N : ℝ) / (k : ℝ) ^ 2) * (ℓ + 1) ^ 2 +
              (4 / 3) * N * Real.log k ^ 3 / (k : ℝ) ^ 2 := by rw [one_mul]; exact ht
        _ = _ := by ring
    refine (sum_le_sum hb).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have e1 : (25 / 2) * (N * (ℓ + 1) ^ 2) * ∑ k ∈ Ioc 0 N, 1 / (k : ℝ) ^ 2 ≤
        (25 / 2) * (N * (ℓ + 1) ^ 2) * (π ^ 2 / 6) := by gcongr
    have e2 : (4 / 3) * (N : ℝ) * ∑ k ∈ Ioc 0 N, Real.log k ^ 3 / (k : ℝ) ^ 2 ≤ (4 / 3) * N * L 3 := by
      gcongr; exact hLs 3
    have e3 : (4 / 3) * (N : ℝ) * L 3 ≤ (4 / 3) * N * L 3 * (ℓ + 1) ^ 2 := by
      have : 0 ≤ (4 / 3) * (N : ℝ) * L 3 := by have := hL_nn 3; positivity
      nlinarith
    nlinarith
  -- error 2: expand the cube
  set S0 : ℝ := ∑ k ∈ Ioc 0 N, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 with hS0
  set Sm : ℕ → ℝ := fun m =>
    ∑ k ∈ Ioc 0 N, (ArithmeticFunction.moebius k : ℝ) * Real.log k ^ m / (k : ℝ) ^ 2 with hSm
  have hSm_le : ∀ m : ℕ, |Sm m| ≤ L m := by
    intro m
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k hk => ?_).trans (hLs m))
    have hlk : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (mem_Ioc.mp hk).1)
    rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg hlk m), abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2)]
    calc |(ArithmeticFunction.moebius k : ℝ)| * Real.log k ^ m / (k : ℝ) ^ 2
        ≤ 1 * Real.log k ^ m / (k : ℝ) ^ 2 := by gcongr; exact hμ k
      _ = Real.log k ^ m / (k : ℝ) ^ 2 := by rw [one_mul]
  have hApprox_expand : Approx =
      (N : ℝ) / 6 * (ℓ ^ 3 * S0 - 6 * ℓ ^ 2 * Sm 1 + 12 * ℓ * Sm 2 - 8 * Sm 3) := by
    rw [hApprox, hS0, hSm]
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (mem_Ioc.mp hk).1.ne'
    field_simp
    ring
  have h_tail0 : |(N : ℝ) / 6 * (ℓ ^ 3 * S0) - (1 / π ^ 2) * N * ℓ ^ 3| ≤ N * (ℓ + 1) ^ 2 := by
    have heq : (N : ℝ) / 6 * (ℓ ^ 3 * S0) - (1 / π ^ 2) * N * ℓ ^ 3 =
        -((N : ℝ) / 6 * ℓ ^ 3 * (6 / π ^ 2 - S0)) := by
      field_simp; ring
    rw [heq, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) / 6 * ℓ ^ 3)]
    have hT := LeanClassics.SquarefreeCount.tail_le hN
    have hlN_N : ℓ ≤ N := (Real.log_le_sub_one_of_pos hNr).trans (by linarith only [hNr])
    calc (N : ℝ) / 6 * ℓ ^ 3 * |6 / π ^ 2 - S0| ≤ (N : ℝ) / 6 * ℓ ^ 3 * (1 / N) :=
          mul_le_mul_of_nonneg_left hT (by positivity)
      _ = ℓ ^ 3 / 6 := by field_simp
      _ ≤ N * (ℓ + 1) ^ 2 := by
          have h1 : ℓ ^ 2 ≤ (ℓ + 1) ^ 2 := pow_le_pow_left₀ hlN0 (by linarith) 2
          have h2 : ℓ ^ 3 = ℓ * ℓ ^ 2 := by ring
          rw [h2]
          have : ℓ * ℓ ^ 2 ≤ N * (ℓ + 1) ^ 2 := mul_le_mul hlN_N h1 (by positivity) hNr.le
          linarith [(by positivity : (0 : ℝ) ≤ ℓ * ℓ ^ 2)]
  have h_rest : |(N : ℝ) / 6 * (-6 * ℓ ^ 2 * Sm 1 + 12 * ℓ * Sm 2 - 8 * Sm 3)| ≤
      (L 1 + 2 * L 2 + (4 / 3) * L 3) * N * (ℓ + 1) ^ 2 := by
    have hq : (N : ℝ) / 6 * (-6 * ℓ ^ 2 * Sm 1 + 12 * ℓ * Sm 2 - 8 * Sm 3) =
        N * (-(ℓ ^ 2 * Sm 1) + 2 * ℓ * Sm 2 - (4 / 3) * Sm 3) := by ring
    rw [hq, abs_mul, abs_of_nonneg hNr.le]
    have hℓ2 : ℓ ^ 2 ≤ (ℓ + 1) ^ 2 := pow_le_pow_left₀ hlN0 (by linarith) 2
    have hℓ1 : 2 * ℓ ≤ 2 * (ℓ + 1) ^ 2 := by nlinarith
    have hb : |-(ℓ ^ 2 * Sm 1) + 2 * ℓ * Sm 2 - (4 / 3) * Sm 3| ≤
        (L 1 + 2 * L 2 + (4 / 3) * L 3) * (ℓ + 1) ^ 2 := by
      have a1 : |ℓ ^ 2 * Sm 1| ≤ (ℓ + 1) ^ 2 * L 1 := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul hℓ2 (hSm_le 1) (abs_nonneg _) (by positivity)
      have a2 : |2 * ℓ * Sm 2| ≤ 2 * (ℓ + 1) ^ 2 * L 2 := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul hℓ1 (hSm_le 2) (abs_nonneg _) (by positivity)
      have a3 : |(4 / 3) * Sm 3| ≤ (4 / 3) * L 3 * (ℓ + 1) ^ 2 := by
        rw [abs_mul, abs_of_nonneg (by norm_num)]
        have := hSm_le 3
        have h3 : 0 ≤ L 3 := hL_nn 3
        nlinarith
      calc |-(ℓ ^ 2 * Sm 1) + 2 * ℓ * Sm 2 - (4 / 3) * Sm 3|
          ≤ |ℓ ^ 2 * Sm 1| + |2 * ℓ * Sm 2| + |(4 / 3) * Sm 3| := by
            have t1 := abs_sub (-(ℓ ^ 2 * Sm 1) + 2 * ℓ * Sm 2) ((4 / 3) * Sm 3)
            have t2 := abs_add_le (-(ℓ ^ 2 * Sm 1)) (2 * ℓ * Sm 2)
            rw [abs_neg] at t2
            linarith
        _ ≤ (ℓ + 1) ^ 2 * L 1 + 2 * (ℓ + 1) ^ 2 * L 2 + (4 / 3) * L 3 * (ℓ + 1) ^ 2 := by
            linarith
        _ = (L 1 + 2 * L 2 + (4 / 3) * L 3) * (ℓ + 1) ^ 2 := by ring
    calc (N : ℝ) * |-(ℓ ^ 2 * Sm 1) + 2 * ℓ * Sm 2 - (4 / 3) * Sm 3|
        ≤ N * ((L 1 + 2 * L 2 + (4 / 3) * L 3) * (ℓ + 1) ^ 2) := mul_le_mul_of_nonneg_left hb hNr.le
      _ = _ := by ring
  have h_err2 : |Approx - (1 / π ^ 2) * N * ℓ ^ 3| ≤ (1 + L 1 + 2 * L 2 + (4 / 3) * L 3) * N * (ℓ + 1) ^ 2 := by
    have hsplit : Approx - (1 / π ^ 2) * N * ℓ ^ 3 =
        ((N : ℝ) / 6 * (ℓ ^ 3 * S0) - (1 / π ^ 2) * N * ℓ ^ 3) +
          (N : ℝ) / 6 * (-6 * ℓ ^ 2 * Sm 1 + 12 * ℓ * Sm 2 - 8 * Sm 3) := by
      rw [hApprox_expand]; ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have := add_le_add h_tail0 h_rest
    linarith
  calc |∑ k ∈ Ioc 0 N, (ArithmeticFunction.moebius k : ℝ) * S d4R (N / (k * k)) - (1 / π ^ 2) * N * ℓ ^ 3|
      ≤ |∑ k ∈ Ioc 0 N, (ArithmeticFunction.moebius k : ℝ) * S d4R (N / (k * k)) - Approx| +
          |Approx - (1 / π ^ 2) * N * ℓ ^ 3| := abs_sub_le _ _ _
    _ ≤ ((25 / 2) * (π ^ 2 / 6) + (4 / 3) * L 3) * N * (ℓ + 1) ^ 2 +
          (1 + L 1 + 2 * L 2 + (4 / 3) * L 3) * N * (ℓ + 1) ^ 2 := add_le_add h_err1 h_err2
    _ = C * N * (ℓ + 1) ^ 2 := by rw [hC]; ring

/-- **Ramanujan (1916), asymptotic form**: `∑_{1 ≤ n ≤ N} d(n)² ∼ (1/π²) N (log N)³` as `N → ∞`. -/
theorem sum_sigma_zero_sq_isEquiv :
    (fun N : ℕ => ∑ n ∈ Icc 1 N, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2) ~[atTop]
      fun N : ℕ => (1 / π ^ 2) * N * Real.log N ^ 3 := by
  obtain ⟨C, hC0, hC⟩ := sum_sigma_zero_sq_asymp
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hO : (fun N : ℕ => (∑ n ∈ Icc 1 N, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2) -
      (1 / π ^ 2) * N * Real.log N ^ 3) =O[atTop] fun N : ℕ => (N : ℝ) * Real.log N ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (4 * C) ?_
    filter_upwards [eventually_ge_atTop 3, hlog.eventually_ge_atTop 1] with N hN hL1
    have hN1 : 1 ≤ N := by omega
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ (N : ℝ) * Real.log N ^ 2)]
    have hsq : (Real.log N + 1) ^ 2 ≤ 4 * Real.log N ^ 2 := by nlinarith
    calc _ ≤ C * N * (Real.log N + 1) ^ 2 := hC N hN1
      _ ≤ C * N * (4 * Real.log N ^ 2) := by gcongr
      _ = 4 * C * (N * Real.log N ^ 2) := by ring
  have ho : (fun N : ℕ => (N : ℝ) * Real.log N ^ 2) =o[atTop]
      fun N : ℕ => (1 / π ^ 2) * N * Real.log N ^ 3 := by
    have h := (Asymptotics.isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (by norm_num : 2 < 3)).comp_tendsto hlog
    have h2 := (Asymptotics.isBigO_refl (fun N : ℕ => (N : ℝ)) atTop).mul_isLittleO h
    have h3 := h2.const_mul_right (c := 1 / π ^ 2) (by positivity)
    refine h3.congr_right fun N => ?_
    simp only [Function.comp_apply]
    ring
  exact hO.trans_isLittleO ho

end RamanujanSq
