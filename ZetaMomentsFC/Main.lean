/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/zeta_moments_fc/ZetaMomentsFC/Main.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
The formal-conjectures definition `moment` and the statements of `moment_isEquiv₁` and `moment_isEquiv₂` in this
file are copied verbatim from google-deepmind/formal-conjectures, FormalConjectures/Paper/RiemannZetaMoments.lean at
commit ea8e3e19 (Copyright The Formal Conjectures Authors, Apache License, Version 2.0).
-/
module

public import LeanClassics.ZetaSecondMoment



/-!
# Hardy–Littlewood (1918) in formal-conjectures' wording

`RiemannZetaMoments.moment_isEquiv₁`: `(1/T) ∫_0^T |ζ(1/2 + it)|² dt ∼ log T` as `T → ∞`.

The definition `moment` and the statement of `moment_isEquiv₁` are copied verbatim from
google-deepmind/formal-conjectures, `FormalConjectures/Paper/RiemannZetaMoments.lean` (Apache-2.0, The Formal
Conjectures Authors), where the theorem is `category research solved` with proof `sorry`. formal-conjectures is on
another Lean toolchain and cannot be imported, so the definition is copied; `controls/zeta_moments_fc_fidelity.py`
checks the copy token for token against a pinned commit.

Proof. lean_classics' `ZetaSecondMoment.integral_norm_sq_zeta_half_isEquivalent` gives
`∫_0^T |ζ(1/2 + it)|² dt ∼ T log T` (unconditional; Euler–Maclaurin split plus the Montgomery–Vaughan mean value
theorem). Multiply both sides by `1/T` (`IsEquivalent.mul` with the reflexive `1/T ∼ 1/T`) and use
`(1/T)(T log T) = log T` for `T > 0`. The integrands agree because `I * t = t * I` and `2 * 1 = 2`.
-/

@[expose] public section

open Complex Filter Real
open scoped Asymptotics Nat

namespace RiemannZetaMoments

/-- The $k$th moment of the Riemann zeta function is the integral
$$
  \frac{1}{T}\int_0^T |\zeta(1/2 + it)|^{2k}dt.
$$
-/
noncomputable def moment (k : ℕ) (T : ℝ) : ℝ :=
  1/T * ∫ t in (0 : ℝ)..(T), ‖riemannZeta (1/2 + I * t)‖ ^ (2 * k)

/-- `moment 1 T` is `1/T` times lean_classics' integral (same integrand up to `I * t = t * I`). -/
lemma moment_one_eq (T : ℝ) :
    moment 1 T = 1 / T * ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2 := by
  simp only [moment, mul_one]
  congr 2
  funext t
  rw [mul_comm I]

/-- The asymptotic behaviour of the first moment of the Riemann zeta function was proved by
Hardy and Littlewood, where $c_1 = 1$ [Co26, §3.4.5]. -/
theorem moment_isEquiv₁ : moment 1 ~[atTop] fun T ↦ T.log := by
  have h := (Asymptotics.IsEquivalent.refl (u := fun T : ℝ => 1 / T) (l := atTop)).mul
    LeanClassics.ZetaSecondMoment.integral_norm_sq_zeta_half_isEquivalent
  have hl : (fun T : ℝ => 1 / T) * (fun T : ℝ => T * Real.log T) =ᶠ[atTop] fun T ↦ T.log := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simp only [Pi.mul_apply]
    field_simp
  have hm : (fun T : ℝ => 1 / T) * (fun T : ℝ => ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2) =
      moment 1 := by
    funext T
    rw [moment_one_eq]
    rfl
  rw [← hm]
  exact h.congr_right hl

end RiemannZetaMoments
