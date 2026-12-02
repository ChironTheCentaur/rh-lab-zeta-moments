/-
Copyright 2025-2026 The Formal Conjectures Authors.
Copyright 2026 Skyler Niedzielski.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Challenge: Second and Fourth Moments of the Riemann Zeta Function on the Critical Line

Verbatim definition `moment` and statements `moment_isEquiv₁` (Hardy–Littlewood 1918) and
`moment_isEquiv₂` (Ingham 1926) from `google-deepmind/formal-conjectures`
(`FormalConjectures/Paper/RiemannZetaMoments.lean`).
-/

@[expose] public section

open Complex Filter Real
open scoped Asymptotics Nat

namespace RiemannZetaMoments

/-- The `k`-th moment `(1 / T) ∫_0^T ‖ζ(1/2 + it)‖^(2k) dt`. -/
noncomputable def moment (k : ℕ) (T : ℝ) : ℝ :=
  1/T * ∫ t in (0 : ℝ)..(T), ‖riemannZeta (1/2 + I * t)‖ ^ (2 * k)

/-- **Hardy–Littlewood (1918):** `(1 / T) ∫_0^T |ζ(1/2 + it)|² dt ~ log T`. -/
theorem moment_isEquiv₁ : moment 1 ~[atTop] fun T ↦ T.log := by
  sorry

/-- **Ingham (1926):** `(1 / T) ∫_0^T |ζ(1/2 + it)|⁴ dt ~ (1 / (2 π²)) (log T)⁴`. -/
theorem moment_isEquiv₂ : moment 2 ~[atTop] fun T ↦ (1 / (2 * π ^ 2)) * T.log ^ 4 := by
  sorry

end RiemannZetaMoments
