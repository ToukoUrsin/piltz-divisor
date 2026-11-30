/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Piltz.Interfaces

/-!
# Interface statements for the sharpened (Littlewood) form

Under RH, Littlewood's bound `ζ(1/2+it) ≪ exp(C log t / log log t)` gives
`Δ_k(x) ≪ x^(1/2) exp(C_k log x / log log x)`, by the same argument as for `x^(1/2+ε)`.
Nothing is proved in this file.
-/

namespace Piltz.Iface

open Complex

/-- Littlewood's bound on the critical line: `|ζ(1/2+it)| ≤ exp(C log|t| / log log|t|)` for `|t| ≥ 3`. -/
def LittlewoodBound : Prop :=
  ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
    ‖riemannZeta (1 / 2 + t * I)‖ ≤ Real.exp (C * Real.log |t| / Real.log (Real.log |t|))

/-- (LW1) RH implies Littlewood's bound. -/
def LittlewoodOfRH : Prop := RiemannHypothesis → LittlewoodBound

/-- (LW2) Littlewood's bound implies the Lindelöf hypothesis. -/
def LindelofOfLittlewood : Prop := LittlewoodBound → LindelofHypothesis

/-- (LW3) Littlewood's bound gives `Δ_k(x) ≪ x^(1/2) exp(C log x / log log x)`. -/
def PiltzOfLittlewood : Prop := LittlewoodBound → ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, ∀ x : ℝ, 3 ≤ x →
  |Delta k x| ≤ x ^ (1 / 2 : ℝ) * Real.exp (C * Real.log x / Real.log (Real.log x))

end Piltz.Iface
