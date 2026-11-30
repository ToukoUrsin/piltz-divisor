/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Piltz.Main
import Piltz.Littlewood.Main
import Piltz.Sharp.Main

/-!
# The Piltz divisor problem under RH: the sharpened form

Under RH, Littlewood's bound `ζ(1/2+it) ≪ exp(C log t / log log t)` (Titchmarsh, Theorem 14.14 (A)) holds, and the
argument of `Piltz/Main.lean` then gives `Δ_k(x) ≪ x^(1/2) exp(C_k log x / log log x)`, which is stronger than
`x^(1/2+ε)` for every `ε > 0`.

* `Piltz.littlewoodOfRH` (`Piltz/Littlewood`): RH ⟹ Littlewood's bound, from Soundararajan's Proposition
  (arXiv:math/0612106) as proved in the companion project zeta-moments (the files needed are included under `ZetaMoments/`).
* `Piltz.piltzOfLittlewood` (`Piltz/Sharp`): Littlewood's bound ⟹ the sharpened Piltz bound.
-/

namespace Piltz

/-- The Littlewood bound of this project is the Mathlib-only statement. -/
theorem littlewood_iff : Iface.LittlewoodBound ↔ PiltzStatement.Littlewood := Iff.rfl

/-- **RH ⟹ sharpened Piltz bound**, with RH as a hypothesis (no axioms beyond Lean's). -/
theorem piltz_sharp_of_riemannHypothesis (hRH : RiemannHypothesis) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, ∀ x : ℝ, 3 ≤ x →
      |Delta k x| ≤ x ^ (1 / 2 : ℝ) * Real.exp (C * Real.log x / Real.log (Real.log x)) :=
  piltzOfLittlewood (littlewoodOfRH hRH) k hk

/-- RH ⟹ the Mathlib-only statement `PiltzStatement.PiltzBoundSharp`. -/
theorem piltzBoundSharp_of_riemannHypothesis (hRH : RiemannHypothesis) : PiltzStatement.PiltzBoundSharp :=
  fun k hk ↦ piltz_sharp_of_riemannHypothesis hRH k (by omega)

end Piltz

/-- **Littlewood's bound** (assuming the upstream proof of RH): `|ζ(1/2+it)| ≤ exp(C log|t| / log log|t|)`. -/
theorem littlewood_bound : PiltzStatement.Littlewood :=
  Piltz.littlewoodOfRH riemannHypothesis

/-- **The Piltz divisor problem under RH, sharpened** (assuming the upstream proof of RH): for every `k ≥ 2`,
`|Δ_k(x)| ≤ x^(1/2) exp(C log x / log log x)` for `x ≥ 3`. -/
theorem piltz_divisor_problem_sharp (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, ∀ x : ℝ, 3 ≤ x →
      |Piltz.Delta k x| ≤ x ^ (1 / 2 : ℝ) * Real.exp (C * Real.log x / Real.log (Real.log x)) :=
  Piltz.piltz_sharp_of_riemannHypothesis riemannHypothesis k (by omega)

/-- The same, as the Mathlib-only statement `PiltzStatement.PiltzBoundSharp`. -/
theorem piltz_divisor_problem_sharp_statement : PiltzStatement.PiltzBoundSharp :=
  Piltz.piltzBoundSharp_of_riemannHypothesis riemannHypothesis
