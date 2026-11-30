/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Piltz.Converse.Main
import Piltz.Residue.Main
import Piltz.Sanity.Dk

/-!
# The converse half of condition (13.4.1) of Titchmarsh's Theorem 13.4, without interface hypotheses

Piltz.Converse.Main with the hypotheses MainTermPoly and DkLSeries discharged by
Piltz.mainTermPoly (Piltz/Residue/Main.lean) and Piltz.dkLSeries (Piltz/Sanity/Dk.lean).
-/

namespace Piltz

open Complex

/-- Δ_k(x) ≪ x^(1/2+ε) for all k ≥ 2, ε > 0 implies ζ(σ + it) ≪ |t|^η uniformly on
1/2 + δ ≤ σ ≤ 2, |t| ≥ 1, for all δ, η > 0. -/
theorem rightBound_of_piltz'
    (h : ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |Delta k x| ≤ C * x ^ (1 / 2 + ε)) :
    ∀ δ > (0 : ℝ), ∀ η > (0 : ℝ), ∃ C : ℝ, ∀ σ t : ℝ, 1 / 2 + δ ≤ σ → σ ≤ 2 → 1 ≤ |t| →
      ‖riemannZeta (σ + t * I)‖ ≤ C * |t| ^ η :=
  rightBound_of_piltz mainTermPoly dkLSeries h

/-- **The converse half of condition (13.4.1) of Titchmarsh's Theorem 13.4** (unconditional implication). -/
theorem lindelofOfPiltz' : Iface.LindelofOfPiltz :=
  lindelofOfPiltz mainTermPoly dkLSeries

end Piltz
