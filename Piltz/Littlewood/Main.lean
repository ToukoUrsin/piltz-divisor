/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Piltz.Interfaces2
import Piltz.Littlewood.Dyadic
import ZetaMoments.PFb.Main
import ZetaMoments.DDa.Main
import ZetaMoments.OSb.Main
import ZetaMoments.EFa.Main
import ZetaMoments.LZa.Main

/-!
# RH implies Littlewood's bound `|ζ(1/2+it)| ≤ exp(C log|t| / log log|t|)`

New file of this project.

Route: Soundararajan's Proposition under RH (arXiv:math/0612106), proved in the companion project zeta-moments;
the 22 files of it that are needed, and the 62 files of PrimeNumberTheoremAnd they build on, are included here
unchanged (`ZetaMoments/`, `PrimeNumberTheoremAnd/`; see NOTICE). The Proposition is used with `λ = 1` and
`x = (log T)²`, plus a Chebyshev bound for the Dirichlet polynomial (`Piltz/Littlewood/SumBound.lean`,
`Piltz/Littlewood/Dyadic.lean`).

RH enters only as the hypothesis of these theorems: `ZetaMoments/Upstream.lean` (the axiom of zeta-moments) and
`ZetaMoments/Soundararajan.lean` (which imports it) are not included; the composition of the intermediate results
of zeta-moments is redone here in `soundProp_of_RH`.
-/

namespace Piltz

open Complex

/-- Soundararajan's Proposition under RH (zeta-moments: `ZetaMoments.logZetaUpperBound_of_RH`, recomposed here
from its intermediate results so that `ZetaMoments/Upstream.lean` is not needed). -/
theorem Littlewood.soundProp_of_RH (hRH : RiemannHypothesis) : Littlewood.SoundProp :=
  ZetaMoments.LZa.logZetaUpperBound hRH
    (ZetaMoments.DDa.logDerivDeriv ZetaMoments.PFb.partialFractions)
    (ZetaMoments.OSb.oneSidedBound ZetaMoments.PFb.partialFractions)
    (ZetaMoments.EFa.explicitFormula ZetaMoments.PFb.partialFractions
      (ZetaMoments.DDa.logDerivDeriv ZetaMoments.PFb.partialFractions))

/-- **Littlewood's bound under RH, dyadic form** (the intermediate bound as proved): there are `B ≥ 0` and
`T₁ ≥ 3` such that `|ζ(1/2+it)| ≤ exp(B log T / log log T)` whenever `T ≥ T₁` and `T ≤ t ≤ 2T`. -/
theorem littlewoodDyadic_of_RH (hRH : RiemannHypothesis) :
    ∃ B T₁ : ℝ, 0 ≤ B ∧ 3 ≤ T₁ ∧ ∀ T t : ℝ, T₁ ≤ T → T ≤ t → t ≤ 2 * T →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ Real.exp (B * Real.log T / Real.log (Real.log T)) :=
  Littlewood.dyadic_of_soundProp (Littlewood.soundProp_of_RH hRH)

/-- **(LW1) RH implies Littlewood's bound**: `|ζ(1/2+it)| ≤ exp(C log|t| / log log|t|)` for `|t| ≥ 3`. -/
theorem littlewoodOfRH : Piltz.Iface.LittlewoodOfRH := fun hRH =>
  Littlewood.littlewood_of_dyadic (littlewoodDyadic_of_RH hRH)

end Piltz
