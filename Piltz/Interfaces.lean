/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Piltz.Defs

/-!
# Interface statements between the pieces of the proof

Each `def Name : Prop` below is proved in its own directory as `theorem ... : Piltz.Iface.Name`.
Nothing is proved in this file.
-/

namespace Piltz.Iface

open Complex

/-- (L1) RH implies the Lindelöf hypothesis (Littlewood). -/
def LindelofOfRH : Prop := RiemannHypothesis → LindelofHypothesis

/-- (L2) Lindelöf on the critical line gives the uniform bound in the strip 1/2 ≤ Re s ≤ 2 (Phragmén–Lindelöf). -/
def StripOfLindelof : Prop := LindelofHypothesis → StripBound

/-- (D) `d_k` is the number of ordered factorisations into `k` positive integers. -/
def DkCard : Prop := ∀ k n : ℕ, dk k n = (Nat.finMulAntidiag k n).card

/-- (D) the Dirichlet series of `d_k` is `ζ^k`. -/
def DkLSeries : Prop := ∀ (k : ℕ) (s : ℂ), 1 < s.re →
  LSeriesSummable (fun n ↦ (dk k n : ℂ)) s ∧ LSeries (fun n ↦ (dk k n : ℂ)) s = riemannZeta s ^ k

/-- (P) Smoothed Perron formula on the line Re s = 2 (absolutely convergent):
`∑_{n ≤ x} d_k(n)(x - n) = (1/2πi) ∫_{(2)} ζ(s)^k x^(s+1)/(s(s+1)) ds`. -/
def PerronSmooth : Prop := ∀ (k : ℕ) (x : ℝ), 0 < x →
  (A1 k x : ℂ) = (2 * Real.pi : ℂ)⁻¹ * vint (G k x) 2

/-- (S) Shifting the line of integration from Re s = 2 to Re s = 1/2 picks up the residue at s = 1. -/
def ContourShift : Prop := StripBound → ∀ (k : ℕ) (x : ℝ), 0 < x →
  (2 * Real.pi : ℂ)⁻¹ * vint (G k x) 2 = M1C k x + (2 * Real.pi : ℂ)⁻¹ * vint (G k x) (1 / 2)

/-- (E) The integral over the critical line changes by O(x^(1/2+ε)) when x moves by 1. -/
def ErrorDiff : Prop := LindelofHypothesis → ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
  ‖vint (G k (x + 1)) (1 / 2) - vint (G k x) (1 / 2)‖ ≤ C * x ^ (1 / 2 + ε)

/-- (M) The residue of the smoothed integrand is a smoothing of the main term. -/
def MainDiff : Prop := ∀ k : ℕ, ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
  ‖M1C k (x + 1) - M1C k x - mainTermC k x‖ ≤ C * x ^ (1 / 2 : ℝ) ∧
  ‖mainTermC k (x + 1) - mainTermC k x‖ ≤ C * x ^ (1 / 2 : ℝ)

/-- (R) The residue is real. -/
def MainTermReal : Prop := ∀ (k : ℕ) (x : ℝ), 0 < x → (mainTermC k x).im = 0

/-- (R) The main term is `x · P(log x)` with `P` a real polynomial of degree `k - 1` and leading
coefficient `1/(k-1)!`. -/
def MainTermPoly : Prop := ∀ k : ℕ, 1 ≤ k → ∃ P : Polynomial ℝ,
  P.natDegree = k - 1 ∧ P.leadingCoeff = 1 / ((k - 1).factorial : ℝ) ∧
  ∀ x : ℝ, 0 < x → mainTerm k x = x * P.eval (Real.log x)

/-- (R) `k = 1`: the main term is `x`. -/
def MainTermOne : Prop := ∀ x : ℝ, 0 < x → mainTerm 1 x = x

/-- (R) `k = 2`: Dirichlet's main term `x log x + (2γ - 1) x`. -/
def MainTermTwo : Prop := ∀ x : ℝ, 0 < x →
  mainTerm 2 x = x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x

/-- (U) Uniqueness of the main term: a function `x Q(log x)` (Q a real polynomial) that approximates
`D_k(x)` with error `O(x^θ)`, `θ < 1`, is the residue main term. -/
def MainTermUnique : Prop := ∀ (k : ℕ) (Q : Polynomial ℝ) (θ C : ℝ), 1 ≤ k → θ < 1 →
  (∀ x : ℝ, 1 ≤ x → |summatory k x - x * Q.eval (Real.log x)| ≤ C * x ^ θ) →
  (∀ x : ℝ, 1 ≤ x → |Delta k x| ≤ C * x ^ θ) →
  ∀ x : ℝ, 0 < x → mainTerm k x = x * Q.eval (Real.log x)

/-- The forward half of condition (13.4.1) of Titchmarsh's Theorem 13.4: Lindelöf implies `Δ_k(x) ≪ x^(1/2+ε)` for every k. -/
def PiltzOfLindelof : Prop := LindelofHypothesis →
  ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → |Delta k x| ≤ C * x ^ (1 / 2 + ε)

/-- The converse half of condition (13.4.1) of Titchmarsh's Theorem 13.4. -/
def LindelofOfPiltz : Prop :=
  (∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → |Delta k x| ≤ C * x ^ (1 / 2 + ε)) →
  LindelofHypothesis

end Piltz.Iface
