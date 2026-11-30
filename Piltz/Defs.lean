/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib

/-!
# The Piltz divisor problem: definitions

* `Piltz.dk k`      : the k-fold divisor function d_k, the k-th Dirichlet convolution power of the constant 1
                       (so d_k(n) is the number of ordered factorisations n = a₁ ⋯ a_k in positive integers; see
                       `Piltz/Sanity` for that description).
* `Piltz.summatory` : D_k(x) = ∑_{n ≤ x} d_k(n).
* `Piltz.mainTermC` : the residue at s = 1 of ζ(s)^k x^s / s, written as (1/2πi) ∮ over the circle |s - 1| = 1/2
                       (the only singularity of the integrand in the closed disc is s = 1).
                       It equals x · P_{k-1}(log x) with P_{k-1} a real polynomial of degree k - 1 (`Piltz/Residue`).
* `Piltz.mainTerm`  : its real part (the residue is real for x > 0).
* `Piltz.Delta`     : Δ_k(x) = D_k(x) - Res_{s=1} ζ(s)^k x^s / s, the error term of the Piltz divisor problem
                       (Titchmarsh, The Theory of the Riemann Zeta-function, §12.1).
-/

namespace Piltz

open Complex

/-- The k-fold divisor function `d_k`: the k-th Dirichlet convolution power of the arithmetic function `1`. -/
noncomputable def dk (k : ℕ) : ArithmeticFunction ℕ := ArithmeticFunction.zeta ^ k

/-- `D_k(x) = ∑_{n ≤ x} d_k(n)`. -/
noncomputable def summatory (k : ℕ) (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (dk k n : ℝ)

/-- The residue at `s = 1` of `ζ(s)^k x^s / s`, as `(1/2πi) ∮_{|s-1| = 1/2}`. -/
noncomputable def mainTermC (k : ℕ) (x : ℝ) : ℂ :=
  (2 * Real.pi * I)⁻¹ * ∮ s in C(1, 1 / 2), riemannZeta s ^ k * (x : ℂ) ^ s / s

/-- The main term `x P_{k-1}(log x) = Res_{s=1} ζ(s)^k x^s / s` of `D_k(x)`. -/
noncomputable def mainTerm (k : ℕ) (x : ℝ) : ℝ := (mainTermC k x).re

/-- The error term `Δ_k(x) = D_k(x) - Res_{s=1} ζ(s)^k x^s / s`. -/
noncomputable def Delta (k : ℕ) (x : ℝ) : ℝ := summatory k x - mainTerm k x

/-- The Lindelöf hypothesis: `ζ(1/2 + it) = O_ε(|t|^ε)` for every `ε > 0`. -/
def LindelofHypothesis : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, 1 ≤ |t| → ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ ε

/-! ### Auxiliary objects of the proof -/

/-- `ζ(s) = O_ε(|Im s|^ε)` uniformly in the strip `1/2 ≤ Re s ≤ 2`, `|Im s| ≥ 1`. -/
def StripBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
    ‖riemannZeta s‖ ≤ C * |s.im| ^ ε

/-- The integrated sum `∑_{n ≤ x} d_k(n) (x - n) = ∫₀ˣ D_k(u) du`. -/
noncomputable def A1 (k : ℕ) (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (dk k n : ℝ) * (x - n)

/-- The integrand `ζ(s)^k x^(s+1) / (s (s+1))` of the smoothed Perron formula. -/
noncomputable def G (k : ℕ) (x : ℝ) (s : ℂ) : ℂ :=
  riemannZeta s ^ k * (x : ℂ) ^ (s + 1) / (s * (s + 1))

/-- `∫_{-∞}^{∞} f(σ + it) dt` (so that `(1/2πi) ∫_{(σ)} f(s) ds = (1/2π) · vint f σ`). -/
noncomputable def vint (f : ℂ → ℂ) (σ : ℝ) : ℂ := ∫ t : ℝ, f (σ + t * I)

/-- The residue at `s = 1` of `ζ(s)^k x^(s+1) / (s (s+1))`, as `(1/2πi) ∮_{|s-1| = 1/2}`. -/
noncomputable def M1C (k : ℕ) (x : ℝ) : ℂ :=
  (2 * Real.pi * I)⁻¹ * ∮ s in C(1, 1 / 2), G k x s

end Piltz
