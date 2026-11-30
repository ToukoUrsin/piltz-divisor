/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib

/-!
# The Piltz divisor problem under RH: the statement, in Mathlib terms only

This file imports only Mathlib and proves nothing. It spells out the statements of the headline theorems of
`Piltz/Main.lean` without any project definition, so that they can be read and checked on their own.

Notation. `(ArithmeticFunction.zeta ^ k) n` is the k-fold divisor function `d_k(n)` (k-th Dirichlet power of the
constant function 1; `Piltz.dk_eq_card`: it is the number of ordered factorisations of `n` into `k` positive
integers). `(2πi)⁻¹ ∮_{|s-1|=1/2} ζ(s)^k x^s / s ds` is the residue of `ζ(s)^k x^s / s` at `s = 1`, i.e. the main
term `x P_{k-1}(log x)` of `D_k(x) = ∑_{n ≤ x} d_k(n)` (Titchmarsh, *The Theory of the Riemann Zeta-function*,
§12.1, where the polynomial of degree `k - 1` is called `P_k`); for `x > 0` it is real, and its real part is used.
That the circle integral equals `x P(log x)` is proved in `Piltz/Residue/` (not in this file), and reaches the
headline theorems through `Piltz.statement_D` and `Piltz.statement_mainTerm` of `Piltz/Main.lean`.
-/

namespace PiltzStatement

open Complex

/-- `D_k(x) = ∑_{n ≤ x} d_k(n)`. -/
noncomputable def D (k : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (((ArithmeticFunction.zeta ^ k : ArithmeticFunction ℕ) n : ℕ) : ℝ)

/-- The main term `Res_{s=1} ζ(s)^k x^s / s`. -/
noncomputable def mainTerm (k : ℕ) (x : ℝ) : ℝ :=
  ((2 * Real.pi * I)⁻¹ * ∮ s in C(1, 1 / 2), riemannZeta s ^ k * (x : ℂ) ^ s / s).re

/-- **Piltz divisor problem at the Lindelöf exponent** (Titchmarsh, Theorem 13.4, the direction "⇐" together
with Theorem 14.2 "RH ⇒ Lindelöf"): for every `k ≥ 2` and `ε > 0`,
`Δ_k(x) = D_k(x) - Res_{s=1} ζ(s)^k x^s/s = O(x^(1/2+ε))`. For `k = 2, 3, 4` this is known without RH
(Titchmarsh, Theorems 12.2 and 12.3); RH adds information for `k ≥ 5`. -/
def PiltzBound : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
    |D k x - mainTerm k x| ≤ C * x ^ (1 / 2 + ε)

/-- The same statement with the main term written as `x · P(log x)`: for every `k ≥ 2` there is a real
polynomial `P` of degree `k - 1` with leading coefficient `1/(k-1)!` such that for every `ε > 0`,
`∑_{n ≤ x} d_k(n) = x P(log x) + O(x^(1/2+ε))`. -/
def PiltzBoundPoly : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ P : Polynomial ℝ, P.natDegree = k - 1 ∧
    P.leadingCoeff = 1 / ((k - 1).factorial : ℝ) ∧
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |D k x - x * P.eval (Real.log x)| ≤ C * x ^ (1 / 2 + ε)

/-- The case `k = 2`, fully explicit:
`∑_{n ≤ x} d(n) = x log x + (2γ - 1) x + O(x^(1/2+ε))`, `d(n)` the number of divisors of `n`. This pins down the
main term for `k = 2`; as a bound it is weaker than Dirichlet's unconditional `O(x^(1/2))`. -/
def DirichletDivisorBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ))
        - (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x)| ≤ C * x ^ (1 / 2 + ε)

/-- **Sharpened form** (Littlewood's bound `ζ(1/2+it) ≪ exp(C log t / log log t)` under RH in place of Lindelöf):
for every `k ≥ 2` there is `C` with `|Δ_k(x)| ≤ x^(1/2) exp(C log x / log log x)` for all `x ≥ 3`.
The right-hand side is `O_ε(x^(1/2+ε))` for every `ε > 0`. -/
def PiltzBoundSharp : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ C : ℝ, ∀ x : ℝ, 3 ≤ x →
    |D k x - mainTerm k x| ≤ x ^ (1 / 2 : ℝ) * Real.exp (C * Real.log x / Real.log (Real.log x))

/-- Littlewood's bound for `ζ` on the critical line. -/
def Littlewood : Prop :=
  ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
    ‖riemannZeta (1 / 2 + t * I)‖ ≤ Real.exp (C * Real.log |t| / Real.log (Real.log |t|))

/-- The Lindelöf hypothesis. -/
def Lindelof : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, 1 ≤ |t| → ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ ε

/-- **Titchmarsh, Theorem 13.4, condition (13.4.1)** (unconditional): the Lindelöf hypothesis is equivalent to
`Δ_k(x) = O(x^(1/2+ε))` for every `k ≥ 2` and `ε > 0` (i.e. `α_k ≤ 1/2` for all `k ≥ 2`). The other two
conditions of that theorem, (13.4.2) and (13.4.3) on the mean-square exponents `β_k`, are not stated here. -/
def LindelofIffPiltz : Prop := Lindelof ↔ PiltzBound

end PiltzStatement
