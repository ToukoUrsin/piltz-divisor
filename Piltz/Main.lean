/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Piltz.Upstream
import Piltz.Statement
import Piltz.Assembly
import Piltz.MainDiff
import Piltz.Perron.Main
import Piltz.Strip.Main
import Piltz.Error.Main
import Piltz.Sanity.Dk
import Piltz.Sanity.Unique
import Piltz.Residue.Main
import Piltz.Lindelof.Main
import Piltz.Shift.Main
import Piltz.Converse.Closed

/-!
# The Piltz divisor problem under the Riemann hypothesis

Main results (`Δ_k = Piltz.Delta k`, see `Piltz/Defs.lean`; Mathlib-only statements in `Piltz/Statement.lean`):

* `Piltz.piltz_of_lindelof`            : Lindelöf ⟹ `Δ_k(x) ≪ x^(1/2+ε)` for all `k ≥ 1`     (no axioms)
* `Piltz.piltz_of_riemannHypothesis`   : RH (hypothesis) ⟹ the same                          (no axioms)
* `Piltz.lindelof_iff_piltz`           : condition (13.4.1) of Titchmarsh's Theorem 13.4: Lindelöf ⟺
                                         `Δ_k(x) ≪ x^(1/2+ε)` for all `k ≥ 2`                  (no axioms)
* `piltz_divisor_problem`              : the same with RH taken from `Piltz/Upstream.lean`  (axiom `riemannHypothesis`)

Proof (Titchmarsh, *The Theory of the Riemann Zeta-function*, Thm 13.4 "⇐" and Thm 14.2; smoothed variant):
`A1(x) = ∑_{n ≤ x} d_k(n)(x - n) = (1/2πi) ∫_{(2)} ζ(s)^k x^(s+1)/(s(s+1)) ds` (`Piltz/Perron`), the line is moved
to `Re s = 1/2` (`Piltz/Shift`, using Phragmén–Lindelöf in the strip, `Piltz/Strip`), the difference
`A1(x+1) - A1(x)` is squeezed between `D_k(x)` and `D_k(x+1)` (`Piltz/Assembly`), the critical-line integral
changes by `O(x^(1/2+ε))` (`Piltz/Error`) and the residue by the main term plus `O(x^(1/2))` (`Piltz/MainDiff`).
RH ⟹ Lindelöf is `Piltz/Lindelof` (ported from anaxia-research/lindelof-rh, see NOTICE).

Remarks.
* Theorem 13.4 of Titchmarsh has two more equivalent conditions, (13.4.2) and (13.4.3), on the mean-square
  exponents `β_k`; they are not formalized here.
* For `k = 2, 3, 4` the bound `Δ_k(x) ≪ x^(1/2+ε)` is known without RH (Titchmarsh, Theorems 12.2 and 12.3), and
  for `k = 2` Dirichlet's unconditional `O(x^(1/2))` is stronger; RH adds information for `k ≥ 5`.
* The main term is identified with `x · P(log x)` in `Piltz/Residue/` (`Piltz.mainTermPoly`, `Piltz.mainTermTwo`).
  The polynomial is written `P_{k-1}` here (its degree is `k - 1`); Titchmarsh writes `P_k`.
-/

namespace Piltz

/-- **Lindelöf ⟹ Piltz** (no axioms beyond Lean's): if `ζ(1/2+it) ≪ |t|^ε` then `Δ_k(x) ≪ x^(1/2+ε)`
for every `k ≥ 1`. -/
theorem piltz_of_lindelof : Iface.PiltzOfLindelof :=
  piltzOfLindelof_of (perronSmooth dkLSeries) contourShift stripOfLindelof errorDiff mainDiff mainTermReal

/-- **RH ⟹ Piltz**, with RH as a hypothesis (no axioms beyond Lean's). -/
theorem piltz_of_riemannHypothesis (hRH : RiemannHypothesis) (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → |Delta k x| ≤ C * x ^ (1 / 2 + ε) :=
  piltz_of_lindelof (lindelofOfRH hRH) k hk ε hε

/-- The Lindelöf hypothesis of this project is the Mathlib-only statement. -/
theorem lindelof_iff : LindelofHypothesis ↔ PiltzStatement.Lindelof := Iff.rfl

theorem statement_D (k : ℕ) (x : ℝ) : PiltzStatement.D k x = summatory k x := rfl

theorem statement_mainTerm (k : ℕ) (x : ℝ) : PiltzStatement.mainTerm k x = mainTerm k x := rfl

/-- RH ⟹ the Mathlib-only statement `PiltzStatement.PiltzBound`. -/
theorem piltzBound_of_riemannHypothesis (hRH : RiemannHypothesis) : PiltzStatement.PiltzBound :=
  fun k hk ε hε ↦ piltz_of_riemannHypothesis hRH k (by omega) ε hε

/-- RH ⟹ `∑_{n ≤ x} d_k(n) = x P_{k-1}(log x) + O(x^(1/2+ε))`. -/
theorem piltzBoundPoly_of_riemannHypothesis (hRH : RiemannHypothesis) : PiltzStatement.PiltzBoundPoly := by
  intro k hk
  obtain ⟨Q, hdeg, hlead, hQ⟩ := mainTermPoly k (by omega)
  refine ⟨Q, hdeg, hlead, fun ε hε ↦ ?_⟩
  obtain ⟨C, hC⟩ := piltz_of_riemannHypothesis hRH k (by omega) ε hε
  refine ⟨C, fun x hx ↦ ?_⟩
  have := hC x hx
  rw [Delta, hQ x (by linarith)] at this
  exact this

/-- RH ⟹ `∑_{n ≤ x} d(n) = x log x + (2γ - 1) x + O(x^(1/2+ε))`. -/
theorem dirichletDivisorBound_of_riemannHypothesis (hRH : RiemannHypothesis) :
    PiltzStatement.DirichletDivisorBound := by
  intro ε hε
  obtain ⟨C, hC⟩ := piltz_of_riemannHypothesis hRH 2 (by norm_num) ε hε
  refine ⟨C, fun x hx ↦ ?_⟩
  have := hC x hx
  rw [Delta, mainTermTwo x (by linarith)] at this
  have hs : summatory 2 x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ) := by
    unfold summatory
    exact Finset.sum_congr rfl fun n _ ↦ by rw [dk_two_apply]
  rwa [hs] at this

/-- **Titchmarsh, Theorem 13.4, condition (13.4.1)** (unconditional, no axioms beyond Lean's): the Lindelöf
hypothesis holds if and only if `Δ_k(x) ≪ x^(1/2+ε)` for every `k ≥ 2` and `ε > 0`. The converse direction is
`Piltz/Converse`. The conditions (13.4.2) and (13.4.3) of that theorem are not formalized. -/
theorem lindelof_iff_piltz : LindelofHypothesis ↔
    ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → |Delta k x| ≤ C * x ^ (1 / 2 + ε) :=
  ⟨fun hLH k hk ε hε ↦ piltz_of_lindelof hLH k (by omega) ε hε, lindelofOfPiltz'⟩

/-- Condition (13.4.1) of Titchmarsh's Theorem 13.4 as the Mathlib-only statement `PiltzStatement.LindelofIffPiltz`. -/
theorem lindelofIffPiltz : PiltzStatement.LindelofIffPiltz := lindelof_iff_piltz

/-- Under RH the main term is characterised by `D_k` alone: any `x Q(log x)` (`Q` a real polynomial) that
approximates `D_k(x)` with a power saving is the residue main term. The fact itself does not need RH (Titchmarsh,
Theorem 12.2, gives `Δ_k(x) ≪ x^θ` with some `θ < 1` unconditionally); that theorem is not formalized here, and
this proof takes the power saving for `Δ_k` from RH. -/
theorem mainTerm_unique_of_riemannHypothesis (hRH : RiemannHypothesis) (k : ℕ) (hk : 1 ≤ k)
    (Q : Polynomial ℝ) (θ C : ℝ) (hθ : θ < 1)
    (h : ∀ x : ℝ, 1 ≤ x → |summatory k x - x * Q.eval (Real.log x)| ≤ C * x ^ θ) :
    ∀ x : ℝ, 0 < x → mainTerm k x = x * Q.eval (Real.log x) := by
  obtain ⟨C₂, hC₂⟩ := piltz_of_riemannHypothesis hRH k hk (1 / 4) (by norm_num)
  have hC0 : 0 ≤ max (max C C₂) 0 := le_max_right _ _
  have hθ' : max θ (3 / 4) < 1 := max_lt hθ (by norm_num)
  refine mainTermUnique mainTermPoly k Q (max θ (3 / 4)) (max (max C C₂) 0) hk hθ' ?_ ?_
  · intro x hx
    have hx0 : 0 < x := by linarith
    have h1 : x ^ θ ≤ x ^ (max θ (3 / 4)) := Real.rpow_le_rpow_of_exponent_le hx (le_max_left _ _)
    have h0 : 0 ≤ x ^ θ := Real.rpow_nonneg hx0.le _
    calc |summatory k x - x * Q.eval (Real.log x)| ≤ C * x ^ θ := h x hx
      _ ≤ max (max C C₂) 0 * x ^ θ :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) h0
      _ ≤ max (max C C₂) 0 * x ^ (max θ (3 / 4)) := mul_le_mul_of_nonneg_left h1 hC0
  · intro x hx
    have hx0 : 0 < x := by linarith
    have h1 : x ^ (1 / 2 + 1 / 4 : ℝ) ≤ x ^ (max θ (3 / 4)) :=
      Real.rpow_le_rpow_of_exponent_le hx (by rw [show (1 / 2 + 1 / 4 : ℝ) = 3 / 4 by norm_num]; exact le_max_right _ _)
    have h0 : 0 ≤ x ^ (1 / 2 + 1 / 4 : ℝ) := Real.rpow_nonneg hx0.le _
    calc |Delta k x| ≤ C₂ * x ^ (1 / 2 + 1 / 4 : ℝ) := hC₂ x hx
      _ ≤ max (max C C₂) 0 * x ^ (1 / 2 + 1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) h0
      _ ≤ max (max C C₂) 0 * x ^ (max θ (3 / 4)) := mul_le_mul_of_nonneg_left h1 hC0

end Piltz

/-- **The Piltz divisor problem under RH** (assuming the upstream proof of RH, `Piltz/Upstream.lean`):
for every `k ≥ 2` and `ε > 0`, `Δ_k(x) ≪ x^(1/2+ε)`. -/
theorem piltz_divisor_problem (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → |Piltz.Delta k x| ≤ C * x ^ (1 / 2 + ε) :=
  Piltz.piltz_of_riemannHypothesis riemannHypothesis k (by omega) ε hε

/-- The same, as the Mathlib-only statement `PiltzStatement.PiltzBound`. -/
theorem piltz_divisor_problem_statement : PiltzStatement.PiltzBound :=
  Piltz.piltzBound_of_riemannHypothesis riemannHypothesis

/-- `∑_{n ≤ x} d_k(n) = x P_{k-1}(log x) + O(x^(1/2+ε))` (assuming the upstream proof of RH). -/
theorem piltz_divisor_problem_poly : PiltzStatement.PiltzBoundPoly :=
  Piltz.piltzBoundPoly_of_riemannHypothesis riemannHypothesis

/-- `∑_{n ≤ x} d(n) = x log x + (2γ - 1) x + O(x^(1/2+ε))` (assuming the upstream proof of RH). This is the case
`k = 2` of `piltz_divisor_problem` with the main term made explicit; it is weaker than Dirichlet's unconditional
`O(x^(1/2))` and is not a result on the Dirichlet divisor problem. -/
theorem dirichlet_divisor_problem_half : PiltzStatement.DirichletDivisorBound :=
  Piltz.dirichletDivisorBound_of_riemannHypothesis riemannHypothesis

/-- The main term `x P_{k-1}(log x)` is determined by `D_k` alone (assuming the upstream proof of RH; the fact
is unconditional, but the proof here uses RH, see `Piltz.mainTerm_unique_of_riemannHypothesis`). -/
theorem piltz_mainTerm_unique (k : ℕ) (hk : 1 ≤ k) (Q : Polynomial ℝ) (θ C : ℝ) (hθ : θ < 1)
    (h : ∀ x : ℝ, 1 ≤ x → |Piltz.summatory k x - x * Q.eval (Real.log x)| ≤ C * x ^ θ) :
    ∀ x : ℝ, 0 < x → Piltz.mainTerm k x = x * Q.eval (Real.log x) :=
  Piltz.mainTerm_unique_of_riemannHypothesis riemannHypothesis k hk Q θ C hθ h
