/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Piltz.Residue.Poly

/-!
# The main term of the Piltz divisor problem (interface statements R)

`mainTermC k x = (2πi)⁻¹ ∮_{|s-1| = 1/2} ζ(s)^k x^s / s ds = x · P_k(log x)` for `x > 0`, where
`P_k = Piltz.mainPoly k` is a real polynomial; for `k ≥ 1` it has degree `k - 1` and leading coefficient
`1/(k-1)!`. In particular the residue is real, `mainTerm 1 x = x` and `mainTerm 2 x = x log x + (2γ - 1) x`.
The value does not depend on the radius `r ∈ (0, 1)` of the circle.

Uses Mathlib only (Apache-2.0).
-/

namespace Piltz

open Complex

/-- The residue main term is `x · P_k(log x)` (as a real number cast to `ℂ`), for every `k` (`P_0 = 0`). -/
theorem mainTermC_eq (k : ℕ) {x : ℝ} (hx : 0 < x) :
    mainTermC k x = ((x * (mainPoly k).eval (Real.log x) : ℝ) : ℂ) := by
  unfold mainTermC
  exact circleIntegral_zeta_pow_eq k hx (by norm_num) (by norm_num)

/-- The complex form of `mainTermC_eq`: `mainTermC k x = x · P_k(log x)` with `P_k` mapped to `ℂ[X]`. -/
theorem mainTermC_eq_map (k : ℕ) {x : ℝ} (hx : 0 < x) :
    mainTermC k x
      = (x : ℂ) * ((mainPoly k).map (algebraMap ℝ ℂ)).eval ((Real.log x : ℝ) : ℂ) := by
  rw [mainTermC_eq k hx, Polynomial.eval_map]
  have h := Polynomial.eval₂_at_apply (p := mainPoly k) (algebraMap ℝ ℂ) (Real.log x)
  simp only [Complex.coe_algebraMap] at h
  rw [h]
  push_cast
  rfl

/-- Radius independence: the circle `|s - 1| = r` gives the same residue for every `0 < r < 1`. -/
theorem circleIntegral_zeta_pow_eq_mainTermC (k : ℕ) {x r : ℝ} (hx : 0 < x) (hr : 0 < r)
    (hr1 : r < 1) :
    (2 * Real.pi * I)⁻¹ * ∮ s in C(1, r), riemannZeta s ^ k * (x : ℂ) ^ s / s = mainTermC k x := by
  rw [mainTermC_eq k hx, circleIntegral_zeta_pow_eq k hx hr hr1]

/-- The main term is `x · P_k(log x)`. -/
theorem mainTerm_eq (k : ℕ) {x : ℝ} (hx : 0 < x) :
    mainTerm k x = x * (mainPoly k).eval (Real.log x) := by
  rw [mainTerm, mainTermC_eq k hx, ofReal_re]

/-- (R) The residue is real. -/
theorem mainTermReal : Iface.MainTermReal := fun k x hx => by
  rw [mainTermC_eq k hx, ofReal_im]

/-- (R) The main term is `x · P(log x)`, `P` a real polynomial of degree `k - 1` with leading coefficient
`1/(k-1)!`. -/
theorem mainTermPoly : Iface.MainTermPoly := fun k hk =>
  ⟨mainPoly k, natDegree_mainPoly hk, leadingCoeff_mainPoly hk, fun _ hx => mainTerm_eq k hx⟩

/-- (R) `k = 1`: the main term is `x`. -/
theorem mainTermOne : Iface.MainTermOne := fun x hx => by
  rw [mainTerm_eq 1 hx, mainPoly_eval]
  simp

/-- (R) `k = 2`: Dirichlet's main term `x log x + (2γ - 1) x`. -/
theorem mainTermTwo : Iface.MainTermTwo := fun x hx => by
  rw [mainTerm_eq 2 hx, mainPoly_eval]
  simp [Finset.sum_range_succ, resCoeff_one]
  ring

/-- The two top coefficients of `P_k` for `k ≥ 2`: `X^(k-1)` has coefficient `1/(k-1)!` and `X^(k-2)` has
coefficient `(kγ - 1)/(k-2)!`. -/
theorem mainPoly_coeff_sub_two {k : ℕ} (hk : 2 ≤ k) :
    (mainPoly k).coeff (k - 2)
      = (k * Real.eulerMascheroniConstant - 1) / ((k - 2).factorial : ℝ) := by
  have hlt : k - 2 < k := by omega
  have h1 : k - 1 - (k - 2) = 1 := by omega
  simp [mainPoly_coeff, hlt, h1, resCoeff_one]

end Piltz
