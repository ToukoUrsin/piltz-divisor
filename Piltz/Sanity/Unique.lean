/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Piltz.Interfaces

/-!
# Uniqueness of the main term

If `x Q(log x)` (with `Q` a real polynomial) approximates `D_k(x)` with error `O(x^θ)`, `θ < 1`, and so
does the residue main term `mainTerm k x = x P(log x)`, then `P = Q`: the difference `(P - Q)(y)` is
`O(e^((θ-1) y))`, so it tends to `0` as `y → ∞`, and a real polynomial tending to `0` at infinity is `0`.

`Piltz.Iface.MainTermPoly` (the residue is `x P(log x)`) is taken as a hypothesis.
-/

namespace Piltz

open Filter Topology

/-- A real polynomial whose values tend to `0` at `+∞` is the zero polynomial. -/
theorem polynomial_eq_zero_of_tendsto_zero (R : Polynomial ℝ)
    (h : Tendsto (fun y : ℝ => R.eval y) atTop (𝓝 0)) : R = 0 := by
  by_contra hR
  have hlc : R.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hR
  have heq := R.isEquivalent_atTop_lead
  have h2 : Tendsto (fun y : ℝ => R.leadingCoeff * y ^ R.natDegree) atTop (𝓝 0) :=
    (heq.tendsto_nhds_iff).1 h
  rcases Nat.eq_zero_or_pos R.natDegree with hd | hd
  · simp only [hd, pow_zero, mul_one] at h2
    exact hlc (tendsto_nhds_unique tendsto_const_nhds h2)
  · have h3 : Tendsto (fun y : ℝ => |R.leadingCoeff * y ^ R.natDegree|) atTop atTop := by
      simp_rw [abs_mul]
      exact Tendsto.const_mul_atTop (abs_pos.2 hlc)
        (tendsto_abs_atTop_atTop.comp (tendsto_pow_atTop hd.ne'))
    have h4 : Tendsto (fun y : ℝ => |R.leadingCoeff * y ^ R.natDegree|) atTop (𝓝 0) := by
      simpa using h2.abs
    exact not_tendsto_nhds_of_tendsto_atTop h3 _ h4

/-- (U) Uniqueness of the main term, given that the residue is `x P(log x)`. -/
theorem mainTermUnique (hP : Iface.MainTermPoly) : Iface.MainTermUnique := by
  intro k Q θ C hk hθ hQ hΔ x hx
  obtain ⟨P, -, -, hPx⟩ := hP k hk
  suffices h : P = Q by rw [hPx x hx, h]
  have hbound : ∀ y : ℝ, 0 ≤ y → |(P - Q).eval y| ≤ 2 * C * Real.exp ((θ - 1) * y) := by
    intro y hy
    have hx1 : (1 : ℝ) ≤ Real.exp y := Real.one_le_exp hy
    have hpos := Real.exp_pos y
    have h1 := hQ _ hx1
    have h2 := hΔ _ hx1
    rw [Delta, hPx _ hpos, Real.log_exp] at h2
    rw [Real.log_exp] at h1
    have h3 : |Real.exp y * (P - Q).eval y| ≤ 2 * (C * Real.exp y ^ θ) := by
      have e : Real.exp y * (P - Q).eval y =
          (summatory k (Real.exp y) - Real.exp y * Q.eval y) -
          (summatory k (Real.exp y) - Real.exp y * P.eval y) := by
        rw [Polynomial.eval_sub]; ring
      rw [e]
      calc _ ≤ |summatory k (Real.exp y) - Real.exp y * Q.eval y| +
            |summatory k (Real.exp y) - Real.exp y * P.eval y| := abs_sub _ _
        _ ≤ _ := by linarith
    rw [abs_mul, abs_of_pos hpos] at h3
    have h4 : Real.exp y ^ θ = Real.exp y * Real.exp ((θ - 1) * y) := by
      rw [← Real.exp_mul, ← Real.exp_add]
      ring_nf
    rw [h4] at h3
    refine le_of_mul_le_mul_left ?_ hpos
    linarith
  have htend : Tendsto (fun y : ℝ => (P - Q).eval y) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun y => 2 * C * Real.exp ((θ - 1) * y)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with y hy
      simpa using hbound y hy
    · have h5 : Tendsto (fun y : ℝ => (θ - 1) * y) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith)
      simpa using (Real.tendsto_exp_atBot.comp h5).const_mul (2 * C)
  exact sub_eq_zero.1 (polynomial_eq_zero_of_tendsto_zero _ htend)

end Piltz
