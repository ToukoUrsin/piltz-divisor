/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Piltz.Statement

/-!
# The sharpened bound is stronger than the `x^(1/2+ε)` bound

Mathlib-only (imports just `Piltz/Statement.lean`): `exp(C log x / log log x) ≤ K_ε x^ε` on `x ≥ 3`, hence
`PiltzStatement.PiltzBoundSharp` implies the `x^(1/2+ε)` bound on `x ≥ 3` for every `ε > 0`.
-/

namespace PiltzStatement

open Complex

theorem one_lt_log {x : ℝ} (hx : 3 ≤ x) : 1 < Real.log x := by
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  exact lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hx

/-- for x ≥ 3 the denominator log log x is positive -/
theorem loglog_pos {x : ℝ} (hx : 3 ≤ x) : 0 < Real.log (Real.log x) := Real.log_pos (one_lt_log hx)

/-- exp(C log x / log log x) ≤ K x^ε on x ≥ 3, K depending on C and ε only. -/
theorem exp_le_rpow (C ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 3 ≤ x →
      Real.exp (C * Real.log x / Real.log (Real.log x)) ≤ K * x ^ ε := by
  have hc0 : 0 < Real.log (Real.log 3) := loglog_pos le_rfl
  refine ⟨Real.exp (|C| * Real.exp (|C| / ε) / Real.log (Real.log 3)), Real.exp_pos _, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hl1 : 1 < Real.log x := one_lt_log hx
  have hl0 : 0 < Real.log x := by linarith
  have hll : 0 < Real.log (Real.log x) := loglog_pos hx
  have hxε : x ^ ε = Real.exp (ε * Real.log x) := by
    rw [Real.rpow_def_of_pos hx0, mul_comm]
  rw [hxε, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : C * Real.log x / Real.log (Real.log x) ≤ |C| * Real.log x / Real.log (Real.log x) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hl0.le) hll.le
  refine h1.trans ?_
  have hA : 0 ≤ |C| * Real.exp (|C| / ε) / Real.log (Real.log 3) :=
    div_nonneg (mul_nonneg (abs_nonneg C) (Real.exp_pos _).le) hc0.le
  have hεl : 0 ≤ ε * Real.log x := mul_nonneg hε.le hl0.le
  rcases le_or_gt (|C| / ε) (Real.log (Real.log x)) with h | h
  · have h2 : |C| ≤ Real.log (Real.log x) * ε := (div_le_iff₀ hε).mp h
    have h3 : |C| * Real.log x / Real.log (Real.log x) ≤ ε * Real.log x := by
      rw [div_le_iff₀ hll]
      nlinarith [mul_le_mul_of_nonneg_right h2 hl0.le]
    linarith
  · have h3 : Real.log x < Real.exp (|C| / ε) := (Real.log_lt_iff_lt_exp hl0).mp h
    have h4 : Real.log (Real.log 3) ≤ Real.log (Real.log x) :=
      Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hx)
    have h5 : |C| * Real.log x / Real.log (Real.log x) ≤ |C| * Real.log x / Real.log (Real.log 3) :=
      div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg C) hl0.le) hc0 h4
    have h6 : |C| * Real.log x / Real.log (Real.log 3)
        ≤ |C| * Real.exp (|C| / ε) / Real.log (Real.log 3) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3.le (abs_nonneg C)) hc0.le
    linarith

/-- The sharpened Piltz bound is at least as strong as the x^(1/2+ε) bound (on x ≥ 3), for every ε. -/
theorem sharp_imp_eps (h : PiltzStatement.PiltzBoundSharp) :
    ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 3 ≤ x →
      |PiltzStatement.D k x - PiltzStatement.mainTerm k x| ≤ C * x ^ (1 / 2 + ε) := by
  intro k hk ε hε
  obtain ⟨C, hC⟩ := h k hk
  obtain ⟨K, -, hKx⟩ := exp_le_rpow C ε hε
  refine ⟨K, fun x hx => (hC x hx).trans ?_⟩
  have hx0 : 0 < x := by linarith
  have e : K * x ^ (1 / 2 + ε) = x ^ (1 / 2 : ℝ) * (K * x ^ ε) := by
    rw [Real.rpow_add hx0]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (hKx x hx) (Real.rpow_nonneg hx0.le _)

end PiltzStatement
