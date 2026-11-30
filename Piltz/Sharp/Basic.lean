/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.

The function L(x) = log x / log log x, Littlewood's bound ⟹ Lindelöf, and the pointwise bound for ζ^k on the
critical line used in the sharp (Littlewood) form of the Piltz bound.
Only Mathlib (Apache-2.0) is used; no third-party code is copied.
-/
import Piltz.Interfaces2
import Piltz.Error.Main

namespace Piltz

open Complex MeasureTheory

namespace Sharp

/-- L(x) = log x / log log x. -/
noncomputable def L (x : ℝ) : ℝ := Real.log x / Real.log (Real.log x)

lemma one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  exact Real.exp_one_lt_three

lemma one_lt_log {x : ℝ} (hx : 3 ≤ x) : 1 < Real.log x :=
  one_lt_log_three.trans_le (Real.log_le_log (by norm_num) hx)

lemma loglog_pos {x : ℝ} (hx : 3 ≤ x) : 0 < Real.log (Real.log x) := Real.log_pos (one_lt_log hx)

lemma one_le_L {x : ℝ} (hx : 3 ≤ x) : 1 ≤ L x := by
  unfold L
  rw [le_div_iff₀ (loglog_pos hx), one_mul]
  have := Real.log_le_sub_one_of_pos (lt_trans zero_lt_one (one_lt_log hx))
  linarith

lemma L_pos {x : ℝ} (hx : 3 ≤ x) : 0 < L x := lt_of_lt_of_le one_pos (one_le_L hx)

lemma three_le_exp_exp : (3 : ℝ) ≤ Real.exp (Real.exp 1) := by
  have h1 := Real.add_one_le_exp (Real.exp 1)
  have h2 := Real.exp_one_gt_two
  linarith

lemma exp_one_le_log {x : ℝ} (hx : Real.exp (Real.exp 1) ≤ x) : Real.exp 1 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hx)]; exact hx

/-- L is nondecreasing on [e^e, ∞). -/
lemma L_mono {u x : ℝ} (hu : Real.exp (Real.exp 1) ≤ u) (hux : u ≤ x) : L u ≤ L x := by
  have hu0 : 0 < u := lt_of_lt_of_le (Real.exp_pos _) hu
  have hv : Real.exp 1 ≤ Real.log u := exp_one_le_log hu
  have hvw : Real.log u ≤ Real.log x := Real.log_le_log hu0 hux
  have hw : Real.exp 1 ≤ Real.log x := hv.trans hvw
  have h := Real.log_div_self_antitoneOn (Set.mem_Ici.mpr hv) (Set.mem_Ici.mpr hw) hvw
  have hv0 : 0 < Real.log u := lt_of_lt_of_le (Real.exp_pos _) hv
  have hw0 : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos _) hw
  have hlv : 0 < Real.log (Real.log u) := loglog_pos (three_le_exp_exp.trans hu)
  have hlw : 0 < Real.log (Real.log x) := loglog_pos (three_le_exp_exp.trans (hu.trans hux))
  unfold L
  rw [div_le_div_iff₀ hlv hlw]
  simp only at h
  rw [div_le_div_iff₀ hw0 hv0] at h
  linarith

/-- L(u) - L(x) ≤ (log u - log x)/log log x for u ≥ x ≥ 3. -/
lemma L_sub_le {u x : ℝ} (hx : 3 ≤ x) (hxu : x ≤ u) :
    L u - L x ≤ (Real.log u - Real.log x) / Real.log (Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hw1 : 1 < Real.log x := one_lt_log hx
  have hvw : Real.log x ≤ Real.log u := Real.log_le_log hx0 hxu
  have hlw : 0 < Real.log (Real.log x) := loglog_pos hx
  have hll : Real.log (Real.log x) ≤ Real.log (Real.log u) := Real.log_le_log (by linarith) hvw
  have h1 : Real.log u / Real.log (Real.log u) ≤ Real.log u / Real.log (Real.log x) :=
    div_le_div_of_nonneg_left (by linarith) hlw hll
  rw [sub_div]
  unfold L
  linarith

/-- exp(A L(u)) ≤ M exp(A L(x)) max(1, (u/x)^(1/2)) for x ≥ x₀ and all u ≥ 3. -/
lemma exp_L_le {A : ℝ} (hA : 0 ≤ A) :
    ∃ x₀ M : ℝ, Real.exp (Real.exp 1) ≤ x₀ ∧ 1 ≤ M ∧ ∀ x : ℝ, x₀ ≤ x → ∀ u : ℝ, 3 ≤ u →
      Real.exp (A * L u) ≤ M * Real.exp (A * L x) * max 1 ((u / x) ^ (1 / 2 : ℝ)) := by
  have hll3 : 0 < Real.log (Real.log 3) := loglog_pos le_rfl
  have hx₀ : Real.exp (Real.exp 1) ≤ Real.exp (Real.exp (max (2 * A) 1)) :=
    Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (le_max_right _ _))
  refine ⟨Real.exp (Real.exp (max (2 * A) 1)), Real.exp (A * (Real.exp 1 / Real.log (Real.log 3))),
    hx₀, Real.one_le_exp (by positivity), fun x hx u hu ↦ ?_⟩
  have hM1 : 1 ≤ Real.exp (A * (Real.exp 1 / Real.log (Real.log 3))) :=
    Real.one_le_exp (by positivity)
  generalize hM : Real.exp (A * (Real.exp 1 / Real.log (Real.log 3))) = M at hM1 ⊢
  have hM0 : 0 ≤ M := by linarith
  have hxe : Real.exp (Real.exp 1) ≤ x := hx₀.trans hx
  have hx3 : 3 ≤ x := three_le_exp_exp.trans hxe
  have hx0 : 0 < x := by linarith
  have hu0 : 0 < u := by linarith
  have hLx : 0 ≤ A * L x := mul_nonneg hA (L_pos hx3).le
  have hEx : 1 ≤ Real.exp (A * L x) := Real.one_le_exp hLx
  have hmax : (1 : ℝ) ≤ max 1 ((u / x) ^ (1 / 2 : ℝ)) := le_max_left _ _
  have hME : 0 ≤ M * Real.exp (A * L x) := mul_nonneg hM0 (Real.exp_pos _).le
  rcases le_total u (Real.exp (Real.exp 1)) with h1 | h1
  · have hlu : Real.log u ≤ Real.exp 1 := (Real.log_le_iff_le_exp hu0).mpr h1
    have hllu : Real.log (Real.log 3) ≤ Real.log (Real.log u) :=
      Real.log_le_log (by linarith [one_lt_log_three]) (Real.log_le_log (by norm_num) hu)
    have hL : L u ≤ Real.exp 1 / Real.log (Real.log 3) :=
      div_le_div₀ (Real.exp_pos 1).le hlu hll3 hllu
    calc Real.exp (A * L u) ≤ M := by
          rw [← hM]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hL hA)
      _ = M * 1 * 1 := by ring
      _ ≤ M * Real.exp (A * L x) * max 1 ((u / x) ^ (1 / 2 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hEx hM0) hmax zero_le_one hME
  · rcases le_total u x with h2 | h2
    · have hL := L_mono h1 h2
      calc Real.exp (A * L u) ≤ Real.exp (A * L x) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hL hA)
        _ = 1 * Real.exp (A * L x) * 1 := by ring
        _ ≤ M * Real.exp (A * L x) * max 1 ((u / x) ^ (1 / 2 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hM1 (Real.exp_pos _).le) hmax zero_le_one hME
    · have hd : 0 ≤ Real.log u - Real.log x := sub_nonneg.mpr (Real.log_le_log hx0 h2)
      have hll : 2 * A ≤ Real.log (Real.log x) := by
        have h3 : Real.exp (max (2 * A) 1) ≤ Real.log x := by
          rw [Real.le_log_iff_exp_le hx0]; exact hx
        have h4 : max (2 * A) 1 ≤ Real.log (Real.log x) := by
          rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) h3)]; exact h3
        exact (le_max_left _ _).trans h4
      have hllpos := loglog_pos hx3
      have hsub := L_sub_le hx3 h2
      have hkey : A * L u ≤ A * L x + (Real.log u - Real.log x) * (1 / 2) := by
        have h5 : A * ((Real.log u - Real.log x) / Real.log (Real.log x))
            ≤ (Real.log u - Real.log x) * (1 / 2) := by
          rw [← mul_div_assoc, div_le_iff₀ hllpos]
          nlinarith [mul_nonneg hd (sub_nonneg.mpr hll)]
        nlinarith [mul_le_mul_of_nonneg_left hsub hA]
      have hpow : (u / x) ^ (1 / 2 : ℝ) = Real.exp ((Real.log u - Real.log x) * (1 / 2)) := by
        rw [Real.rpow_def_of_pos (div_pos hu0 hx0), Real.log_div hu0.ne' hx0.ne']
      calc Real.exp (A * L u) ≤ Real.exp (A * L x + (Real.log u - Real.log x) * (1 / 2)) :=
            Real.exp_le_exp.mpr hkey
        _ = 1 * Real.exp (A * L x) * (u / x) ^ (1 / 2 : ℝ) := by rw [Real.exp_add, hpow, one_mul]
        _ ≤ M * Real.exp (A * L x) * max 1 ((u / x) ^ (1 / 2 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hM1 (Real.exp_pos _).le) (le_max_right _ _)
              (by positivity) hME

/-- Littlewood's bound for ζ^k, in a form valid for all real t and uniform for x ≥ x₀. -/
lemma zeta_pow_le (hLW : Iface.LittlewoodBound) (k : ℕ) :
    ∃ A x₀ M : ℝ, 0 ≤ A ∧ Real.exp (Real.exp 1) ≤ x₀ ∧ 0 ≤ M ∧ ∀ x : ℝ, x₀ ≤ x → ∀ t : ℝ,
      ‖riemannZeta (1 / 2 + t * I)‖ ^ k ≤
        M * Real.exp (A * L x) * max 1 (((1 + |t|) / x) ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC⟩ := hLW
  have hA : (0 : ℝ) ≤ k * |C| := by positivity
  obtain ⟨x₀, M, hx₀, hM1, hM⟩ := exp_L_le hA
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-3 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    continuous_zeta_line.continuousOn
  have hBk : 0 ≤ |B| ^ k := by positivity
  have hM0 : 0 ≤ M := by linarith
  refine ⟨k * |C|, x₀, M + |B| ^ k, hA, hx₀, by linarith, fun x hx t ↦ ?_⟩
  have hx3 : 3 ≤ x := three_le_exp_exp.trans (hx₀.trans hx)
  have hx0 : 0 < x := by linarith
  have hEx : 1 ≤ Real.exp (↑k * |C| * L x) := Real.one_le_exp (mul_nonneg hA (L_pos hx3).le)
  have hmax : (1 : ℝ) ≤ max 1 (((1 + |t|) / x) ^ (1 / 2 : ℝ)) := le_max_left _ _
  have hE0 : 0 ≤ Real.exp (↑k * |C| * L x) := (Real.exp_pos _).le
  rcases le_or_gt 3 |t| with ht | ht
  · have h1 : ‖riemannZeta (1 / 2 + t * I)‖ ≤ Real.exp (|C| * L |t|) := by
      refine (hC t ht).trans (Real.exp_le_exp.mpr ?_)
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self C) (L_pos ht).le
    have h2 : ‖riemannZeta (1 / 2 + t * I)‖ ^ k ≤ Real.exp (k * |C| * L |t|) := by
      rw [mul_assoc, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 k
    have h3 := hM x hx |t| ht
    have h4 : max 1 ((|t| / x) ^ (1 / 2 : ℝ)) ≤ max 1 (((1 + |t|) / x) ^ (1 / 2 : ℝ)) :=
      max_le_max le_rfl (Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right (by linarith) hx0.le) (by norm_num))
    calc ‖riemannZeta (1 / 2 + t * I)‖ ^ k ≤ Real.exp (k * |C| * L |t|) := h2
      _ ≤ M * Real.exp (↑k * |C| * L x) * max 1 ((|t| / x) ^ (1 / 2 : ℝ)) := h3
      _ ≤ M * Real.exp (↑k * |C| * L x) * max 1 (((1 + |t|) / x) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h4 (mul_nonneg hM0 hE0)
      _ ≤ (M + |B| ^ k) * Real.exp (↑k * |C| * L x) * max 1 (((1 + |t|) / x) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hE0)
            (le_trans zero_le_one hmax)
  · have htm : t ∈ Set.Icc (-3 : ℝ) 3 := by rw [abs_lt] at ht; exact ⟨ht.1.le, ht.2.le⟩
    have h1 : ‖riemannZeta (1 / 2 + t * I)‖ ^ k ≤ |B| ^ k :=
      pow_le_pow_left₀ (norm_nonneg _) ((hB t htm).trans (le_abs_self B)) k
    calc ‖riemannZeta (1 / 2 + t * I)‖ ^ k ≤ |B| ^ k := h1
      _ = |B| ^ k * 1 * 1 := by ring
      _ ≤ (M + |B| ^ k) * Real.exp (↑k * |C| * L x) * max 1 (((1 + |t|) / x) ^ (1 / 2 : ℝ)) :=
          mul_le_mul (mul_le_mul (by linarith) hEx zero_le_one (by linarith)) hmax zero_le_one
            (mul_nonneg (by linarith) hE0)

end Sharp

open Sharp in
/-- (LW2) Littlewood's bound implies the Lindelöf hypothesis. -/
theorem lindelofOfLittlewood : Iface.LindelofOfLittlewood := by
  rintro ⟨C, hC⟩ ε hε
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -(max 3 (Real.exp (Real.exp (|C| / ε)))))
    (b := max 3 (Real.exp (Real.exp (|C| / ε))))).exists_bound_of_continuousOn
    continuous_zeta_line.continuousOn
  refine ⟨1 + |B|, fun t ht ↦ ?_⟩
  have hpow : 1 ≤ |t| ^ ε := Real.one_le_rpow ht hε.le
  rcases le_or_gt (max 3 (Real.exp (Real.exp (|C| / ε)))) |t| with h | h
  · have h3 : 3 ≤ |t| := (le_max_left _ _).trans h
    have hT : Real.exp (Real.exp (|C| / ε)) ≤ |t| := (le_max_right _ _).trans h
    have ht0 : 0 < |t| := by linarith
    have hlog : 0 < Real.log |t| := by linarith [one_lt_log h3]
    have hll : |C| / ε ≤ Real.log (Real.log |t|) := by
      rw [Real.le_log_iff_exp_le hlog, Real.le_log_iff_exp_le ht0]
      exact hT
    have hllpos := loglog_pos h3
    have h1 : |C| ≤ Real.log (Real.log |t|) * ε := by rwa [div_le_iff₀ hε] at hll
    calc ‖riemannZeta (1 / 2 + t * I)‖
        ≤ Real.exp (C * Real.log |t| / Real.log (Real.log |t|)) := hC t h3
      _ ≤ Real.exp (Real.log |t| * ε) := by
          apply Real.exp_le_exp.mpr
          rw [div_le_iff₀ hllpos]
          nlinarith [mul_le_mul_of_nonneg_right ((le_abs_self C).trans h1) hlog.le]
      _ = |t| ^ ε := by rw [Real.rpow_def_of_pos ht0]
      _ ≤ (1 + |B|) * |t| ^ ε := by nlinarith [abs_nonneg B]
  · have htm : t ∈ Set.Icc (-(max 3 (Real.exp (Real.exp (|C| / ε)))))
        (max 3 (Real.exp (Real.exp (|C| / ε)))) := by
      rw [abs_lt] at h; exact ⟨h.1.le, h.2.le⟩
    calc ‖riemannZeta (1 / 2 + t * I)‖ ≤ B := hB t htm
      _ ≤ |B| := le_abs_self B
      _ ≤ (1 + |B|) * |t| ^ ε := by nlinarith [abs_nonneg B]

end Piltz
