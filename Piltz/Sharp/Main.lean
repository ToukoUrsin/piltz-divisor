/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.

Littlewood's bound ⟹ Δ_k(x) ≪ x^(1/2) exp(C log x/log log x): the assembly of Piltz/Assembly.lean with the
sharp error integral of Piltz/Sharp/Error.lean. The assembly step is adapted from Piltz/Assembly.lean (this project).
Only Mathlib (Apache-2.0) is used; no third-party code is copied.
-/
import Piltz.Sharp.Error
import Piltz.Assembly
import Piltz.Residue.Main
import Piltz.Perron.Main
import Piltz.Sanity.Dk
import Piltz.Strip.Main
import Piltz.Shift.Main

namespace Piltz

open Complex

namespace Sharp

lemma summatory_mono (k : ℕ) {x y : ℝ} (h : x ≤ y) : summatory k x ≤ summatory k y := by
  unfold summatory
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor h)) fun _ _ _ ↦ Nat.cast_nonneg _

/-- The main term is bounded on [3, X]. -/
lemma mainTerm_bdd (k : ℕ) (X : ℝ) : ∃ K : ℝ, ∀ x : ℝ, 3 ≤ x → x ≤ X → |mainTerm k x| ≤ K := by
  have hc : ContinuousOn (fun x : ℝ ↦ x * (mainPoly k).eval (Real.log x)) (Set.Icc 3 X) :=
    continuousOn_id.mul ((mainPoly k).continuous.comp_continuousOn
      (Real.continuousOn_log.mono fun x hx ↦ by
        have : (3 : ℝ) ≤ x := hx.1
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith))
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨K, fun x h3 hX ↦ ?_⟩
  rw [mainTerm_eq k (by linarith), ← Real.norm_eq_abs]
  exact hK x ⟨h3, hX⟩

lemma log_sq_le {v : ℝ} (hv : 1 ≤ v) : Real.log v * Real.log v ≤ 4 * v := by
  have hs1 : 1 ≤ √v := Real.one_le_sqrt.mpr hv
  have hs2 : √v * √v = v := Real.mul_self_sqrt (by linarith)
  have h1 : Real.log v = 2 * Real.log (√v) := by rw [Real.log_sqrt (by linarith)]; ring
  have h2 : Real.log (√v) ≤ √v - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h0 : 0 ≤ Real.log (√v) := Real.log_nonneg hs1
  rw [h1]
  nlinarith [mul_le_mul h2 h2 h0 (by linarith : (0 : ℝ) ≤ √v - 1)]

/-- 1 + log x ≤ exp(5 L(x)) for x ≥ 3. -/
lemma log_le_exp_L {x : ℝ} (hx : 3 ≤ x) : 1 + Real.log x ≤ Real.exp (5 * L x) := by
  have hv : 1 < Real.log x := one_lt_log hx
  have hl : 0 < Real.log (Real.log x) := loglog_pos hx
  have h3 := log_sq_le hv.le
  have h4 : Real.log (Real.log x) ≤ 4 * L x := by
    unfold L
    rw [← mul_div_assoc, le_div_iff₀ hl]
    exact h3
  have h5 : (2 : ℝ) ≤ Real.exp (L x) :=
    Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr (one_le_L hx))
  calc 1 + Real.log x ≤ 2 * Real.log x := by linarith
    _ = 2 * Real.exp (Real.log (Real.log x)) := by rw [Real.exp_log (by linarith)]
    _ ≤ Real.exp (L x) * Real.exp (4 * L x) :=
        mul_le_mul h5 (Real.exp_le_exp.mpr h4) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (5 * L x) := by rw [← Real.exp_add]; congr 1; ring

/-- The assembly step (as in Piltz.piltzOfLindelof_of): for x ≥ 2, |Δ_k(x)| ≤ 2 C x^(1/2) + E whenever E bounds the
change of the critical-line integral at x and at x - 1. -/
lemma abs_Delta_le (hS : Iface.ContourShift) (hSB : StripBound) (k : ℕ) :
    ∃ CM : ℝ, 0 ≤ CM ∧ ∀ x : ℝ, 2 ≤ x → ∀ E : ℝ,
      ‖vint (G k (x + 1)) (1 / 2) - vint (G k x) (1 / 2)‖ ≤ E →
      ‖vint (G k (x - 1 + 1)) (1 / 2) - vint (G k (x - 1)) (1 / 2)‖ ≤ E →
      |Delta k x| ≤ 2 * CM * x ^ (1 / 2 : ℝ) + E := by
  have hP : Iface.PerronSmooth := perronSmooth dkLSeries
  have hR : Iface.MainTermReal := mainTermReal
  obtain ⟨CM, hCM⟩ := mainDiff k
  have hA : ∀ x : ℝ, 0 < x →
      (A1 k x : ℂ) = M1C k x + (2 * Real.pi : ℂ)⁻¹ * vint (G k x) (1 / 2) := fun x hx ↦ by
    rw [hP k x hx, hS hSB k x hx]
  have h2pi : ‖(2 * Real.pi : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    have : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by simp [abs_of_pos Real.pi_pos]
    rw [this]
    have := Real.pi_gt_three
    exact inv_le_one_of_one_le₀ (by linarith)
  have hstep : ∀ y : ℝ, 1 ≤ y → ∀ E : ℝ,
      ‖vint (G k (y + 1)) (1 / 2) - vint (G k y) (1 / 2)‖ ≤ E →
      |A1 k (y + 1) - A1 k y - mainTerm k y| ≤ CM * y ^ (1 / 2 : ℝ) + E := by
    intro y hy E hE
    have hy0 : 0 < y := by linarith
    have e : ((A1 k (y + 1) - A1 k y - mainTerm k y : ℝ) : ℂ)
        = (M1C k (y + 1) - M1C k y - mainTermC k y)
          + (2 * Real.pi : ℂ)⁻¹ * (vint (G k (y + 1)) (1 / 2) - vint (G k y) (1 / 2)) := by
      have hmt : ((mainTerm k y : ℝ) : ℂ) = mainTermC k y := by
        apply Complex.ext
        · simp [mainTerm]
        · simp [hR k y hy0]
      push_cast
      rw [hA (y + 1) (by linarith), hA y hy0, hmt]
      ring
    have hn : ‖((A1 k (y + 1) - A1 k y - mainTerm k y : ℝ) : ℂ)‖
        ≤ CM * y ^ (1 / 2 : ℝ) + E := by
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add (hCM y hy).1 ?_)
      rw [norm_mul]
      calc ‖(2 * Real.pi : ℂ)⁻¹‖ * ‖vint (G k (y + 1)) (1 / 2) - vint (G k y) (1 / 2)‖
          ≤ 1 * ‖vint (G k (y + 1)) (1 / 2) - vint (G k y) (1 / 2)‖ :=
            mul_le_mul_of_nonneg_right h2pi (norm_nonneg _)
        _ ≤ E := by rw [one_mul]; exact hE
    rwa [Complex.norm_real, Real.norm_eq_abs] at hn
  have hmstep : ∀ y : ℝ, 1 ≤ y → |mainTerm k (y + 1) - mainTerm k y| ≤ CM * y ^ (1 / 2 : ℝ) := by
    intro y hy
    have := (hCM y hy).2
    have h2 : |(mainTermC k (y + 1) - mainTermC k y).re| ≤ ‖mainTermC k (y + 1) - mainTermC k y‖ :=
      Complex.abs_re_le_norm _
    simp only [Complex.sub_re] at h2
    exact h2.trans this
  have hCM0 : 0 ≤ CM := by
    have := (norm_nonneg _).trans (hCM 1 le_rfl).2
    simpa using this
  refine ⟨CM, hCM0, fun x hx E hE1 hE2 ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  rw [abs_le]
  constructor
  · have hy1 : 1 ≤ x - 1 := by linarith
    have hD : A1 k (x - 1 + 1) - A1 k (x - 1) ≤ summatory k (x - 1 + 1) :=
      A1_diff_le_summatory k (by linarith)
    have h1 := (abs_le.mp (hstep (x - 1) hy1 E hE2)).1
    have h3 := (abs_le.mp (hmstep (x - 1) hy1)).2
    rw [sub_add_cancel] at hD h1 h3
    have hyx : (x - 1) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    unfold Delta
    nlinarith [mul_le_mul_of_nonneg_left hyx hCM0]
  · have hD := summatory_le_A1_diff k (x := x) hx0.le
    have h1 := (abs_le.mp (hstep x (by linarith) E hE1)).2
    have hpos : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
    unfold Delta
    nlinarith [mul_nonneg hCM0 hpos]

end Sharp

open Sharp in
/-- (LW3) Littlewood's bound gives Δ_k(x) ≪ x^(1/2) exp(C log x / log log x), given the contour shift. -/
theorem piltzOfLittlewood_of (hS : Iface.ContourShift) : Iface.PiltzOfLittlewood := by
  intro hLW k _
  have hL : LindelofHypothesis := lindelofOfLittlewood hLW
  have hSB : StripBound := stripOfLindelof hL
  obtain ⟨CM, hCM0, hCM⟩ := abs_Delta_le hS hSB k
  obtain ⟨A, x₀, M, hA, hx₀, hM0, hM⟩ := errorDiff_sharp hLW k
  obtain ⟨K, hK⟩ := mainTerm_bdd k (x₀ + 1)
  have hx₀3 : 3 ≤ x₀ := three_le_exp_exp.trans hx₀
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 3 le_rfl (by linarith))
  have hS0 : 0 ≤ summatory k (x₀ + 1) := summatory_nonneg k _
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * CM + M + 1 := ⟨_, rfl⟩
  have hc1 : 1 ≤ c := by linarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = summatory k (x₀ + 1) + K + 1 := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by linarith
  refine ⟨Real.log c + A + 5 + Real.log D, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ L x := one_le_L hx
  have hlogc : 0 ≤ Real.log c := Real.log_nonneg hc1
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD1
  have hx12 : 1 ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hs0 : 0 ≤ x ^ (1 / 2 : ℝ) := by linarith
  rw [mul_div_assoc]
  change |Delta k x| ≤ x ^ (1 / 2 : ℝ) * Real.exp ((Real.log c + A + 5 + Real.log D) * L x)
  rcases le_or_gt (x₀ + 1) x with h | h
  · have hlogx : 1 < Real.log x := one_lt_log hx
    have hE1 := hM x (by linarith)
    have hE2' := hM (x - 1) (by linarith)
    have hLm : L (x - 1) ≤ L x := L_mono (by linarith) (by linarith)
    have hE2 : ‖vint (G k (x - 1 + 1)) (1 / 2) - vint (G k (x - 1)) (1 / 2)‖ ≤
        M * Real.exp (A * L x) * x ^ (1 / 2 : ℝ) * (1 + Real.log x) := by
      refine hE2'.trans ?_
      have ha : Real.exp (A * L (x - 1)) ≤ Real.exp (A * L x) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hLm hA)
      have hb : (x - 1) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      have hd : 1 + Real.log (x - 1) ≤ 1 + Real.log x := by
        linarith [Real.log_le_log (by linarith : (0 : ℝ) < x - 1) (by linarith : x - 1 ≤ x)]
      have hd0 : 0 ≤ 1 + Real.log (x - 1) := by
        linarith [one_lt_log (by linarith : (3 : ℝ) ≤ x - 1)]
      have hb0 : 0 ≤ (x - 1) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ha hM0) hb hb0
        (mul_nonneg hM0 (Real.exp_pos _).le)) hd hd0
        (mul_nonneg (mul_nonneg hM0 (Real.exp_pos _).le) hs0)
    have hmain := hCM x (by linarith) _ hE1 hE2
    have hEx : 1 ≤ Real.exp (A * L x) := Real.one_le_exp (mul_nonneg hA (by linarith))
    have hlg := log_le_exp_L hx
    have hT1 : 1 ≤ Real.exp (A * L x) * (1 + Real.log x) := by nlinarith
    have hstep1 : 2 * CM * x ^ (1 / 2 : ℝ) +
        M * Real.exp (A * L x) * x ^ (1 / 2 : ℝ) * (1 + Real.log x)
        ≤ x ^ (1 / 2 : ℝ) * (c * Real.exp (A * L x) * (1 + Real.log x)) := by
      have e1 : M * Real.exp (A * L x) * x ^ (1 / 2 : ℝ) * (1 + Real.log x)
          = M * x ^ (1 / 2 : ℝ) * (Real.exp (A * L x) * (1 + Real.log x)) := by ring
      have e2 : x ^ (1 / 2 : ℝ) * (c * Real.exp (A * L x) * (1 + Real.log x))
          = x ^ (1 / 2 : ℝ) * c * (Real.exp (A * L x) * (1 + Real.log x)) := by ring
      rw [e1, e2, hc]
      generalize Real.exp (A * L x) * (1 + Real.log x) = T at hT1 ⊢
      nlinarith [mul_nonneg (mul_nonneg hCM0 hs0) (sub_nonneg.mpr hT1),
        mul_nonneg hs0 (le_trans zero_le_one hT1)]
    have hcexp : c ≤ Real.exp (Real.log c * L x) := by
      calc c = Real.exp (Real.log c) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp (Real.log c * L x) :=
            Real.exp_le_exp.mpr (le_mul_of_one_le_right hlogc hL1)
    calc |Delta k x| ≤ 2 * CM * x ^ (1 / 2 : ℝ) +
          M * Real.exp (A * L x) * x ^ (1 / 2 : ℝ) * (1 + Real.log x) := hmain
      _ ≤ x ^ (1 / 2 : ℝ) * (c * Real.exp (A * L x) * (1 + Real.log x)) := hstep1
      _ ≤ x ^ (1 / 2 : ℝ) *
          (Real.exp (Real.log c * L x) * Real.exp (A * L x) * Real.exp (5 * L x)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul_of_nonneg_right hcexp (Real.exp_pos _).le) hlg (by linarith)
              (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)) hs0
      _ = x ^ (1 / 2 : ℝ) * Real.exp ((Real.log c + A + 5) * L x) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ ≤ x ^ (1 / 2 : ℝ) * Real.exp ((Real.log c + A + 5 + Real.log D) * L x) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (by linarith) (by linarith))) hs0
  · have h1 : |mainTerm k x| ≤ K := hK x hx h.le
    have h2 : summatory k x ≤ summatory k (x₀ + 1) := summatory_mono k h.le
    have h3 : 0 ≤ summatory k x := summatory_nonneg k x
    have hDel : |Delta k x| ≤ D := by
      unfold Delta
      have := abs_le.mp h1
      rw [abs_le]
      constructor <;> linarith
    have hDexp : D ≤ Real.exp ((Real.log c + A + 5 + Real.log D) * L x) := by
      calc D = Real.exp (Real.log D) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp ((Real.log c + A + 5 + Real.log D) * L x) :=
            Real.exp_le_exp.mpr
              (le_trans (by linarith) (le_mul_of_one_le_right (by linarith) hL1))
    calc |Delta k x| ≤ D := hDel
      _ ≤ 1 * Real.exp ((Real.log c + A + 5 + Real.log D) * L x) := by rw [one_mul]; exact hDexp
      _ ≤ x ^ (1 / 2 : ℝ) * Real.exp ((Real.log c + A + 5 + Real.log D) * L x) :=
          mul_le_mul_of_nonneg_right hx12 (Real.exp_pos _).le

/-- (LW3) Littlewood's bound gives Δ_k(x) ≪ x^(1/2) exp(C log x / log log x). -/
theorem piltzOfLittlewood : Iface.PiltzOfLittlewood := piltzOfLittlewood_of contourShift

end Piltz
