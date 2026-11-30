/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib

/-!
# The kernel of the smoothed Perron formula

For `u > 0`:
`∫ y, u^(-(2+iy)) (1/(2+iy) - 1/(3+iy)) dy = 2π · max(1 - u, 0)`.

This is Mellin inversion (Mathlib `mellinInv_mellin_eq`) applied to the tent function
`u ↦ max(1 - u, 0)`, whose Mellin transform is `1/s - 1/(s+1) = 1/(s(s+1))` for `Re s > 0`.

Uses only Mathlib (Apache-2.0); nothing copied.
-/

namespace Piltz.Perron

open Complex MeasureTheory Set

/-- The tent function `u ↦ max(1 - u, 0)`, complex valued. -/
noncomputable def tent (u : ℝ) : ℂ := ((max (1 - u) 0 : ℝ) : ℂ)

lemma continuous_tent : Continuous tent :=
  Complex.continuous_ofReal.comp ((continuous_const.sub continuous_id).max continuous_const)

lemma tent_eq_indicator {u : ℝ} (hu : 0 < u) :
    tent u = indicator (Ioc 0 1) (fun _ => (1 : ℂ)) u
      - indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ (1 : ℂ)) u := by
  unfold tent
  by_cases h : u ≤ 1
  · have hm : u ∈ Ioc (0 : ℝ) 1 := ⟨hu, h⟩
    rw [indicator_of_mem hm, indicator_of_mem hm, max_eq_left (by linarith)]
    simp
  · have hm : u ∉ Ioc (0 : ℝ) 1 := fun hh => h hh.2
    rw [indicator_of_notMem hm, indicator_of_notMem hm, max_eq_right (by linarith)]
    simp

lemma ne_zero_of_re_pos {s : ℂ} (h : 0 < s.re) : s ≠ 0 := by
  rintro rfl
  simp at h

lemma one_div_sub_one_div {s : ℂ} (hs : 0 < s.re) : 1 / s - 1 / (s + 1) = 1 / (s * (s + 1)) := by
  have h1 : s ≠ 0 := ne_zero_of_re_pos hs
  have h2 : s + 1 ≠ 0 := ne_zero_of_re_pos (by simp; linarith)
  rw [div_sub_div _ _ h1 h2]
  congr 1
  ring

/-- `1 + (Im s)² ≤ |s (s+1)|` for `Re s ≥ 1`. -/
lemma one_add_sq_le_norm {s : ℂ} (h : 1 ≤ s.re) : 1 + s.im ^ 2 ≤ ‖s * (s + 1)‖ := by
  have h1 : 1 + s.im ^ 2 ≤ ‖s‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
  have h2 : 1 + s.im ^ 2 ≤ ‖s + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
  rw [norm_mul]
  have h3 : (1 + s.im ^ 2) ^ 2 ≤ (‖s‖ * ‖s + 1‖) ^ 2 := by
    rw [mul_pow]
    calc (1 + s.im ^ 2) ^ 2 = (1 + s.im ^ 2) * (1 + s.im ^ 2) := by ring
      _ ≤ ‖s‖ ^ 2 * ‖s + 1‖ ^ 2 := mul_le_mul h1 h2 (by positivity) (by positivity)
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h3

/-- `|1/(s(s+1))| ≤ 1/(1 + (Im s)²)` for `Re s ≥ 1`. -/
lemma norm_one_div_le {s : ℂ} (h : 1 ≤ s.re) : ‖1 / (s * (s + 1))‖ ≤ (1 + s.im ^ 2)⁻¹ := by
  rw [one_div, norm_inv]
  exact inv_anti₀ (by positivity) (one_add_sq_le_norm h)

/-- The Mellin transform of the tent function. -/
lemma hasMellin_tent {s : ℂ} (hs : 0 < s.re) : HasMellin tent s (1 / s - 1 / (s + 1)) := by
  have h1 := hasMellin_one_Ioc hs
  have h2 := hasMellin_cpow_Ioc 1 (s := s) (by simp; linarith)
  have h3 := hasMellin_sub h1.1 h2.1
  rw [h1.2, h2.2] at h3
  have hcongr : EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • tent t)
      (fun t : ℝ => (t : ℂ) ^ (s - 1) • (indicator (Ioc 0 1) (fun _ => (1 : ℂ)) t
        - indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ (1 : ℂ)) t)) (Ioi 0) := by
    intro t ht
    simp only [tent_eq_indicator (mem_Ioi.mp ht)]
  exact ⟨(integrableOn_congr_fun hcongr measurableSet_Ioi).mpr h3.1,
    by rw [← h3.2]; exact setIntegral_congr_fun measurableSet_Ioi hcongr⟩

/-- `y ↦ 1/(s(s+1))`, `s = 2 + iy`, is integrable. -/
lemma integrable_inv_mul (σ : ℝ) (hσ : 1 ≤ σ) :
    Integrable (fun y : ℝ => 1 / (((σ : ℂ) + y * I) * ((σ : ℂ) + y * I + 1))) := by
  refine Integrable.mono' integrable_inv_one_add_sq
    (by fun_prop : Measurable _).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  have := norm_one_div_le (s := (σ : ℂ) + y * I) (by simpa using hσ)
  simpa using this

lemma verticalIntegrable_mellin_tent : Complex.VerticalIntegrable (mellin tent) 2 := by
  unfold Complex.VerticalIntegrable
  refine (integrable_inv_mul 2 (by norm_num)).congr (Filter.Eventually.of_forall fun y => ?_)
  have hs : 0 < (((2 : ℝ) : ℂ) + y * I).re := by simp
  simp only [(hasMellin_tent hs).2, one_div_sub_one_div hs]

/-- The kernel of the smoothed Perron formula on the line `Re s = 2`. -/
theorem kernel_integral {u : ℝ} (hu : 0 < u) :
    ∫ y : ℝ, (u : ℂ) ^ (-((2 : ℂ) + y * I)) * (1 / (((2 : ℂ) + y * I) * ((2 : ℂ) + y * I + 1)))
      = 2 * Real.pi * tent u := by
  have h := mellinInv_mellin_eq 2 tent hu (hasMellin_tent (s := ((2 : ℝ) : ℂ)) (by simp)).1
    verticalIntegrable_mellin_tent continuous_tent.continuousAt
  unfold mellinInv at h
  have hm : ∀ y : ℝ, mellin tent (((2 : ℝ) : ℂ) + y * I)
      = 1 / (((2 : ℂ) + y * I) * ((2 : ℂ) + y * I + 1)) := fun y => by
    have hs : 0 < (((2 : ℝ) : ℂ) + y * I).re := by simp
    rw [(hasMellin_tent hs).2, one_div_sub_one_div hs]
    simp
  simp only [hm, Complex.real_smul, smul_eq_mul] at h
  simp only [Complex.ofReal_ofNat] at h
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have key : ∀ Z : ℂ, Z = 2 * Real.pi * (((1 / (2 * Real.pi) : ℝ) : ℂ) * Z) := fun Z => by
    push_cast
    field_simp
  rw [← h]
  exact key _

end Piltz.Perron
