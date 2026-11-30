/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Piltz.Interfaces
import Piltz.Shift.Rect
import Piltz.Shift.Bounds

/-!
# Shifting the line of integration from `Re s = 2` to `Re s = 1/2`

`Piltz.contourShift : Piltz.Iface.ContourShift`: under `StripBound`,
`(2π)⁻¹ ∫ G k x (2 + it) dt = M1C k x + (2π)⁻¹ ∫ G k x (1/2 + it) dt`.

The boundary integral of `G k x` over the rectangle `[1/2, 2] × [-T, T]` equals the circle integral over
`|s - 1| = 1/2` (`Piltz.Shift.rect_eq_circle_G`, from `Piltz/Shift/Rect.lean`); as `T → ∞` the horizontal
sides vanish and the vertical sides converge to the absolutely convergent line integrals
(`Piltz/Shift/Bounds.lean`).
-/

namespace Piltz.Shift

open Complex MeasureTheory Set Filter Topology Metric
open scoped Interval

/-- Rectangle = circle for `G k x`: the boundary integral over `[1/2, 2] × [-T, T]` equals
`∮_{|s - 1| = 1/2} G k x`. -/
theorem rect_eq_circle_G (k : ℕ) {x : ℝ} (hx : 0 < x) {T : ℝ} (hT : 0 < T) :
    (∫ σ : ℝ in (1 / 2 : ℝ)..2, G k x (σ + ((-T : ℝ) : ℂ) * I))
      - (∫ σ : ℝ in (1 / 2 : ℝ)..2, G k x (σ + (T : ℂ) * I))
      + I • (∫ y : ℝ in (-T)..T, G k x (((2 : ℝ) : ℂ) + y * I))
      - I • (∫ y : ℝ in (-T)..T, G k x (((1 / 2 : ℝ) : ℂ) + y * I))
      = ∮ s in C(1, 1 / 2), G k x s := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hrect : [[(1 / 2 : ℝ), 2]] ×ℂ [[-T, T]] ⊆ {s : ℂ | 0 < s.re} := by
    intro s hs
    have h := (mem_reProdIm.mp hs).1
    rw [uIcc_of_le (by norm_num)] at h
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) h.1
  have hdisc : closedBall (1 : ℂ) (1 / 2) ⊆ {s : ℂ | 0 < s.re} := by
    intro s hs
    rw [mem_closedBall, dist_eq_norm] at hs
    have h1 := (abs_le.mp ((Complex.abs_re_le_norm (s - 1)).trans hs)).1
    have h2 : (s - 1).re = s.re - 1 := by simp
    rw [h2] at h1
    show 0 < s.re
    linarith
  have c1 : (⟨1 / 2, -T⟩ : ℂ).re < (1 : ℂ).re := by simp; norm_num
  have c2 : (1 : ℂ).re < (⟨2, T⟩ : ℂ).re := by simp
  have c3 : (⟨1 / 2, -T⟩ : ℂ).im < (1 : ℂ).im := by simpa using hT
  have c4 : (1 : ℂ).im < (⟨2, T⟩ : ℂ).im := by simpa using hT
  have key := rectInt_eq_circleIntegral_of_pole hU (c := 1) (z := ⟨1 / 2, -T⟩) (w := ⟨2, T⟩)
    (r := 1 / 2) (by norm_num) hrect hdisc c1 c2 c3 c4 k (differentiableOn_Hnum k hx)
  have hS : SidesIn ⟨1 / 2, -T⟩ ⟨2, T⟩ ({s : ℂ | 0 < s.re} \ {1}) :=
    sidesIn_of_rect (c := (1 : ℂ)) (z := ⟨1 / 2, -T⟩) (w := ⟨2, T⟩) hrect c1 c2 c3 c4
  have hEq : EqOn (G k x) (fun s ↦ Hnum k x s / (s - 1) ^ k) ({s : ℂ | 0 < s.re} \ {1}) :=
    fun s hs ↦ G_eq_Hnum_div hs.2
  have e1 := rectInt_congr hS hEq
  have e2 : (∮ s in C(1, 1 / 2), G k x s) = ∮ s in C(1, 1 / 2), Hnum k x s / (s - 1) ^ k :=
    circleIntegral.integral_congr (by norm_num)
      (fun s hs ↦ G_eq_Hnum_div (ne_of_mem_sphere hs (by norm_num)))
  rw [e2, ← key, ← e1]
  rfl

/-- The contour shift before normalisation: `i ∫_{(2)} G − i ∫_{(1/2)} G = ∮_{|s-1|=1/2} G`. -/
theorem contourShift_aux (hSB : StripBound) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    I • vint (G k x) 2 - I • vint (G k x) (1 / 2) = ∮ s in C(1, 1 / 2), G k x s := by
  have i2 := integrable_G_line hSB k hx (σ := 2) (by norm_num) le_rfl (by norm_num)
  have i1 := integrable_G_line hSB k hx (σ := 1 / 2) le_rfl (by norm_num) (by norm_num)
  have t2 : Tendsto (fun T : ℝ ↦ ∫ y : ℝ in (-T)..T, G k x (((2 : ℝ) : ℂ) + y * I)) atTop
      (𝓝 (vint (G k x) 2)) :=
    intervalIntegral_tendsto_integral i2 tendsto_neg_atTop_atBot tendsto_id
  have t1 : Tendsto (fun T : ℝ ↦ ∫ y : ℝ in (-T)..T, G k x (((1 / 2 : ℝ) : ℂ) + y * I)) atTop
      (𝓝 (vint (G k x) (1 / 2))) :=
    intervalIntegral_tendsto_integral i1 tendsto_neg_atTop_atBot tendsto_id
  obtain ⟨B, hB0, hB⟩ := norm_hside_le hSB k hx
  have hJ : Tendsto (fun T : ℝ ↦ B * (1 + T ^ 2) ^ (-(3 / 4) : ℝ)) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
      (tendsto_atTop_add_const_left atTop (1 : ℝ) (tendsto_pow_atTop (α := ℝ) two_ne_zero))).const_mul B
    rw [mul_zero] at h
    exact h
  have ht : Tendsto (fun T : ℝ ↦ ∫ σ : ℝ in (1 / 2 : ℝ)..2, G k x (σ + (T : ℂ) * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hJ
    filter_upwards [eventually_ge_atTop 1] with T hT
    exact hB T (hT.trans (le_abs_self T))
  have hb : Tendsto (fun T : ℝ ↦ ∫ σ : ℝ in (1 / 2 : ℝ)..2, G k x (σ + ((-T : ℝ) : ℂ) * I)) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hJ
    filter_upwards [eventually_ge_atTop 1] with T hT
    have h := hB (-T) (by rw [abs_neg]; exact hT.trans (le_abs_self T))
    rwa [neg_sq] at h
  have hlim := ((hb.sub ht).add (t2.const_smul I)).sub (t1.const_smul I)
  have hconst : Tendsto (fun T : ℝ ↦
      (∫ σ : ℝ in (1 / 2 : ℝ)..2, G k x (σ + ((-T : ℝ) : ℂ) * I))
      - (∫ σ : ℝ in (1 / 2 : ℝ)..2, G k x (σ + (T : ℂ) * I))
      + I • (∫ y : ℝ in (-T)..T, G k x (((2 : ℝ) : ℂ) + y * I))
      - I • (∫ y : ℝ in (-T)..T, G k x (((1 / 2 : ℝ) : ℂ) + y * I))) atTop
      (𝓝 (∮ s in C(1, 1 / 2), G k x s)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    exact (rect_eq_circle_G k hx hT).symm
  have h := tendsto_nhds_unique hlim hconst
  rw [sub_zero, zero_add] at h
  exact h

lemma shift_alg (a v2 v1 : ℂ) : (a * I)⁻¹ * (I * v2 - I * v1) = a⁻¹ * (v2 - v1) := by
  rw [mul_inv, mul_assoc, ← mul_sub, inv_mul_cancel_left₀ I_ne_zero]

end Piltz.Shift

namespace Piltz

open Complex MeasureTheory

/-- Under `StripBound`, `G k x` is absolutely integrable on the line `Re s = 1/2`. -/
theorem integrable_G_half_of_strip (hSB : StripBound) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    Integrable (fun t : ℝ ↦ G k x (1 / 2 + t * I)) := by
  have h := Shift.integrable_G_line hSB k hx (σ := 1 / 2) le_rfl (by norm_num) (by norm_num)
  simpa only [ofReal_div, ofReal_one, ofReal_ofNat] using h

/-- Under `StripBound`, `G k x` is absolutely integrable on the line `Re s = 2`. -/
theorem integrable_G_two_of_strip (hSB : StripBound) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    Integrable (fun t : ℝ ↦ G k x (2 + t * I)) := by
  have h := Shift.integrable_G_line hSB k hx (σ := 2) (by norm_num) le_rfl (by norm_num)
  simpa only [ofReal_ofNat] using h

/-- (S) Shifting the line of integration from `Re s = 2` to `Re s = 1/2` picks up the residue at
`s = 1`. -/
theorem contourShift : Piltz.Iface.ContourShift := by
  intro hSB k x hx
  have h := Shift.contourShift_aux hSB k hx
  unfold M1C
  rw [← h]
  simp only [smul_eq_mul]
  rw [Shift.shift_alg]
  ring

end Piltz
