/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Piltz.Interfaces

/-!
# (M) The residue of the smoothed integrand is a smoothing of the main term

`Piltz.mainDiff : Piltz.Iface.MainDiff`: for every `k` there is `C` with, for all `x ≥ 1`,
`‖M1C k (x+1) - M1C k x - mainTermC k x‖ ≤ C x^(1/2)` and `‖mainTermC k (x+1) - mainTermC k x‖ ≤ C x^(1/2)`.

Proof: on the circle `|s - 1| = 1/2` the zeta function is bounded, and by the mean value inequality
`‖u^s - x^s‖ ≤ ‖s‖ (x+1)^(1/2)` for `1 ≤ x ≤ u ≤ x+1`, `Re s ≤ 3/2`; the same inequality applied to
`u ↦ u^(s+1)/(s+1) - x^s u` bounds `((x+1)^(s+1) - x^(s+1))/(s+1) - x^s`.
-/

namespace Piltz

open Complex Metric

/-- Points of the circle `|s - 1| = 1/2`. -/
lemma circle_facts {s : ℂ} (hs : s ∈ sphere (1 : ℂ) (1 / 2)) :
    s ≠ 1 ∧ s ≠ 0 ∧ s + 1 ≠ 0 ∧ s.re ≤ 3 / 2 := by
  have h : ‖s - 1‖ = 1 / 2 := by simpa [dist_eq_norm] using hs
  have hre : |(s - 1).re| ≤ 1 / 2 := h ▸ abs_re_le_norm (s - 1)
  rw [sub_re, one_re, abs_le] at hre
  refine ⟨?_, ?_, ?_, by linarith⟩
  · rintro rfl
    norm_num at h
  · intro h0
    have : s.re = 0 := by rw [h0]; rfl
    linarith
  · intro h0
    have : s.re + 1 = 0 := by simpa using congrArg re h0
    linarith

/-- Mean value bound for `u ↦ u^s` on `[x, x+1]`. -/
lemma norm_cpow_sub_cpow_le {s : ℂ} (hs0 : s ≠ 0) (hre : s.re ≤ 3 / 2) {x u : ℝ} (hx : 1 ≤ x)
    (hxu : x ≤ u) (hu : u ≤ x + 1) :
    ‖(u : ℂ) ^ s - (x : ℂ) ^ s‖ ≤ ‖s‖ * (x + 1) ^ (1 / 2 : ℝ) := by
  have hb : ∀ y ∈ Set.Icc x (x + 1), ‖s * (y : ℂ) ^ (s - 1)‖ ≤ ‖s‖ * (x + 1) ^ (1 / 2 : ℝ) := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hy0]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc y ^ (s - 1).re ≤ y ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [hy.1]) (by simp; linarith)
      _ ≤ (x + 1) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hy0.le hy.2 (by norm_num)
  have key := (convex_Icc x (x + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun y : ℝ ↦ (y : ℂ) ^ s) (f' := fun y : ℝ ↦ s * (y : ℂ) ^ (s - 1))
    (fun y hy ↦ (hasDerivAt_ofReal_cpow_const (by linarith [hy.1]) hs0).hasDerivWithinAt)
    hb (Set.left_mem_Icc.2 (by linarith)) ⟨hxu, hu⟩
  refine key.trans ?_
  have hR : 0 ≤ ‖s‖ * (x + 1) ^ (1 / 2 : ℝ) :=
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by linarith) _)
  have h1 : ‖u - x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
  simpa using mul_le_mul_of_nonneg_left h1 hR

/-- `‖∫_x^{x+1} (u^s - x^s) du‖ ≤ ‖s‖ (x+1)^(1/2)`, with the integral evaluated. -/
lemma norm_bracket_le {s : ℂ} (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) (hre : s.re ≤ 3 / 2) {x : ℝ}
    (hx : 1 ≤ x) :
    ‖(((x + 1 : ℝ) : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1)) / (s + 1) - (x : ℂ) ^ s‖
      ≤ ‖s‖ * (x + 1) ^ (1 / 2 : ℝ) := by
  have hs1' : s ≠ -1 := fun h ↦ hs1 (by rw [h]; ring)
  have hd : ∀ y ∈ Set.Icc x (x + 1), HasDerivWithinAt
      (fun y : ℝ ↦ (y : ℂ) ^ (s + 1) / (s + 1) - (x : ℂ) ^ s * (y : ℂ))
      ((y : ℂ) ^ s - (x : ℂ) ^ s) (Set.Icc x (x + 1)) y := by
    intro y hy
    have h1 := hasDerivAt_ofReal_cpow_const' (x := y) (by linarith [hy.1]) hs1'
    have h2 : HasDerivAt (fun y : ℝ ↦ (x : ℂ) ^ s * (y : ℂ)) ((x : ℂ) ^ s) y := by
      simpa using (HasDerivAt.ofReal_comp (hasDerivAt_id y)).const_mul ((x : ℂ) ^ s)
    exact (h1.sub h2).hasDerivWithinAt
  have key := (convex_Icc x (x + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun y hy ↦ norm_cpow_sub_cpow_le hs0 hre hx hy.1 hy.2) (Set.left_mem_Icc.2 (by linarith))
    (Set.right_mem_Icc.2 (by linarith))
  have e : (((x + 1 : ℝ) : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1)) / (s + 1) - (x : ℂ) ^ s
      = (((x + 1 : ℝ) : ℂ) ^ (s + 1) / (s + 1) - (x : ℂ) ^ s * ((x + 1 : ℝ) : ℂ))
        - ((x : ℂ) ^ (s + 1) / (s + 1) - (x : ℂ) ^ s * (x : ℂ)) := by
    push_cast; ring
  rw [e]
  refine key.trans ?_
  simp

/-- `(x+1)^(1/2) ≤ 2 x^(1/2)` for `x ≥ 1`. -/
lemma rpow_half_succ_le {x : ℝ} (hx : 1 ≤ x) : (x + 1) ^ (1 / 2 : ℝ) ≤ 2 * x ^ (1 / 2 : ℝ) := by
  have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  calc (x + 1) ^ (1 / 2 : ℝ) ≤ (4 * x) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    _ = 2 * x ^ (1 / 2 : ℝ) := by rw [Real.mul_rpow (by norm_num) (by linarith), h4]

theorem mainDiff : Iface.MainDiff := by
  intro k
  have hζc : ContinuousOn riemannZeta (sphere (1 : ℂ) (1 / 2)) := fun s hs ↦
    (differentiableAt_riemannZeta (circle_facts hs).1).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_sphere (1 : ℂ) (1 / 2)).exists_bound_of_continuousOn hζc
  refine ⟨B ^ k, fun x hx ↦ ?_⟩
  have hx0 : (0 : ℝ) < x := by linarith
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx0.ne'
  have hxc1 : ((x + 1 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  have hR : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hrp : 0 ≤ (x + 1) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hsq := rpow_half_succ_le hx
  have iG : ∀ y : ℝ, (y : ℂ) ≠ 0 → CircleIntegrable (fun s ↦ G k y s) 1 (1 / 2) := by
    intro y hy
    refine ContinuousOn.circleIntegrable hR ?_
    have : ContinuousOn (fun s : ℂ ↦ riemannZeta s ^ k * (y : ℂ) ^ (s + 1) / (s * (s + 1)))
        (sphere (1 : ℂ) (1 / 2)) := by
      refine ((hζc.pow k).mul ((continuous_id.add continuous_const).const_cpow
        (Or.inl hy)).continuousOn).div
        (continuous_id.mul (continuous_id.add continuous_const)).continuousOn ?_
      intro s hs
      exact mul_ne_zero (circle_facts hs).2.1 (circle_facts hs).2.2.1
    exact this
  have iF : ∀ y : ℝ, (y : ℂ) ≠ 0 →
      CircleIntegrable (fun s ↦ riemannZeta s ^ k * (y : ℂ) ^ s / s) 1 (1 / 2) := by
    intro y hy
    refine ContinuousOn.circleIntegrable hR ?_
    refine ((hζc.pow k).mul (continuous_id.const_cpow (Or.inl hy)).continuousOn).div
      continuous_id.continuousOn ?_
    intro s hs
    exact (circle_facts hs).2.1
  have hnorm : ‖(2 * Real.pi * I : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    simp [abs_of_pos Real.pi_pos]
  have hζk : ∀ s ∈ sphere (1 : ℂ) (1 / 2), ‖riemannZeta s‖ ^ k ≤ B ^ k := fun s hs ↦
    pow_le_pow_left₀ (norm_nonneg _) (hB s hs) k
  constructor
  · have i1 : CircleIntegrable (fun s ↦ G k (x + 1) s - G k x s) 1 (1 / 2) :=
      (iG _ hxc1).sub (iG _ hxc)
    have e : M1C k (x + 1) - M1C k x - mainTermC k x = (2 * Real.pi * I)⁻¹ *
        ∮ s in C(1, 1 / 2), (G k (x + 1) s - G k x s - riemannZeta s ^ k * (x : ℂ) ^ s / s) := by
      unfold M1C mainTermC
      rw [circleIntegral.integral_sub i1 (iF _ hxc),
        circleIntegral.integral_sub (iG _ hxc1) (iG _ hxc)]
      ring
    have hb : ∀ s ∈ sphere (1 : ℂ) (1 / 2),
        ‖G k (x + 1) s - G k x s - riemannZeta s ^ k * (x : ℂ) ^ s / s‖
          ≤ B ^ k * (2 * x ^ (1 / 2 : ℝ)) := by
      intro s hs
      obtain ⟨-, hs0, hs1, hre⟩ := circle_facts hs
      have e2 : G k (x + 1) s - G k x s - riemannZeta s ^ k * (x : ℂ) ^ s / s
          = riemannZeta s ^ k / s * ((((x + 1 : ℝ) : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1)) / (s + 1)
            - (x : ℂ) ^ s) := by
        unfold G
        field_simp
      have hsn : ‖s‖ ≠ 0 := norm_ne_zero_iff.2 hs0
      rw [e2, norm_mul, norm_div, norm_pow]
      refine (mul_le_mul_of_nonneg_left (norm_bracket_le hs0 hs1 hre hx) (by positivity)).trans ?_
      have e3 : ‖riemannZeta s‖ ^ k / ‖s‖ * (‖s‖ * (x + 1) ^ (1 / 2 : ℝ))
          = ‖riemannZeta s‖ ^ k * (x + 1) ^ (1 / 2 : ℝ) := by field_simp
      rw [e3]
      exact mul_le_mul (hζk s hs) hsq hrp ((pow_nonneg (norm_nonneg _) k).trans (hζk s hs))
    have hI := circleIntegral.norm_integral_le_of_norm_le_const hR hb
    rw [e, norm_mul, hnorm]
    refine (mul_le_mul_of_nonneg_left hI (by positivity)).trans (le_of_eq ?_)
    have := Real.pi_pos.ne'
    field_simp
  · have e : mainTermC k (x + 1) - mainTermC k x = (2 * Real.pi * I)⁻¹ *
        ∮ s in C(1, 1 / 2), (riemannZeta s ^ k * ((x + 1 : ℝ) : ℂ) ^ s / s
          - riemannZeta s ^ k * (x : ℂ) ^ s / s) := by
      unfold mainTermC
      rw [circleIntegral.integral_sub (iF _ hxc1) (iF _ hxc)]
      ring
    have hb : ∀ s ∈ sphere (1 : ℂ) (1 / 2),
        ‖riemannZeta s ^ k * ((x + 1 : ℝ) : ℂ) ^ s / s - riemannZeta s ^ k * (x : ℂ) ^ s / s‖
          ≤ B ^ k * (2 * x ^ (1 / 2 : ℝ)) := by
      intro s hs
      obtain ⟨-, hs0, -, hre⟩ := circle_facts hs
      have e2 : riemannZeta s ^ k * ((x + 1 : ℝ) : ℂ) ^ s / s - riemannZeta s ^ k * (x : ℂ) ^ s / s
          = riemannZeta s ^ k / s * (((x + 1 : ℝ) : ℂ) ^ s - (x : ℂ) ^ s) := by
        ring
      have hsn : ‖s‖ ≠ 0 := norm_ne_zero_iff.2 hs0
      rw [e2, norm_mul, norm_div, norm_pow]
      refine (mul_le_mul_of_nonneg_left
        (norm_cpow_sub_cpow_le hs0 hre hx (by linarith) le_rfl) (by positivity)).trans ?_
      have e3 : ‖riemannZeta s‖ ^ k / ‖s‖ * (‖s‖ * (x + 1) ^ (1 / 2 : ℝ))
          = ‖riemannZeta s‖ ^ k * (x + 1) ^ (1 / 2 : ℝ) := by field_simp
      rw [e3]
      exact mul_le_mul (hζk s hs) hsq hrp ((pow_nonneg (norm_nonneg _) k).trans (hζk s hs))
    have hI := circleIntegral.norm_integral_le_of_norm_le_const hR hb
    rw [e, norm_mul, hnorm]
    refine (mul_le_mul_of_nonneg_left hI (by positivity)).trans (le_of_eq ?_)
    have := Real.pi_pos.ne'
    field_simp

end Piltz
