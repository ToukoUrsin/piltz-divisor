/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Piltz.Defs

/-!
# The smoothed Perron integrand `G k x`: regularity, growth in the strip, integrability on vertical lines

* `Piltz.Shift.G_eq_Hnum_div`: `G k x s = Hnum k x s / (s - 1) ^ k` with `Hnum` holomorphic on `Re s > 0`.
* `Piltz.Shift.G_bound`: under `StripBound`, `‖G k x s‖ ≤ B (1 + (Im s)²)^(-3/4)` for `1/2 ≤ Re s ≤ 2`, `|Im s| ≥ 1`.
* `Piltz.Shift.integrable_G_line`: integrability of `t ↦ G k x (σ + i t)` for `σ ∈ [1/2, 2]`, `σ ≠ 1`.
* `Piltz.Shift.norm_hside_le`: the integrals over the horizontal sides `Im s = T` are `O((1 + T²)^(-3/4))`.
-/

namespace Piltz.Shift

open Complex MeasureTheory Set Filter Topology Metric
open scoped Interval

/-- `(s - 1) ζ(s)` with the removable singularity at `s = 1` filled in. -/
noncomputable def zetaReg : ℂ → ℂ := Function.update (fun s ↦ (s - 1) * riemannZeta s) 1 1

lemma zetaReg_of_ne {s : ℂ} (hs : s ≠ 1) : zetaReg s = (s - 1) * riemannZeta s := by
  simp [zetaReg, Function.update_of_ne hs]

lemma differentiable_zetaReg : Differentiable ℂ zetaReg := by
  have hne : ∀ s : ℂ, s ≠ 1 → DifferentiableAt ℂ zetaReg s := by
    intro s hs
    have h1 : DifferentiableAt ℂ (fun s ↦ (s - 1) * riemannZeta s) s :=
      (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht
    exact zetaReg_of_ne ht
  intro s
  rcases ne_or_eq s 1 with hs | rfl
  · exact hne s hs
  refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact hne t ht
  · simpa only [zetaReg, continuousAt_update_same] using riemannZeta_residue_one

/-- The holomorphic numerator of `G k x`: `G k x s = Hnum k x s / (s - 1) ^ k`. -/
noncomputable def Hnum (k : ℕ) (x : ℝ) (s : ℂ) : ℂ :=
  zetaReg s ^ k * (x : ℂ) ^ (s + 1) / (s * (s + 1))

lemma ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : s ≠ 0 := by
  intro h; rw [h] at hs; simp at hs

lemma add_one_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : s + 1 ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

lemma differentiableOn_Hnum (k : ℕ) {x : ℝ} (hx : 0 < x) :
    DifferentiableOn ℂ (Hnum k x) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  refine DifferentiableAt.differentiableWithinAt ?_
  have hA : DifferentiableAt ℂ (fun s : ℂ ↦ s + 1) s := by fun_prop
  have hP : DifferentiableAt ℂ (fun s : ℂ ↦ (x : ℂ) ^ (s + 1)) s :=
    hA.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne'))
  have hZ : DifferentiableAt ℂ (fun s : ℂ ↦ zetaReg s ^ k) s := (differentiable_zetaReg s).pow k
  have hD : DifferentiableAt ℂ (fun s : ℂ ↦ s * (s + 1)) s := by fun_prop
  exact (hZ.mul hP).div hD (mul_ne_zero (ne_zero_of_re_pos hs') (add_one_ne_zero_of_re_pos hs'))

lemma G_eq_Hnum_div {k : ℕ} {x : ℝ} {s : ℂ} (hs : s ≠ 1) :
    G k x s = Hnum k x s / (s - 1) ^ k := by
  have h : (s - 1) ^ k ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hs)
  unfold G Hnum
  rw [zetaReg_of_ne hs, mul_pow, eq_div_iff h]
  ring

lemma differentiableAt_G (k : ℕ) {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ (G k x) s := by
  have hA : DifferentiableAt ℂ (fun s : ℂ ↦ s + 1) s := by fun_prop
  have hP : DifferentiableAt ℂ (fun s : ℂ ↦ (x : ℂ) ^ (s + 1)) s :=
    hA.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne'))
  have hZ : DifferentiableAt ℂ (fun s : ℂ ↦ riemannZeta s ^ k) s :=
    (differentiableAt_riemannZeta hs1).pow k
  have hD : DifferentiableAt ℂ (fun s : ℂ ↦ s * (s + 1)) s := by fun_prop
  exact (hZ.mul hP).div hD (mul_ne_zero (ne_zero_of_re_pos hs) (add_one_ne_zero_of_re_pos hs))

lemma continuous_G_line (k : ℕ) {x : ℝ} (hx : 0 < x) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1) :
    Continuous (fun t : ℝ ↦ G k x (σ + t * I)) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have h : DifferentiableAt ℂ (G k x) (σ + t * I) :=
    differentiableAt_G k hx (by simpa using hσ)
      (fun h ↦ hσ1 (by have := congrArg Complex.re h; simpa using this))
  exact ContinuousAt.comp (g := G k x) (f := fun t : ℝ ↦ ((σ : ℂ) + t * I)) h.continuousAt
    (by fun_prop : Continuous fun t : ℝ ↦ ((σ : ℂ) + t * I)).continuousAt

/-- Growth of `G k x` in the strip, from `StripBound`. -/
lemma G_bound (hSB : StripBound) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖G k x s‖ ≤ B * (1 + s.im ^ 2) ^ (-(3 / 4) : ℝ) := by
  have hεpos : (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)) := by positivity
  obtain ⟨C, hC⟩ := hSB _ hεpos
  have hX1 : (1 : ℝ) ≤ max 1 x := le_max_left _ _
  have hX0 : (0 : ℝ) < max 1 x := by linarith
  refine ⟨2 * (|C| ^ k * (max 1 x) ^ 3), by positivity, fun s h1 h2 h3 ↦ ?_⟩
  have ht0 : 0 < |s.im| := by linarith
  have htu : |s.im| ^ 2 = s.im ^ 2 := sq_abs _
  have ht2 : 1 ≤ s.im ^ 2 := by rw [← htu]; nlinarith
  have hu0 : 0 < 1 + s.im ^ 2 := by linarith
  -- the zeta factor
  have hz : ‖riemannZeta s‖ ^ k ≤ |C| ^ k * (1 + s.im ^ 2) ^ (1 / 4 : ℝ) := by
    have h0 : ‖riemannZeta s‖ ≤ |C| * |s.im| ^ (1 / (2 * ((k : ℝ) + 1))) :=
      (hC s h1 h2 h3).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg ht0.le _))
    have h1' : ‖riemannZeta s‖ ^ k ≤ (|C| * |s.im| ^ (1 / (2 * ((k : ℝ) + 1)))) ^ k :=
      pow_le_pow_left₀ (norm_nonneg _) h0 k
    have h2' : (|s.im| ^ (1 / (2 * ((k : ℝ) + 1)))) ^ k = |s.im| ^ (1 / (2 * ((k : ℝ) + 1)) * k) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    have hexp : 1 / (2 * ((k : ℝ) + 1)) * k ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h3' : |s.im| ^ (1 / (2 * ((k : ℝ) + 1)) * k) ≤ |s.im| ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h3 hexp
    have h4' : |s.im| ^ (1 / 2 : ℝ) ≤ (1 + s.im ^ 2) ^ (1 / 4 : ℝ) := by
      have e : |s.im| ^ (1 / 2 : ℝ) = (|s.im| ^ 2) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
      rw [e, htu]
      exact Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by norm_num)
    calc ‖riemannZeta s‖ ^ k ≤ (|C| * |s.im| ^ (1 / (2 * ((k : ℝ) + 1)))) ^ k := h1'
      _ = |C| ^ k * |s.im| ^ (1 / (2 * ((k : ℝ) + 1)) * k) := by rw [mul_pow, h2']
      _ ≤ |C| ^ k * (1 + s.im ^ 2) ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left (h3'.trans h4') (by positivity)
  -- the power of x
  have hxp : ‖(x : ℂ) ^ (s + 1)‖ ≤ (max 1 x) ^ 3 := by
    rw [norm_cpow_eq_rpow_re_of_pos hx]
    have hre : (s + 1).re = s.re + 1 := by simp
    calc x ^ (s + 1).re ≤ (max 1 x) ^ (s + 1).re :=
          Real.rpow_le_rpow hx.le (le_max_right _ _) (by rw [hre]; linarith)
      _ ≤ (max 1 x) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by rw [hre]; linarith)
      _ = (max 1 x) ^ 3 := by exact_mod_cast Real.rpow_natCast (max 1 x) 3
  -- the denominator
  have hs : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  have hs' : |s.im| ≤ ‖s + 1‖ := by simpa using Complex.abs_im_le_norm (s + 1)
  have hden : (1 + s.im ^ 2) / 2 ≤ ‖s‖ * ‖s + 1‖ := by
    have h : |s.im| ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
      rw [sq]; exact mul_le_mul hs hs' ht0.le (norm_nonneg _)
    rw [htu] at h
    linarith
  have hden0 : 0 < ‖s‖ * ‖s + 1‖ := by linarith
  have hG : ‖G k x s‖ = ‖riemannZeta s‖ ^ k * ‖(x : ℂ) ^ (s + 1)‖ / (‖s‖ * ‖s + 1‖) := by
    unfold G
    rw [norm_div, norm_mul, norm_mul, norm_pow]
  have hu34 : (1 + s.im ^ 2) ^ (-(3 / 4) : ℝ) * (1 + s.im ^ 2) = (1 + s.im ^ 2) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add_one hu0.ne']; norm_num
  have hJ0 : 0 ≤ (1 + s.im ^ 2) ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg hu0.le _
  rw [hG, div_le_iff₀ hden0]
  calc ‖riemannZeta s‖ ^ k * ‖(x : ℂ) ^ (s + 1)‖
      ≤ (|C| ^ k * (1 + s.im ^ 2) ^ (1 / 4 : ℝ)) * (max 1 x) ^ 3 :=
        mul_le_mul hz hxp (norm_nonneg _) (by positivity)
    _ = 2 * (|C| ^ k * (max 1 x) ^ 3) * (1 + s.im ^ 2) ^ (-(3 / 4) : ℝ) * ((1 + s.im ^ 2) / 2) := by
        rw [← hu34]; ring
    _ ≤ 2 * (|C| ^ k * (max 1 x) ^ 3) * (1 + s.im ^ 2) ^ (-(3 / 4) : ℝ) * (‖s‖ * ‖s + 1‖) :=
        mul_le_mul_of_nonneg_left hden (by positivity)

lemma integrable_jb : Integrable (fun t : ℝ ↦ (1 + t ^ 2) ^ (-(3 / 4) : ℝ)) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 3 / 2)
    (by rw [Module.finrank_self]; norm_num)
  have e : (-(3 / 2) / 2 : ℝ) = -(3 / 4) := by norm_num
  simpa only [Real.norm_eq_abs, sq_abs, e] using h

lemma im_line (σ t : ℝ) : ((σ : ℂ) + t * I).im = t := by simp

lemma re_line (σ t : ℝ) : ((σ : ℂ) + t * I).re = σ := by simp

/-- Under `StripBound`, `G k x` is absolutely integrable on every vertical line `Re s = σ`,
`1/2 ≤ σ ≤ 2`, `σ ≠ 1`. -/
theorem integrable_G_line (hSB : StripBound) (k : ℕ) {x : ℝ} (hx : 0 < x) {σ : ℝ}
    (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ 2) (hσ1 : σ ≠ 1) :
    Integrable (fun t : ℝ ↦ G k x (σ + t * I)) := by
  have hcont := continuous_G_line k hx (by linarith : 0 < σ) hσ1
  obtain ⟨B, hB0, hB⟩ := G_bound hSB k hx
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn (s := Icc (-1 : ℝ) 1))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  refine (integrable_jb.const_mul (2 * M + B)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  have hu1 : 1 ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
  have hpos : 0 ≤ (1 + t ^ 2) ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg (by linarith) _
  rcases le_or_gt 1 |t| with ht | ht
  · have h := hB (σ + t * I) (by rw [re_line]; exact h1) (by rw [re_line]; exact h2)
      (by rw [im_line]; exact ht)
    rw [im_line] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hpos)
  · obtain ⟨ht1, ht2⟩ := abs_lt.mp ht
    have hJ : 1 / 2 ≤ (1 + t ^ 2) ^ (-(3 / 4) : ℝ) := by
      have a1 : (1 + t ^ 2) ^ (-1 : ℝ) ≤ (1 + t ^ 2) ^ (-(3 / 4) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
      have a2 : 1 / 2 ≤ (1 + t ^ 2) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, one_div, inv_le_inv₀ (by norm_num) (by linarith)]
        nlinarith
      exact a2.trans a1
    have hm := hM t ⟨ht1.le, ht2.le⟩
    nlinarith [mul_nonneg hB0 hpos, mul_le_mul_of_nonneg_left hJ hM0]

/-- The integral of `G k x` over the horizontal segment `Im s = T`, `1/2 ≤ Re s ≤ 2`. -/
lemma norm_hside_le (hSB : StripBound) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T : ℝ, 1 ≤ |T| →
      ‖∫ σ : ℝ in (1 / 2 : ℝ)..2, G k x (σ + T * I)‖ ≤ B * (1 + T ^ 2) ^ (-(3 / 4) : ℝ) := by
  obtain ⟨B, hB0, hB⟩ := G_bound hSB k hx
  refine ⟨B * (3 / 2), by positivity, fun T hT ↦ ?_⟩
  have key := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 / 2) (b := 2)
    (C := B * (1 + T ^ 2) ^ (-(3 / 4) : ℝ)) (f := fun σ : ℝ ↦ G k x (σ + T * I)) ?_
  · have e : |(2 : ℝ) - 1 / 2| = 3 / 2 := by rw [abs_of_pos] <;> norm_num
    rw [e] at key
    linarith
  · intro σ hσ
    rw [uIoc_of_le (by norm_num)] at hσ
    have h := hB (σ + T * I) (by rw [re_line]; exact hσ.1.le) (by rw [re_line]; exact hσ.2)
      (by rw [im_line]; exact hT)
    rw [im_line] at h
    exact h

end Piltz.Shift
