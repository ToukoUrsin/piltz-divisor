/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib

/-!
# Boundary integrals over a rectangle and over a circle agree for a function with one pole

For `H` holomorphic on an open set `U` containing a closed rectangle and a closed disc centred at `c`,
with `c` strictly inside the rectangle, the boundary integral of `H s / (s - c) ^ k` over the rectangle
(Mathlib's four-term expression, counter-clockwise) equals its circle integral
(`Piltz.Shift.rectInt_eq_circleIntegral_of_pole`).

Proof: induction on `k`, peeling off `H c / (s - c) ^ (k + 1)` with `dslope`; the monomials
`(s - c) ^ n`, `n ≠ -1`, have a primitive, and `(s - c)⁻¹` is integrated with two branches of the logarithm.
Written for this project; only Mathlib is used.
-/

namespace Piltz.Shift

open Complex MeasureTheory Set Filter Topology Metric
open scoped Interval

/-- Mathlib's boundary integral of `f` over the rectangle with opposite corners `z`, `w`
(counter-clockwise when `z` is the lower left and `w` the upper right corner). -/
noncomputable def rectInt (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
      I • (∫ y : ℝ in z.im..w.im, f (re w + y * I)) -
      I • (∫ y : ℝ in z.im..w.im, f (re z + y * I))

/-- The four sides of the rectangle with corners `z`, `w` lie in `S`. -/
def SidesIn (z w : ℂ) (S : Set ℂ) : Prop :=
  (∀ x ∈ uIcc z.re w.re, ((x : ℂ) + z.im * I) ∈ S) ∧
  (∀ x ∈ uIcc z.re w.re, ((x : ℂ) + w.im * I) ∈ S) ∧
  (∀ y ∈ uIcc z.im w.im, ((w.re : ℂ) + y * I) ∈ S) ∧
  (∀ y ∈ uIcc z.im w.im, ((z.re : ℂ) + y * I) ∈ S)

lemma hcont {f : ℂ → ℂ} {S : Set ℂ} (hf : ContinuousOn f S) {a b c : ℝ}
    (h : ∀ x ∈ uIcc a b, ((x : ℂ) + c * I) ∈ S) :
    ContinuousOn (fun x : ℝ ↦ f (x + c * I)) (uIcc a b) :=
  hf.comp (by fun_prop : Continuous fun x : ℝ ↦ ((x : ℂ) + c * I)).continuousOn h

lemma vcont {f : ℂ → ℂ} {S : Set ℂ} (hf : ContinuousOn f S) {a b c : ℝ}
    (h : ∀ y ∈ uIcc a b, ((c : ℂ) + y * I) ∈ S) :
    ContinuousOn (fun y : ℝ ↦ f (c + y * I)) (uIcc a b) :=
  hf.comp (by fun_prop : Continuous fun y : ℝ ↦ ((c : ℂ) + y * I)).continuousOn h

lemma rectInt_congr {f g : ℂ → ℂ} {z w : ℂ} {S : Set ℂ} (hS : SidesIn z w S) (h : EqOn f g S) :
    rectInt f z w = rectInt g z w := by
  obtain ⟨h1, h2, h3, h4⟩ := hS
  have e1 := intervalIntegral.integral_congr (μ := volume) (f := fun x : ℝ ↦ f (x + z.im * I))
    (g := fun x : ℝ ↦ g (x + z.im * I)) (a := z.re) (b := w.re) (fun x hx ↦ h (h1 x hx))
  have e2 := intervalIntegral.integral_congr (μ := volume) (f := fun x : ℝ ↦ f (x + w.im * I))
    (g := fun x : ℝ ↦ g (x + w.im * I)) (a := z.re) (b := w.re) (fun x hx ↦ h (h2 x hx))
  have e3 := intervalIntegral.integral_congr (μ := volume) (f := fun y : ℝ ↦ f (w.re + y * I))
    (g := fun y : ℝ ↦ g (w.re + y * I)) (a := z.im) (b := w.im) (fun y hy ↦ h (h3 y hy))
  have e4 := intervalIntegral.integral_congr (μ := volume) (f := fun y : ℝ ↦ f (z.re + y * I))
    (g := fun y : ℝ ↦ g (z.re + y * I)) (a := z.im) (b := w.im) (fun y hy ↦ h (h4 y hy))
  simp only [rectInt]
  rw [e1, e2, e3, e4]

lemma rectInt_add {f g : ℂ → ℂ} {z w : ℂ} {S : Set ℂ} (hS : SidesIn z w S)
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    rectInt (fun s ↦ f s + g s) z w = rectInt f z w + rectInt g z w := by
  obtain ⟨h1, h2, h3, h4⟩ := hS
  simp only [rectInt]
  rw [intervalIntegral.integral_add (hcont hf h1).intervalIntegrable (hcont hg h1).intervalIntegrable,
    intervalIntegral.integral_add (hcont hf h2).intervalIntegrable (hcont hg h2).intervalIntegrable,
    intervalIntegral.integral_add (vcont hf h3).intervalIntegrable (vcont hg h3).intervalIntegrable,
    intervalIntegral.integral_add (vcont hf h4).intervalIntegrable (vcont hg h4).intervalIntegrable]
  simp only [smul_eq_mul]
  ring

lemma rectInt_const_mul (a : ℂ) (f : ℂ → ℂ) (z w : ℂ) :
    rectInt (fun s ↦ a * f s) z w = a * rectInt f z w := by
  simp only [rectInt, intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

/-- Fundamental theorem of calculus along a horizontal segment. -/
lemma hside_ftc {F f : ℂ → ℂ} {a b c : ℝ}
    (hd : ∀ x ∈ uIcc a b, HasDerivAt F (f (x + c * I)) (x + c * I))
    (hc : ContinuousOn (fun x : ℝ ↦ f (x + c * I)) (uIcc a b)) :
    ∫ x : ℝ in a..b, f (x + c * I) = F (b + c * I) - F (a + c * I) := by
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ F (x + c * I))
    (f' := fun x : ℝ ↦ f (x + c * I)) (a := a) (b := b) ?_ hc.intervalIntegrable
  · exact key
  · intro x hx
    exact ((hd x hx).comp_add_const (x : ℂ) ((c : ℂ) * I)).comp_ofReal

/-- Fundamental theorem of calculus along a vertical segment. -/
lemma vside_ftc {F f : ℂ → ℂ} {a b c : ℝ}
    (hd : ∀ y ∈ uIcc a b, HasDerivAt F (f (c + y * I)) (c + y * I))
    (hc : ContinuousOn (fun y : ℝ ↦ f (c + y * I)) (uIcc a b)) :
    I • ∫ y : ℝ in a..b, f (c + y * I) = F (c + b * I) - F (c + a * I) := by
  rw [← intervalIntegral.integral_smul]
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ ↦ F (c + y * I))
    (f' := fun y : ℝ ↦ I • f (c + y * I)) (a := a) (b := b) ?_
    (hc.const_smul I).intervalIntegrable
  · exact key
  · intro y hy
    have h1 : HasDerivAt (fun s : ℂ ↦ (c : ℂ) + s * I) I (y : ℂ) := by
      simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (c : ℂ)
    have h2 : HasDerivAt (fun s : ℂ ↦ F ((c : ℂ) + s * I)) (f (c + y * I) * I) (y : ℂ) :=
      HasDerivAt.comp (h₂ := F) (h := fun s : ℂ ↦ (c : ℂ) + s * I) (y : ℂ) (hd y hy) h1
    exact h2.comp_ofReal.congr_deriv (by rw [smul_eq_mul, mul_comm])

lemma rectInt_eq_zero_of_primitive {F f : ℂ → ℂ} {z w : ℂ} {S : Set ℂ} (hS : SidesIn z w S)
    (hd : ∀ s ∈ S, HasDerivAt F (f s) s) (hf : ContinuousOn f S) : rectInt f z w = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := hS
  simp only [rectInt]
  rw [hside_ftc (F := F) (fun x hx ↦ hd _ (h1 x hx)) (hcont hf h1),
    hside_ftc (F := F) (fun x hx ↦ hd _ (h2 x hx)) (hcont hf h2),
    vside_ftc (F := F) (fun y hy ↦ hd _ (h3 y hy)) (vcont hf h3),
    vside_ftc (F := F) (fun y hy ↦ hd _ (h4 y hy)) (vcont hf h4)]
  ring

lemma continuousOn_sub_zpow (c : ℂ) (n : ℤ) : ContinuousOn (fun s : ℂ ↦ (s - c) ^ n) {c}ᶜ :=
  (continuousOn_id.sub continuousOn_const).zpow₀ n (fun _ hs ↦ Or.inl (sub_ne_zero.mpr hs))

lemma rectInt_zpow {n : ℤ} (hn : n ≠ -1) {c z w : ℂ} (hS : SidesIn z w {c}ᶜ) :
    rectInt (fun s ↦ (s - c) ^ n) z w = 0 := by
  have hn' : ((n : ℂ) + 1) ≠ 0 := by
    intro h
    apply hn
    have h2 : ((n + 1 : ℤ) : ℂ) = 0 := by push_cast; exact h
    have h3 := Int.cast_eq_zero.mp h2
    omega
  refine rectInt_eq_zero_of_primitive (F := fun s ↦ (s - c) ^ (n + 1) / ((n : ℂ) + 1)) hS
    (fun s hs ↦ ?_) (continuousOn_sub_zpow c n)
  have hs' : s - c ≠ 0 := sub_ne_zero.mpr hs
  have h1 := (hasDerivAt_zpow (n + 1) (s - c) (Or.inl hs')).comp s ((hasDerivAt_id s).sub_const c)
  have h2 : HasDerivAt (fun s : ℂ ↦ (s - c) ^ (n + 1) / ((n : ℂ) + 1))
      (((n + 1 : ℤ) : ℂ) * (s - c) ^ (n + 1 - 1) * 1 / ((n : ℂ) + 1)) s := h1.div_const _
  refine h2.congr_deriv ?_
  rw [add_sub_cancel_right]
  push_cast
  field_simp

lemma log_neg_of_im_neg {u : ℂ} (h : u.im < 0) : log (-u) = log u + Real.pi * I := by
  rw [Complex.log, Complex.log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg h]
  push_cast
  ring

lemma rectInt_sub_inv {c z w : ℂ} (h1 : z.re < c.re) (h2 : c.re < w.re) (h3 : z.im < c.im)
    (h4 : c.im < w.im) : rectInt (fun s ↦ (s - c)⁻¹) z w = 2 * Real.pi * I := by
  have hc : ContinuousOn (fun s : ℂ ↦ (s - c)⁻¹) {c}ᶜ :=
    (continuousOn_id.sub continuousOn_const).inv₀ (fun s hs ↦ sub_ne_zero.mpr hs)
  have hlog : ∀ s : ℂ, s - c ∈ slitPlane → HasDerivAt (fun s ↦ log (s - c)) ((s - c)⁻¹) s := by
    intro s hs
    simpa using ((hasDerivAt_id s).sub_const c).clog hs
  have hlog' : ∀ s : ℂ, c - s ∈ slitPlane → HasDerivAt (fun s ↦ log (c - s)) ((s - c)⁻¹) s := by
    intro s hs
    have h := ((hasDerivAt_id s).const_sub c).clog hs
    have e : (s - c)⁻¹ = -1 / (c - s) := by
      rw [← neg_sub c s, inv_neg]; ring
    rw [e]
    exact h
  have hb : ∀ x : ℝ, ((x : ℂ) + z.im * I - c).im < 0 := by intro x; simp; linarith
  have ht : ∀ x : ℝ, 0 < ((x : ℂ) + w.im * I - c).im := by intro x; simp; linarith
  have hr : ∀ y : ℝ, 0 < ((w.re : ℂ) + y * I - c).re := by intro y; simp; linarith
  have hl : ∀ y : ℝ, 0 < (c - ((z.re : ℂ) + y * I)).re := by intro y; simp; linarith
  have nb : ∀ x ∈ uIcc z.re w.re, ((x : ℂ) + z.im * I) ∈ ({c}ᶜ : Set ℂ) := by
    intro x _
    simp only [mem_compl_iff, mem_singleton_iff]
    intro h; have := hb x; rw [h] at this; simp at this
  have nt : ∀ x ∈ uIcc z.re w.re, ((x : ℂ) + w.im * I) ∈ ({c}ᶜ : Set ℂ) := by
    intro x _
    simp only [mem_compl_iff, mem_singleton_iff]
    intro h; have := ht x; rw [h] at this; simp at this
  have nr : ∀ y ∈ uIcc z.im w.im, ((w.re : ℂ) + y * I) ∈ ({c}ᶜ : Set ℂ) := by
    intro y _
    simp only [mem_compl_iff, mem_singleton_iff]
    intro h; have := hr y; rw [h] at this; simp at this
  have nl : ∀ y ∈ uIcc z.im w.im, ((z.re : ℂ) + y * I) ∈ ({c}ᶜ : Set ℂ) := by
    intro y _
    simp only [mem_compl_iff, mem_singleton_iff]
    intro h; have := hl y; rw [h] at this; simp at this
  have I1 : ∫ x : ℝ in z.re..w.re, ((x : ℂ) + z.im * I - c)⁻¹
      = log ((w.re : ℂ) + z.im * I - c) - log ((z.re : ℂ) + z.im * I - c) :=
    hside_ftc (F := fun s ↦ log (s - c)) (f := fun s ↦ (s - c)⁻¹)
      (fun x _ ↦ hlog _ (mem_slitPlane_iff.mpr (Or.inr (hb x).ne))) (hcont hc nb)
  have I2 : ∫ x : ℝ in z.re..w.re, ((x : ℂ) + w.im * I - c)⁻¹
      = log ((w.re : ℂ) + w.im * I - c) - log ((z.re : ℂ) + w.im * I - c) :=
    hside_ftc (F := fun s ↦ log (s - c)) (f := fun s ↦ (s - c)⁻¹)
      (fun x _ ↦ hlog _ (mem_slitPlane_iff.mpr (Or.inr (ht x).ne'))) (hcont hc nt)
  have I3 : I • ∫ y : ℝ in z.im..w.im, ((w.re : ℂ) + y * I - c)⁻¹
      = log ((w.re : ℂ) + w.im * I - c) - log ((w.re : ℂ) + z.im * I - c) :=
    vside_ftc (F := fun s ↦ log (s - c)) (f := fun s ↦ (s - c)⁻¹)
      (fun y _ ↦ hlog _ (mem_slitPlane_iff.mpr (Or.inl (hr y)))) (vcont hc nr)
  have I4 : I • ∫ y : ℝ in z.im..w.im, ((z.re : ℂ) + y * I - c)⁻¹
      = log (c - ((z.re : ℂ) + w.im * I)) - log (c - ((z.re : ℂ) + z.im * I)) :=
    vside_ftc (F := fun s ↦ log (c - s)) (f := fun s ↦ (s - c)⁻¹)
      (fun y _ ↦ hlog' _ (mem_slitPlane_iff.mpr (Or.inl (hl y)))) (vcont hc nl)
  have e1 : log (c - ((z.re : ℂ) + z.im * I)) = log ((z.re : ℂ) + z.im * I - c) + Real.pi * I := by
    rw [← neg_sub ((z.re : ℂ) + z.im * I) c, log_neg_of_im_neg (hb z.re)]
  have e2 : log ((z.re : ℂ) + w.im * I - c) = log (c - ((z.re : ℂ) + w.im * I)) + Real.pi * I := by
    rw [← neg_sub c ((z.re : ℂ) + w.im * I), log_neg_of_im_neg]
    simp; linarith
  simp only [rectInt]
  rw [I1, I2, I3, I4, e1, e2]
  ring

lemma sidesIn_of_rect {U : Set ℂ} {c z w : ℂ} (hrect : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ U)
    (h1 : z.re < c.re) (h2 : c.re < w.re) (h3 : z.im < c.im) (h4 : c.im < w.im) :
    SidesIn z w (U \ {c}) := by
  refine ⟨fun x hx ↦ ⟨hrect ?_, ?_⟩, fun x hx ↦ ⟨hrect ?_, ?_⟩, fun y hy ↦ ⟨hrect ?_, ?_⟩,
    fun y hy ↦ ⟨hrect ?_, ?_⟩⟩
  · simpa [mem_reProdIm] using hx
  · intro h; have := congrArg Complex.im h; simp at this; linarith
  · simpa [mem_reProdIm] using hx
  · intro h; have := congrArg Complex.im h; simp at this; linarith
  · simpa [mem_reProdIm] using hy
  · intro h; have := congrArg Complex.re h; simp at this; linarith
  · simpa [mem_reProdIm] using hy
  · intro h; have := congrArg Complex.re h; simp at this; linarith

lemma SidesIn.mono {z w : ℂ} {S T : Set ℂ} (h : SidesIn z w S) (hST : S ⊆ T) : SidesIn z w T :=
  ⟨fun x hx ↦ hST (h.1 x hx), fun x hx ↦ hST (h.2.1 x hx), fun y hy ↦ hST (h.2.2.1 y hy),
    fun y hy ↦ hST (h.2.2.2 y hy)⟩

/-- **Rectangle = circle.** If `H` is holomorphic on an open set containing the closed rectangle with
corners `z`, `w` and the closed disc `|s - c| ≤ r`, and `c` is strictly inside the rectangle, then the
boundary integral of `H s / (s - c) ^ k` over the rectangle equals its integral over the circle. -/
theorem rectInt_eq_circleIntegral_of_pole {U : Set ℂ} (hU : IsOpen U) {c z w : ℂ} {r : ℝ} (hr : 0 < r)
    (hrect : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ U) (hdisc : closedBall c r ⊆ U)
    (h1 : z.re < c.re) (h2 : c.re < w.re) (h3 : z.im < c.im) (h4 : c.im < w.im)
    (k : ℕ) {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H U) :
    rectInt (fun s ↦ H s / (s - c) ^ k) z w = ∮ s in C(c, r), H s / (s - c) ^ k := by
  have hcU : c ∈ U := hdisc (mem_closedBall_self hr.le)
  have hS : SidesIn z w (U \ {c}) := sidesIn_of_rect hrect h1 h2 h3 h4
  have hsph : sphere c r ⊆ U \ {c} := fun s hs ↦
    ⟨hdisc (sphere_subset_closedBall hs), ne_of_mem_sphere hs hr.ne'⟩
  induction k generalizing H with
  | zero =>
    simp only [pow_zero, div_one]
    rw [circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le countable_empty
      (hH.continuousOn.mono hdisc)
      (fun s hs ↦ hH.differentiableAt (hU.mem_nhds (hdisc (ball_subset_closedBall hs.1))))]
    exact integral_boundary_rect_eq_zero_of_differentiableOn H z w (hH.mono hrect)
  | succ k ih =>
    set H₁ : ℂ → ℂ := dslope H c with hH₁def
    have hH₁ : DifferentiableOn ℂ H₁ U := (differentiableOn_dslope (hU.mem_nhds hcU)).mpr hH
    set n : ℤ := -((k : ℤ) + 1) with hn
    have heq : EqOn (fun s ↦ H s / (s - c) ^ (k + 1))
        (fun s ↦ H c * (s - c) ^ n + H₁ s / (s - c) ^ k) (U \ {c}) := by
      intro s hs
      have hsc : s - c ≠ 0 := sub_ne_zero.mpr hs.2
      have hd : H s = H c + (s - c) * H₁ s := by
        have := sub_smul_dslope H c s
        rw [smul_eq_mul] at this
        rw [hH₁def, this]; ring
      have hz : (s - c) ^ n = ((s - c) ^ (k + 1))⁻¹ := by
        rw [hn, zpow_neg]; norm_cast
      simp only [hz, hd]
      field_simp
      ring
    have hc1 : ContinuousOn (fun s : ℂ ↦ H c * (s - c) ^ n) (U \ {c}) :=
      continuousOn_const.mul ((continuousOn_sub_zpow c n).mono (fun s hs ↦ hs.2))
    have hc2 : ContinuousOn (fun s : ℂ ↦ H₁ s / (s - c) ^ k) (U \ {c}) :=
      (hH₁.continuousOn.mono sdiff_subset).div
        ((continuousOn_id.sub continuousOn_const).pow k)
        (fun s hs ↦ pow_ne_zero k (sub_ne_zero.mpr hs.2))
    have hmono : rectInt (fun s ↦ (s - c) ^ n) z w = ∮ s in C(c, r), (s - c) ^ n := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · have hn1 : n = -1 := by rw [hn, hk]; norm_num
        simp only [hn1, zpow_neg_one]
        rw [rectInt_sub_inv h1 h2 h3 h4,
          circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self hr)]
      · have hn1 : n ≠ -1 := by rw [hn]; omega
        rw [rectInt_zpow hn1 (hS.mono (fun s hs ↦ hs.2)),
          circleIntegral.integral_sub_zpow_of_ne hn1]
    rw [rectInt_congr hS heq, circleIntegral.integral_congr hr.le (heq.mono hsph),
      rectInt_add hS hc1 hc2, rectInt_const_mul,
      circleIntegral.integral_add ((hc1.mono hsph).circleIntegrable hr.le)
        ((hc2.mono hsph).circleIntegrable hr.le),
      circleIntegral.integral_const_mul, ih hH₁, hmono]

end Piltz.Shift
