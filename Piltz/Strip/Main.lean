/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Piltz.Interfaces
import Piltz.Strip.Apriori

/-!
# Lindelöf on the critical line implies the uniform bound in the strip `1/2 ≤ Re s ≤ 2`

Phragmén–Lindelöf (`PhragmenLindelof.vertical_strip`) applied to
`F ε s = ζ₁(s) (s + 1)^(-(1 + ε))`, where `ζ₁(s) = (s - 1) ζ(s)` is Mathlib's entire function `riemannZeta₁`.

* `Piltz.Strip.norm_F_le_strip`: under a bound `‖ζ(1/2 + it)‖ ≤ C₀ |t|^ε` (`|t| ≥ 1`),
  `‖F ε s‖ ≤ 27 + |C₀| + π²/6` in the closed strip;
* `Piltz.stripOfLindelof : Piltz.Iface.StripOfLindelof`.
-/

namespace Piltz

open Complex Set Filter Asymptotics

namespace Strip

/-- The auxiliary function `ζ(s) (s - 1) / (s + 1)^(1 + ε)` of the Phragmén–Lindelöf argument. -/
noncomputable def F (ε : ℝ) (s : ℂ) : ℂ := riemannZeta₁ s * (s + 1) ^ (-((1 + ε : ℝ) : ℂ))

lemma norm_F (ε : ℝ) (s : ℂ) : ‖F ε s‖ = ‖riemannZeta₁ s‖ * ‖s + 1‖ ^ (-(1 + ε)) := by
  rw [F, norm_mul, ← Complex.ofReal_neg, Complex.norm_cpow_real]

lemma differentiableAt_F (ε : ℝ) {s : ℂ} (hs : -1 < s.re) : DifferentiableAt ℂ (F ε) s := by
  unfold F
  have hmem : s + 1 ∈ slitPlane := by
    left
    simp only [add_re, one_re]
    linarith
  exact differentiable_riemannZeta₁.differentiableAt.mul
    ((differentiableAt_id.add_const 1).cpow (differentiableAt_const _) hmem)

lemma one_le_norm_add_one {s : ℂ} (hs : 0 ≤ s.re) : 1 ≤ ‖s + 1‖ := by
  have h := Complex.re_le_norm (s + 1)
  simp only [add_re, one_re] at h
  linarith

/-- A point of the closed right half-plane is at least as close to `1` as to `-1`:
`‖s + 1‖² - ‖s - 1‖² = 4 Re s ≥ 0`. -/
lemma dist_one_le_dist_neg_one_of_re_nonneg {s : ℂ} (hs : 0 ≤ s.re) : ‖s - 1‖ ≤ ‖s + 1‖ := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
  refine Real.sqrt_le_sqrt ?_
  have h : (s + 1).re ^ 2 + (s + 1).im ^ 2 - ((s - 1).re ^ 2 + (s - 1).im ^ 2) = 4 * s.re := by
    simp only [add_re, sub_re, one_re, add_im, sub_im, one_im, add_zero, sub_zero]
    ring
  linarith

/-- Polynomial growth of `F` in the strip (unconditional). -/
lemma norm_F_le_poly {ε : ℝ} (hε : 0 ≤ ε) {s : ℂ} (h1 : 1 / 4 ≤ s.re) (h2 : s.re ≤ 2) :
    ‖F ε s‖ ≤ 10 + 13 * |s.im| + 4 * |s.im| ^ 2 := by
  have hw : 1 ≤ ‖s + 1‖ := one_le_norm_add_one (by linarith)
  have hpow : ‖s + 1‖ ^ (-(1 + ε)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hw (by linarith)
  have hz := norm_riemannZeta₁_le_quarter h1
  have hv : ‖s‖ ≤ 2 + |s.im| := by
    have := Complex.norm_le_abs_re_add_abs_im s
    have h3 : |s.re| ≤ 2 := abs_le.2 ⟨by linarith, h2⟩
    linarith
  have hu : ‖s - 1‖ ≤ 1 + |s.im| := by
    have := Complex.norm_le_abs_re_add_abs_im (s - 1)
    simp only [sub_re, one_re, sub_im, one_im, sub_zero] at this
    have h3 : |s.re - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have hx : 0 ≤ |s.im| := abs_nonneg _
  have hprod : ‖s - 1‖ * (1 + 4 * ‖s‖) ≤ (1 + |s.im|) * (9 + 4 * |s.im|) :=
    mul_le_mul hu (by linarith) (by positivity) (by linarith)
  rw [norm_F]
  calc ‖riemannZeta₁ s‖ * ‖s + 1‖ ^ (-(1 + ε)) ≤ ‖riemannZeta₁ s‖ * 1 :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ ≤ 10 + 13 * |s.im| + 4 * |s.im| ^ 2 := by nlinarith

lemma poly_le_exp_exp {x : ℝ} (hx : 0 ≤ x) :
    10 + 13 * x + 4 * x ^ 2 ≤ 16 * Real.exp (Real.exp x) := by
  have h1 : x / 2 + 1 ≤ Real.exp (x / 2) := Real.add_one_le_exp _
  have h2 : Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : (x / 2 + 1) * (x / 2 + 1) ≤ Real.exp (x / 2) * Real.exp (x / 2) :=
    mul_le_mul h1 h1 (by positivity) (Real.exp_pos _).le
  have h4 : Real.exp x ≤ Real.exp (Real.exp x) :=
    Real.exp_le_exp.2 (by linarith [Real.add_one_le_exp x])
  nlinarith

/-- A bound `‖ζ(s)‖ ≤ M ‖s + 1‖^ε` gives `‖F ε s‖ ≤ M` (for `Re s ≥ 0`, `s ≠ 1`). -/
lemma norm_F_le_of_zeta {ε : ℝ} {s : ℂ} (hre : 0 ≤ s.re) (hs1 : s ≠ 1) {M : ℝ}
    (h : ‖riemannZeta s‖ ≤ M * ‖s + 1‖ ^ ε) : ‖F ε s‖ ≤ M := by
  have hw1 : 1 ≤ ‖s + 1‖ := one_le_norm_add_one hre
  have hw : 0 < ‖s + 1‖ := by linarith
  have hu := dist_one_le_dist_neg_one_of_re_nonneg hre
  have hid : ‖s + 1‖ * ‖s + 1‖ ^ ε * ‖s + 1‖ ^ (-(1 + ε)) = 1 := by
    rw [Real.rpow_neg hw.le, Real.rpow_add hw, Real.rpow_one]
    have h1 : ‖s + 1‖ * ‖s + 1‖ ^ ε ≠ 0 := (mul_pos hw (Real.rpow_pos_of_pos hw _)).ne'
    exact mul_inv_cancel₀ h1
  have hp : 0 ≤ ‖s + 1‖ ^ (-(1 + ε)) := Real.rpow_nonneg hw.le _
  have hpe : 0 ≤ ‖s + 1‖ ^ ε := Real.rpow_nonneg hw.le _
  rw [norm_F, riemannZeta₁_eq hs1, norm_mul]
  calc ‖s - 1‖ * ‖riemannZeta s‖ * ‖s + 1‖ ^ (-(1 + ε))
      ≤ ‖s + 1‖ * (M * ‖s + 1‖ ^ ε) * ‖s + 1‖ ^ (-(1 + ε)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hu h (norm_nonneg _) hw.le) hp
    _ = M * (‖s + 1‖ * ‖s + 1‖ ^ ε * ‖s + 1‖ ^ (-(1 + ε))) := by ring
    _ = M := by rw [hid, mul_one]

/-- **Phragmén–Lindelöf step.** A bound `‖ζ(1/2 + it)‖ ≤ C₀ |t|^ε` for `|t| ≥ 1` implies that
`F ε` is bounded by `27 + |C₀| + π²/6` on the closed strip `1/2 ≤ Re s ≤ 2`. -/
theorem norm_F_le_strip {ε C₀ : ℝ} (hε : 0 < ε)
    (hC₀ : ∀ t : ℝ, 1 ≤ |t| → ‖riemannZeta (1 / 2 + t * I)‖ ≤ C₀ * |t| ^ ε)
    {z : ℂ} (hza : 1 / 2 ≤ z.re) (hzb : z.re ≤ 2) :
    ‖F ε z‖ ≤ 27 + |C₀| + Real.pi ^ 2 / 6 := by
  have hpi : 0 ≤ Real.pi ^ 2 / 6 := by positivity
  refine PhragmenLindelof.vertical_strip (a := 1 / 2) (b := 2) ?_ ?_ ?_ ?_ hza hzb
  · apply DifferentiableOn.diffContOnCl
    intro w hw
    have hcl : closure (re ⁻¹' Ioo (1 / 2 : ℝ) 2) ⊆ re ⁻¹' Icc (1 / 2 : ℝ) 2 :=
      closure_minimal (preimage_mono Ioo_subset_Icc_self) (isClosed_Icc.preimage continuous_re)
    have h1 : (1 / 2 : ℝ) ≤ w.re := (hcl hw).1
    exact (differentiableAt_F ε (by linarith)).differentiableWithinAt
  · refine ⟨1, ?_, 1, ?_⟩
    · rw [lt_div_iff₀ (by norm_num)]
      linarith [Real.pi_gt_three]
    · refine IsBigO.of_bound 16 (eventually_inf_principal.2 (Eventually.of_forall fun w hw => ?_))
      have h1 : (1 / 2 : ℝ) < w.re := hw.1
      have h2 : w.re < 2 := hw.2
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      simp only [one_mul]
      exact (norm_F_le_poly hε.le (by linarith) h2.le).trans (poly_le_exp_exp (abs_nonneg _))
  · -- the line Re s = 1/2
    intro w hw
    by_cases ht : 1 ≤ |w.im|
    · have hw1 : w ≠ 1 := by
        intro h; rw [h] at hw; norm_num at hw
      have hwe : w = 1 / 2 + (w.im : ℂ) * I := by
        apply Complex.ext <;> simp [hw]
      have hζ : ‖riemannZeta w‖ ≤ C₀ * |w.im| ^ ε := by
        have := hC₀ w.im ht
        rw [← hwe] at this
        exact this
      have him : |w.im| ≤ ‖w + 1‖ := by
        have := Complex.abs_im_le_norm (w + 1)
        simpa using this
      have hpw : |w.im| ^ ε ≤ ‖w + 1‖ ^ ε := Real.rpow_le_rpow (abs_nonneg _) him hε.le
      have hb : ‖riemannZeta w‖ ≤ |C₀| * ‖w + 1‖ ^ ε :=
        hζ.trans ((mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity)).trans
          (mul_le_mul_of_nonneg_left hpw (abs_nonneg _)))
      have := norm_F_le_of_zeta (by linarith) hw1 hb
      linarith
    · have ht : |w.im| < 1 := lt_of_not_ge ht
      have := norm_F_le_poly hε.le (s := w) (by linarith) (by linarith)
      have hx : 0 ≤ |w.im| := abs_nonneg _
      have : ‖F ε w‖ ≤ 27 := by nlinarith
      linarith [abs_nonneg C₀]
  · -- the line Re s = 2
    intro w hw
    have hw1 : w ≠ 1 := by
      intro h; rw [h] at hw; norm_num at hw
    have hone : 1 ≤ ‖w + 1‖ ^ ε := Real.one_le_rpow (one_le_norm_add_one (by linarith)) hε.le
    have hb : ‖riemannZeta w‖ ≤ Real.pi ^ 2 / 6 * ‖w + 1‖ ^ ε :=
      (norm_riemannZeta_le_of_two_le_re hw.ge).trans (le_mul_of_one_le_right hpi hone)
    have := norm_F_le_of_zeta (by linarith) hw1 hb
    linarith [abs_nonneg C₀]

end Strip

/-- **(L2)** Lindelöf on the critical line gives `ζ(s) = O_ε(|Im s|^ε)` uniformly in the strip
`1/2 ≤ Re s ≤ 2`, `|Im s| ≥ 1` (unconditional implication, by Phragmén–Lindelöf). -/
theorem stripOfLindelof : Iface.StripOfLindelof := by
  intro hL ε hε
  obtain ⟨C₀, hC₀⟩ := hL ε hε
  set C : ℝ := 27 + |C₀| + Real.pi ^ 2 / 6 with hC
  have hCnn : 0 ≤ C := by positivity
  refine ⟨C * (4 : ℝ) ^ (1 + ε), fun s h1 h2 h3 => ?_⟩
  have hF : ‖Strip.F ε s‖ ≤ C := Strip.norm_F_le_strip hε hC₀ h1 h2
  have ht0 : 0 < |s.im| := by linarith
  have hs1 : s ≠ 1 := by
    intro h; rw [h] at h3; norm_num at h3
  have hw1 : 1 ≤ ‖s + 1‖ := Strip.one_le_norm_add_one (by linarith)
  have hw : 0 < ‖s + 1‖ := by linarith
  -- ‖s - 1‖ ‖ζ s‖ ≤ C ‖s + 1‖^(1 + ε)
  have hmul : ‖s - 1‖ * ‖riemannZeta s‖ ≤ C * ‖s + 1‖ ^ (1 + ε) := by
    have hp : 0 < ‖s + 1‖ ^ (1 + ε) := Real.rpow_pos_of_pos hw _
    rw [Strip.norm_F, Strip.riemannZeta₁_eq hs1, norm_mul, Real.rpow_neg hw.le] at hF
    rw [← div_eq_mul_inv, div_le_iff₀ hp] at hF
    exact hF
  -- |Im s| ≤ ‖s - 1‖ and ‖s + 1‖ ≤ 4 |Im s|
  have hlow : |s.im| ≤ ‖s - 1‖ := by
    have := Complex.abs_im_le_norm (s - 1)
    simpa using this
  have hup : ‖s + 1‖ ≤ 4 * |s.im| := by
    have := Complex.norm_le_abs_re_add_abs_im (s + 1)
    simp only [add_re, one_re, add_im, one_im, add_zero] at this
    have h4 : |s.re + 1| ≤ 3 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have hpow : ‖s + 1‖ ^ (1 + ε) ≤ (4 : ℝ) ^ (1 + ε) * (|s.im| ^ ε * |s.im|) := by
    calc ‖s + 1‖ ^ (1 + ε) ≤ (4 * |s.im|) ^ (1 + ε) :=
          Real.rpow_le_rpow hw.le hup (by linarith)
      _ = (4 : ℝ) ^ (1 + ε) * (|s.im| ^ ε * |s.im|) := by
          rw [Real.mul_rpow (by norm_num) ht0.le, Real.rpow_add ht0 1 ε, Real.rpow_one, mul_comm |s.im|]
  have hfin : ‖riemannZeta s‖ * |s.im| ≤ C * (4 : ℝ) ^ (1 + ε) * |s.im| ^ ε * |s.im| := by
    calc ‖riemannZeta s‖ * |s.im| ≤ ‖s - 1‖ * ‖riemannZeta s‖ := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hlow (norm_nonneg _)
      _ ≤ C * ‖s + 1‖ ^ (1 + ε) := hmul
      _ ≤ C * ((4 : ℝ) ^ (1 + ε) * (|s.im| ^ ε * |s.im|)) := mul_le_mul_of_nonneg_left hpow hCnn
      _ = C * (4 : ℝ) ^ (1 + ε) * |s.im| ^ ε * |s.im| := by ring
  exact le_of_mul_le_mul_right hfin ht0

end Piltz
