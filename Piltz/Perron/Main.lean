/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Piltz.Interfaces
import Piltz.Perron.Kernel

/-!
# The smoothed Perron formula on the line Re s = 2

`Piltz.perronSmooth`: for `x > 0`,
`∑_{n ≤ x} d_k(n) (x - n) = (1/2π) ∫ ζ(2+it)^k x^(3+it) / ((2+it)(3+it)) dt`,
given that the Dirichlet series of `d_k` is `ζ^k` (`Piltz.Iface.DkLSeries`, an explicit hypothesis).

`Piltz.integrable_G_two`: the integrand is integrable (unconditional).

Uses only Mathlib (Apache-2.0); nothing copied.
-/

namespace Piltz

open Complex MeasureTheory Set

namespace Perron

/-- The point `2 + it`. -/
noncomputable abbrev pt (t : ℝ) : ℂ := (2 : ℂ) + t * I

lemma pt_re (t : ℝ) : (pt t).re = 2 := by simp [pt]
lemma pt_im (t : ℝ) : (pt t).im = t := by simp [pt]

/-- The kernel `x^(s+1) / (s (s+1))` at `s = 2 + it`. -/
noncomputable def K (x : ℝ) (t : ℝ) : ℂ := (x : ℂ) ^ (pt t + 1) / (pt t * (pt t + 1))

lemma measurable_K (x : ℝ) (hx : 0 < x) : Measurable (K x) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have h1 : Continuous fun t : ℝ => (x : ℂ) ^ (pt t + 1) :=
    Continuous.const_cpow (by unfold pt; fun_prop) (Or.inl hx0)
  unfold K
  exact h1.measurable.div (by unfold pt; fun_prop)

lemma norm_K_le (x : ℝ) (hx : 0 < x) (t : ℝ) : ‖K x t‖ ≤ x ^ 3 * (1 + t ^ 2)⁻¹ := by
  unfold K
  rw [div_eq_mul_one_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hx]
  have h1 : (pt t + 1).re = (3 : ℕ) := by simp [pt]; norm_num
  rw [h1, Real.rpow_natCast]
  have h2 := norm_one_div_le (s := pt t) (by rw [pt_re]; norm_num)
  rw [pt_im] at h2
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

lemma integrable_K (x : ℝ) (hx : 0 < x) : Integrable (K x) :=
  Integrable.mono' (integrable_inv_one_add_sq.const_mul (x ^ 3))
    (measurable_K x hx).aestronglyMeasurable (Filter.Eventually.of_forall (norm_K_le x hx))

lemma G_pt (k : ℕ) (x : ℝ) (t : ℝ) : G k x (pt t) = riemannZeta (pt t) ^ k * K x t := by
  unfold G K
  rw [mul_div_assoc]

lemma continuous_zeta_pt : Continuous fun t : ℝ => riemannZeta (pt t) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hne : pt t ≠ 1 := fun h => by
    have := congrArg Complex.re h
    rw [pt_re] at this
    norm_num at this
  exact (differentiableAt_riemannZeta hne).continuousAt.comp (by unfold pt; fun_prop)

/-- `|ζ(2+it)| ≤ ∑ 1/n²`. -/
lemma norm_zeta_pt_le (t : ℝ) :
    ‖riemannZeta (pt t)‖ ≤ ∑' n, ‖LSeries.term 1 (2 : ℂ) n‖ := by
  have hs : 1 < (pt t).re := by rw [pt_re]; norm_num
  have hsum : Summable fun n => ‖LSeries.term 1 (pt t) n‖ := (LSeriesSummable_one_iff.mpr hs).norm
  have heq : (fun n => ‖LSeries.term 1 (pt t) n‖) = fun n => ‖LSeries.term 1 (2 : ℂ) n‖ := by
    funext n
    simp only [LSeries.norm_term_eq, pt_re]
    simp
  rw [← LSeries_one_eq_riemannZeta hs, LSeries, ← heq]
  exact norm_tsum_le_tsum_norm hsum

end Perron

open Perron

/-- The integrand of the smoothed Perron formula is integrable on the line `Re s = 2`. -/
theorem integrable_G_two (k : ℕ) (x : ℝ) (hx : 0 < x) :
    Integrable (fun t : ℝ => G k x ((2 : ℂ) + t * I)) := by
  have h : (fun t : ℝ => G k x ((2 : ℂ) + t * I)) = fun t => riemannZeta (pt t) ^ k * K x t := by
    funext t
    exact G_pt k x t
  rw [h]
  refine (integrable_K x hx).bdd_mul (c := (∑' n, ‖LSeries.term 1 (2 : ℂ) n‖) ^ k)
    (continuous_zeta_pt.pow k).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_zeta_pt_le t) k

/-- The same, in the form used by `vint (G k x) 2`. -/
theorem integrable_G_two' (k : ℕ) (x : ℝ) (hx : 0 < x) :
    Integrable (fun t : ℝ => G k x (((2 : ℝ) : ℂ) + t * I)) := by
  simpa using integrable_G_two k x hx

namespace Perron

/-- One term of the Dirichlet series times the kernel, integrated: the Perron kernel. -/
lemma integral_term_mul_K (f : ℕ → ℂ) (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : n ≠ 0) :
    ∫ t : ℝ, LSeries.term f (pt t) n * K x t
      = 2 * Real.pi * (f n * ((max (x - n) 0 : ℝ) : ℂ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hu : 0 < (n : ℝ) / x := div_pos hn0 hx
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hpt : ∀ t : ℝ, LSeries.term f (pt t) n * K x t
      = (f n * x) * ((((n : ℝ) / x : ℝ) : ℂ) ^ (-pt t) * (1 / (pt t * (pt t + 1)))) := fun t => by
    have e1 : (((n : ℝ) / x : ℝ) : ℂ) ^ (-pt t) = ((n : ℂ) ^ pt t)⁻¹ * (x : ℂ) ^ pt t := by
      rw [div_eq_mul_inv, ofReal_mul, mul_cpow_ofReal_nonneg hn0.le (inv_nonneg.mpr hx.le),
        ofReal_inv, inv_cpow_ofReal_nonneg hx.le, cpow_neg, cpow_neg, inv_inv, ofReal_natCast]
    rw [LSeries.term_of_ne_zero hn, K, e1, cpow_add _ _ hx0, cpow_one]
    field_simp
  simp_rw [hpt]
  rw [integral_const_mul, kernel_integral hu, tent]
  have hmax : (max (1 - (n : ℝ) / x) 0 : ℝ) * x = max (x - n) 0 := by
    rw [max_mul_of_nonneg _ _ hx.le, zero_mul, sub_mul, one_mul, div_mul_cancel₀ _ hx.ne']
  rw [← hmax]
  push_cast
  ring

end Perron

/-- The smoothed Perron formula on the line `Re s = 2`. -/
theorem perronSmooth (hL : Iface.DkLSeries) : Iface.PerronSmooth := by
  intro k x hx
  set f : ℕ → ℂ := fun n => (dk k n : ℂ) with hf
  have hsum2 : LSeriesSummable f (2 : ℂ) := (hL k 2 (by norm_num)).1
  -- the terms
  set F : ℕ → ℝ → ℂ := fun n t => LSeries.term f (pt t) n * K x t with hF
  have hnorm : ∀ n t, ‖LSeries.term f (pt t) n‖ = ‖LSeries.term f (2 : ℂ) n‖ := fun n t => by
    simp only [LSeries.norm_term_eq, pt_re]
    simp
  have hF_int : ∀ n, Integrable (F n) := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hF]
    refine (integrable_K x hx).bdd_mul (c := ‖LSeries.term f (2 : ℂ) n‖) ?_
      (Filter.Eventually.of_forall fun t => (hnorm n t).le)
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hc : Continuous fun t : ℝ => f n / (n : ℂ) ^ pt t :=
      continuous_const.div (Continuous.const_cpow (by unfold pt; fun_prop) (Or.inl hn0))
        (fun t => by simp [cpow_eq_zero_iff, hn0])
    simpa only [LSeries.term_of_ne_zero hn] using hc.aestronglyMeasurable
  have hF_sum : Summable fun n => ∫ t, ‖F n t‖ := by
    have h : (fun n => ∫ t, ‖F n t‖) = fun n => ‖LSeries.term f (2 : ℂ) n‖ * ∫ t, ‖K x t‖ := by
      funext n
      simp only [hF, norm_mul, hnorm]
      rw [integral_const_mul]
    rw [h]
    exact hsum2.norm.mul_right _
  have hex := integral_tsum_of_summable_integral_norm hF_int hF_sum
  -- the sum of the terms is the integrand
  have hG : ∀ t : ℝ, ∑' n, F n t = G k x (((2 : ℝ) : ℂ) + t * I) := fun t => by
    have hs : 1 < (pt t).re := by rw [pt_re]; norm_num
    have h2 : (((2 : ℝ) : ℂ) + t * I) = pt t := by simp [pt]
    rw [h2, G_pt, ← (hL k (pt t) hs).2, LSeries, ← tsum_mul_right]
  -- the integrals of the terms
  have hI : ∀ n, ∫ t, F n t = 2 * Real.pi * (f n * ((max (x - n) 0 : ℝ) : ℂ)) := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hF, hf]
    · exact integral_term_mul_K f x hx n hn
  unfold vint
  simp_rw [← hG]
  rw [← hex]
  simp_rw [hI]
  rw [tsum_mul_left, ← mul_assoc]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  rw [inv_mul_cancel₀ hpi, one_mul]
  -- the sum is finite
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊)]
  · unfold A1
    push_cast
    refine Finset.sum_congr rfl fun n hn => ?_
    have hle : (n : ℝ) ≤ x := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hx.le)
    rw [max_eq_left (by linarith)]
    push_cast
    rfl
  · intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [hf]
    have hlt : x < n := by
      apply Nat.lt_of_floor_lt
      by_contra hcon
      exact hn (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn0, not_lt.mp hcon⟩)
    rw [max_eq_right (by linarith)]
    simp

end Piltz
