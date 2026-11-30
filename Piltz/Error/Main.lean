/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.

The integral over the critical line of the smoothed Perron integrand changes by O(x^(1/2+ε)) when x moves by 1,
under the Lindelöf hypothesis. Only Mathlib (Apache-2.0) is used; no third-party code is copied.
-/
import Piltz.Interfaces

namespace Piltz

open Complex MeasureTheory

/-! ### The critical line -/

lemma line_re (t : ℝ) : (1 / 2 + t * I : ℂ).re = 1 / 2 := by simp

lemma line_im (t : ℝ) : (1 / 2 + t * I : ℂ).im = t := by simp

lemma line_add_one_re (t : ℝ) : (1 / 2 + t * I + 1 : ℂ).re = 3 / 2 := by
  rw [Complex.add_re, line_re]; norm_num

lemma line_add_one_im (t : ℝ) : (1 / 2 + t * I + 1 : ℂ).im = t := by
  rw [Complex.add_im, line_im]; simp

lemma line_ne_zero (t : ℝ) : (1 / 2 + t * I : ℂ) ≠ 0 := by
  intro h
  have := line_re t
  rw [h] at this
  norm_num at this

lemma line_ne_one (t : ℝ) : (1 / 2 + t * I : ℂ) ≠ 1 := by
  intro h
  have := line_re t
  rw [h] at this
  norm_num at this

lemma line_add_one_ne_zero (t : ℝ) : (1 / 2 + t * I + 1 : ℂ) ≠ 0 := by
  intro h
  have := line_add_one_re t
  rw [h] at this
  norm_num at this

lemma line_norm_ge (t : ℝ) : (1 + |t|) / 3 ≤ ‖(1 / 2 + t * I : ℂ)‖ := by
  have h1 := Complex.abs_re_le_norm (1 / 2 + t * I : ℂ)
  have h2 := Complex.abs_im_le_norm (1 / 2 + t * I : ℂ)
  rw [line_re, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
  rw [line_im] at h2
  linarith

lemma line_add_one_norm_ge (t : ℝ) : (1 + |t|) / 3 ≤ ‖(1 / 2 + t * I + 1 : ℂ)‖ := by
  have h1 := Complex.abs_re_le_norm (1 / 2 + t * I + 1 : ℂ)
  have h2 := Complex.abs_im_le_norm (1 / 2 + t * I + 1 : ℂ)
  rw [line_add_one_re, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at h1
  rw [line_add_one_im] at h2
  linarith

/-! ### ζ on the critical line -/

lemma continuous_zeta_line : Continuous fun t : ℝ ↦ riemannZeta (1 / 2 + t * I) := by
  rw [continuous_iff_continuousAt]
  intro t
  have h : ContinuousAt riemannZeta (1 / 2 + t * I) :=
    (differentiableAt_riemannZeta (line_ne_one t)).continuousAt
  exact ContinuousAt.comp (f := fun t : ℝ ↦ (1 / 2 + t * I : ℂ)) h (by fun_prop)

/-- Lindelöf, in a form valid for all real t. -/
lemma zeta_line_bound (hL : LindelofHypothesis) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, ‖riemannZeta (1 / 2 + t * I)‖ ≤ A * (1 + |t|) ^ δ := by
  obtain ⟨C, hC⟩ := hL δ hδ
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    continuous_zeta_line.continuousOn
  refine ⟨|C| + |M|, by positivity, fun t ↦ ?_⟩
  have hbase : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
  have hpow : (1 : ℝ) ≤ (1 + |t|) ^ δ := Real.one_le_rpow hbase hδ.le
  rcases le_or_gt 1 |t| with ht | ht
  · calc ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ δ := hC t ht
      _ ≤ |C| * (1 + |t|) ^ δ := by
          apply mul_le_mul (le_abs_self C) _ (by positivity) (abs_nonneg C)
          exact Real.rpow_le_rpow (abs_nonneg t) (by linarith) hδ.le
      _ ≤ (|C| + |M|) * (1 + |t|) ^ δ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith [abs_nonneg M]
  · have htm : t ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [abs_lt] at ht; exact ⟨ht.1.le, ht.2.le⟩
    calc ‖riemannZeta (1 / 2 + t * I)‖ ≤ M := hM t htm
      _ ≤ |M| * 1 := by rw [mul_one]; exact le_abs_self M
      _ ≤ (|C| + |M|) * (1 + |t|) ^ δ := by
          apply mul_le_mul _ hpow zero_le_one (by positivity)
          linarith [abs_nonneg C]

/-- Lindelöf for ζ^k, valid for all real t. -/
lemma zeta_pow_line_bound (hL : LindelofHypothesis) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, ‖riemannZeta (1 / 2 + t * I)‖ ^ k ≤ B * (1 + |t|) ^ η := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hδ : 0 < η / ((k : ℝ) + 1) := by positivity
  obtain ⟨A, hA0, hA⟩ := zeta_line_bound hL hδ
  refine ⟨A ^ k, by positivity, fun t ↦ ?_⟩
  have hbase : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
  calc ‖riemannZeta (1 / 2 + t * I)‖ ^ k ≤ (A * (1 + |t|) ^ (η / ((k : ℝ) + 1))) ^ k :=
        pow_le_pow_left₀ (norm_nonneg _) (hA t) k
    _ = A ^ k * (1 + |t|) ^ (η / ((k : ℝ) + 1) * k) := by
        rw [mul_pow, ← Real.rpow_natCast ((1 + |t|) ^ (η / ((k : ℝ) + 1))) k,
          ← Real.rpow_mul (by linarith)]
    _ ≤ A ^ k * (1 + |t|) ^ η := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le hbase
        rw [div_mul_eq_mul_div, div_le_iff₀ hk]
        nlinarith [hη, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-! ### The integrand on the critical line -/

lemma norm_G_line (k : ℕ) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ‖G k x (1 / 2 + t * I)‖ = ‖riemannZeta (1 / 2 + t * I)‖ ^ k * x ^ (3 / 2 : ℝ) /
      (‖(1 / 2 + t * I : ℂ)‖ * ‖(1 / 2 + t * I + 1 : ℂ)‖) := by
  rw [G, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hx,
    line_add_one_re]

lemma continuous_G_line (k : ℕ) {x : ℝ} (hx : 0 < x) :
    Continuous fun t : ℝ ↦ G k x (1 / 2 + t * I) := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hlin : Continuous fun t : ℝ ↦ (1 / 2 + t * I : ℂ) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hlin1 : Continuous fun t : ℝ ↦ (1 / 2 + t * I + 1 : ℂ) := hlin.add continuous_const
  have hexp : Continuous fun t : ℝ ↦ (x : ℂ) ^ (1 / 2 + t * I + 1 : ℂ) :=
    hlin1.const_cpow (Or.inl hx')
  have hnum : Continuous fun t : ℝ ↦
      riemannZeta (1 / 2 + t * I) ^ k * (x : ℂ) ^ (1 / 2 + t * I + 1 : ℂ) :=
    (continuous_zeta_line.pow k).mul hexp
  have hden : Continuous fun t : ℝ ↦ (1 / 2 + t * I : ℂ) * (1 / 2 + t * I + 1 : ℂ) :=
    hlin.mul hlin1
  exact hnum.div hden fun t ↦ mul_ne_zero (line_ne_zero t) (line_add_one_ne_zero t)

lemma integrable_one_add_abs_rpow {r : ℝ} (hr : 1 < r) :
    Integrable (fun t : ℝ ↦ (1 + |t|) ^ (-r)) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := r) (by simpa using hr)
  simpa [Real.norm_eq_abs] using h

/-- Under the Lindelöf hypothesis the smoothed Perron integrand is integrable on the critical line. -/
theorem integrable_G_line (hL : LindelofHypothesis) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    Integrable (fun t : ℝ ↦ G k x (1 / 2 + t * I)) := by
  obtain ⟨B, hB0, hB⟩ := zeta_pow_line_bound hL k (η := 1 / 2) (by norm_num)
  have hdom : Integrable (fun t : ℝ ↦ 9 * B * x ^ (3 / 2 : ℝ) * (1 + |t|) ^ (-(3 / 2 : ℝ))) :=
    (integrable_one_add_abs_rpow (r := 3 / 2) (by norm_num)).const_mul _
  refine hdom.mono' (continuous_G_line k hx).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [norm_G_line k hx t]
  have hw : 0 < 1 + |t| := by positivity
  have h1 := line_norm_ge t
  have h2 := line_add_one_norm_ge t
  have hden : (1 + |t|) ^ 2 / 9 ≤ ‖(1 / 2 + t * I : ℂ)‖ * ‖(1 / 2 + t * I + 1 : ℂ)‖ := by
    calc (1 + |t|) ^ 2 / 9 = (1 + |t|) / 3 * ((1 + |t|) / 3) := by ring
      _ ≤ _ := mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
  have hx32 : 0 ≤ x ^ (3 / 2 : ℝ) := by positivity
  have hw12 : 0 ≤ (1 + |t|) ^ (1 / 2 : ℝ) := by positivity
  calc ‖riemannZeta (1 / 2 + t * I)‖ ^ k * x ^ (3 / 2 : ℝ) /
        (‖(1 / 2 + t * I : ℂ)‖ * ‖(1 / 2 + t * I + 1 : ℂ)‖)
      ≤ B * (1 + |t|) ^ (1 / 2 : ℝ) * x ^ (3 / 2 : ℝ) / ((1 + |t|) ^ 2 / 9) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (hB t) hx32) (by positivity) hden
    _ = 9 * B * x ^ (3 / 2 : ℝ) * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
        have e : (1 + |t|) ^ (-(3 / 2 : ℝ)) = (1 + |t|) ^ (1 / 2 : ℝ) / (1 + |t|) ^ 2 := by
          rw [← Real.rpow_natCast (1 + |t|) 2, ← Real.rpow_sub hw]; norm_num
        rw [e]; field_simp

/-! ### The difference between x and x + 1 -/

/-- (y^(s+1) - x^(s+1))/(s+1) = ∫_x^y u^s du is at most (y - x) y^(1/2) on the critical line. -/
lemma norm_cpow_diff_le_one {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ‖(((x + 1 : ℝ) : ℂ) ^ ((1 / 2 + t * I : ℂ) + 1) - (x : ℂ) ^ ((1 / 2 + t * I : ℂ) + 1)) /
      ((1 / 2 + t * I : ℂ) + 1)‖ ≤ (x + 1) ^ (1 / 2 : ℝ) := by
  have hint := integral_cpow (a := x) (b := x + 1) (r := (1 / 2 + t * I : ℂ))
    (Or.inl (by rw [line_re]; norm_num))
  rw [← hint]
  have key : ∀ u ∈ Set.uIoc x (x + 1), ‖(u : ℂ) ^ (1 / 2 + t * I : ℂ)‖ ≤ (x + 1) ^ (1 / 2 : ℝ) := by
    intro u hu
    rw [Set.uIoc_of_le (by linarith)] at hu
    have hu0 : 0 < u := by linarith [hu.1]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0, line_re]
    exact Real.rpow_le_rpow hu0.le hu.2 (by norm_num)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const key
  have h1 : |x + 1 - x| = 1 := by simp
  rw [h1, mul_one] at h
  exact h

/-- The trivial bound for the same quantity, with decay in t. -/
lemma norm_cpow_diff_le_two {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ‖(((x + 1 : ℝ) : ℂ) ^ ((1 / 2 + t * I : ℂ) + 1) - (x : ℂ) ^ ((1 / 2 + t * I : ℂ) + 1)) /
      ((1 / 2 + t * I : ℂ) + 1)‖ ≤ (x + 1) ^ (1 / 2 : ℝ) * (6 * (x + 1) / (1 + |t|)) := by
  have hy : 0 < x + 1 := by linarith
  have hw : 0 < 1 + |t| := by positivity
  have h2 := line_add_one_norm_ge t
  have hy32 : (x + 1) ^ (3 / 2 : ℝ) = (x + 1) ^ (1 / 2 : ℝ) * (x + 1) := by
    rw [← Real.rpow_add_one hy.ne']; norm_num
  have hnum : ‖((x + 1 : ℝ) : ℂ) ^ ((1 / 2 + t * I : ℂ) + 1) - (x : ℂ) ^ ((1 / 2 + t * I : ℂ) + 1)‖
      ≤ 2 * (x + 1) ^ (3 / 2 : ℝ) := by
    calc _ ≤ ‖((x + 1 : ℝ) : ℂ) ^ ((1 / 2 + t * I : ℂ) + 1)‖ + ‖(x : ℂ) ^ ((1 / 2 + t * I : ℂ) + 1)‖ :=
          norm_sub_le _ _
      _ = (x + 1) ^ (3 / 2 : ℝ) + x ^ (3 / 2 : ℝ) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hy, Complex.norm_cpow_eq_rpow_re_of_pos hx,
            line_add_one_re]
      _ ≤ 2 * (x + 1) ^ (3 / 2 : ℝ) := by
          have : x ^ (3 / 2 : ℝ) ≤ (x + 1) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow hx.le (by linarith) (by norm_num)
          linarith
  rw [norm_div]
  calc _ ≤ 2 * (x + 1) ^ (3 / 2 : ℝ) / ((1 + |t|) / 3) :=
        div_le_div₀ (by positivity) hnum (by positivity) h2
    _ = (x + 1) ^ (1 / 2 : ℝ) * (6 * (x + 1) / (1 + |t|)) := by
        rw [hy32]; field_simp; ring

/-- Interpolation of the two bounds. -/
lemma norm_cpow_diff_le {x : ℝ} (hx : 0 < x) (t : ℝ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ‖(((x + 1 : ℝ) : ℂ) ^ ((1 / 2 + t * I : ℂ) + 1) - (x : ℂ) ^ ((1 / 2 + t * I : ℂ) + 1)) /
      ((1 / 2 + t * I : ℂ) + 1)‖ ≤
      (x + 1) ^ (1 / 2 : ℝ) * ((6 * (x + 1)) ^ θ * (1 + |t|) ^ (-θ)) := by
  have hy : 0 < x + 1 := by linarith
  have hw : 0 < 1 + |t| := by positivity
  have hc : 0 < 6 * (x + 1) / (1 + |t|) := by positivity
  have hy12 : 0 ≤ (x + 1) ^ (1 / 2 : ℝ) := by positivity
  have e : (6 * (x + 1)) ^ θ * (1 + |t|) ^ (-θ) = (6 * (x + 1) / (1 + |t|)) ^ θ := by
    rw [Real.div_rpow (by positivity) hw.le, Real.rpow_neg hw.le, div_eq_mul_inv]
  rw [e]
  rcases le_or_gt 1 (6 * (x + 1) / (1 + |t|)) with h | h
  · calc _ ≤ (x + 1) ^ (1 / 2 : ℝ) * 1 := by rw [mul_one]; exact norm_cpow_diff_le_one hx t
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_le_rpow h hθ0) hy12
  · calc _ ≤ (x + 1) ^ (1 / 2 : ℝ) * (6 * (x + 1) / (1 + |t|)) := norm_cpow_diff_le_two hx t
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hy12
          have := Real.rpow_le_rpow_of_exponent_ge hc h.le hθ1
          rwa [Real.rpow_one] at this

lemma G_sub (k : ℕ) (x : ℝ) (s : ℂ) :
    G k (x + 1) s - G k x s = riemannZeta s ^ k / s *
      ((((x + 1 : ℝ) : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1)) / (s + 1)) := by
  simp only [G, div_eq_mul_inv, mul_inv]; ring

/-- (E) The integral over the critical line changes by O(x^(1/2+ε)) when x moves by 1. -/
theorem errorDiff : Iface.ErrorDiff := by
  intro hL k ε hε
  have hη : 0 < min (ε / 2) (1 / 4) := lt_min (by positivity) (by norm_num)
  have hηε : 2 * min (ε / 2) (1 / 4) ≤ ε := by
    have := min_le_left (ε / 2) (1 / 4 : ℝ); linarith
  have hη1 : 2 * min (ε / 2) (1 / 4) ≤ 1 := by
    have := min_le_right (ε / 2) (1 / 4 : ℝ); linarith
  generalize min (ε / 2) (1 / 4) = η at hη hηε hη1
  obtain ⟨B, hB0, hB⟩ := zeta_pow_line_bound hL k hη
  have hJint : Integrable (fun t : ℝ ↦ (1 + |t|) ^ (-(1 + η))) :=
    integrable_one_add_abs_rpow (by linarith)
  have hJ0 : 0 ≤ ∫ t : ℝ, (1 + |t|) ^ (-(1 + η)) := integral_nonneg fun t ↦ by positivity
  refine ⟨3 * B * 6 ^ (2 * η) * 2 ^ (1 / 2 + ε) * ∫ t : ℝ, (1 + |t|) ^ (-(1 + η)), fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < x + 1 := by linarith
  have hhalf : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; rfl
  unfold vint
  rw [hhalf, ← integral_sub (integrable_G_line hL k hy0) (integrable_G_line hL k hx0)]
  have hpt : ∀ t : ℝ, ‖G k (x + 1) (1 / 2 + t * I) - G k x (1 / 2 + t * I)‖ ≤
      3 * B * ((x + 1) ^ (1 / 2 : ℝ) * (6 * (x + 1)) ^ (2 * η)) * (1 + |t|) ^ (-(1 + η)) := by
    intro t
    have hw : 0 < 1 + |t| := by positivity
    rw [G_sub, norm_mul, norm_div, norm_pow]
    have hE := norm_cpow_diff_le hx0 t (θ := 2 * η) (by linarith) hη1
    have hZ : ‖riemannZeta (1 / 2 + t * I)‖ ^ k / ‖(1 / 2 + t * I : ℂ)‖ ≤
        B * (1 + |t|) ^ η / ((1 + |t|) / 3) :=
      div_le_div₀ (by positivity) (hB t) (by positivity) (line_norm_ge t)
    have e : (1 + |t|) ^ (-(1 + η)) = (1 + |t|) ^ η * (1 + |t|)⁻¹ * (1 + |t|) ^ (-(2 * η)) := by
      rw [← Real.rpow_neg_one (1 + |t|), ← Real.rpow_add hw, ← Real.rpow_add hw]
      congr 1; ring
    calc _ ≤ B * (1 + |t|) ^ η / ((1 + |t|) / 3) *
          ((x + 1) ^ (1 / 2 : ℝ) * ((6 * (x + 1)) ^ (2 * η) * (1 + |t|) ^ (-(2 * η)))) :=
          mul_le_mul hZ hE (norm_nonneg _) (by positivity)
      _ = _ := by rw [e]; field_simp
  have hY : (x + 1) ^ (1 / 2 : ℝ) * (6 * (x + 1)) ^ (2 * η) ≤
      6 ^ (2 * η) * 2 ^ (1 / 2 + ε) * x ^ (1 / 2 + ε) := by
    rw [Real.mul_rpow (by norm_num) hy0.le]
    calc (x + 1) ^ (1 / 2 : ℝ) * (6 ^ (2 * η) * (x + 1) ^ (2 * η))
        = 6 ^ (2 * η) * (x + 1) ^ (1 / 2 + 2 * η) := by rw [Real.rpow_add hy0]; ring
      _ ≤ 6 ^ (2 * η) * (2 * x) ^ (1 / 2 + ε) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc (x + 1) ^ (1 / 2 + 2 * η) ≤ (x + 1) ^ (1 / 2 + ε) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
            _ ≤ (2 * x) ^ (1 / 2 + ε) := Real.rpow_le_rpow hy0.le (by linarith) (by positivity)
      _ = 6 ^ (2 * η) * 2 ^ (1 / 2 + ε) * x ^ (1 / 2 + ε) := by
          rw [Real.mul_rpow (by norm_num) hx0.le]; ring
  calc ‖∫ t : ℝ, (G k (x + 1) (1 / 2 + t * I) - G k x (1 / 2 + t * I))‖
      ≤ ∫ t : ℝ, 3 * B * ((x + 1) ^ (1 / 2 : ℝ) * (6 * (x + 1)) ^ (2 * η)) *
          (1 + |t|) ^ (-(1 + η)) :=
        norm_integral_le_of_norm_le (hJint.const_mul _) (Filter.Eventually.of_forall hpt)
    _ = 3 * B * ((x + 1) ^ (1 / 2 : ℝ) * (6 * (x + 1)) ^ (2 * η)) *
          ∫ t : ℝ, (1 + |t|) ^ (-(1 + η)) := integral_const_mul _ _
    _ ≤ 3 * B * (6 ^ (2 * η) * 2 ^ (1 / 2 + ε) * x ^ (1 / 2 + ε)) *
          ∫ t : ℝ, (1 + |t|) ^ (-(1 + η)) := by
        apply mul_le_mul_of_nonneg_right _ hJ0
        exact mul_le_mul_of_nonneg_left hY (by positivity)
    _ = 3 * B * 6 ^ (2 * η) * 2 ^ (1 / 2 + ε) * (∫ t : ℝ, (1 + |t|) ^ (-(1 + η))) *
          x ^ (1 / 2 + ε) := by ring

end Piltz
