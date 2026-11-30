/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Piltz.Interfaces

/-!
# Assembly: Lindelöf ⟹ Δ_k(x) ≪ x^(1/2+ε)

From the pieces (smoothed Perron formula, contour shift, error integral, main-term smoothing) and the
monotonicity of `D_k`:
`D_k(x) ≤ A1(x+1) - A1(x) ≤ D_k(x+1)`, where `A1(x) = ∑_{n ≤ x} d_k(n)(x-n) = ∫₀ˣ D_k`.
-/

namespace Piltz

open Complex

/-- `A1(x+1) - A1(x) = D_k(x) + d_k(⌊x⌋+1)(x - ⌊x⌋)`. -/
lemma A1_diff (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    A1 k (x + 1) - A1 k x = summatory k x + (dk k (⌊x⌋₊ + 1) : ℝ) * (x - ⌊x⌋₊) := by
  unfold A1 summatory
  rw [Nat.floor_add_one hx, Finset.sum_Icc_succ_top (by omega)]
  have h : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (dk k n : ℝ) * (x + 1 - n)
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (dk k n : ℝ) * (x - n) + ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (dk k n : ℝ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  rw [h]
  push_cast
  ring

lemma summatory_succ (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    summatory k (x + 1) = summatory k x + (dk k (⌊x⌋₊ + 1) : ℝ) := by
  unfold summatory
  rw [Nat.floor_add_one hx, Finset.sum_Icc_succ_top (by omega)]

lemma summatory_le_A1_diff (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    summatory k x ≤ A1 k (x + 1) - A1 k x := by
  rw [A1_diff k hx]
  have h1 : (0 : ℝ) ≤ (dk k (⌊x⌋₊ + 1) : ℝ) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ x - ⌊x⌋₊ := sub_nonneg.mpr (Nat.floor_le hx)
  nlinarith [mul_nonneg h1 h2]

lemma A1_diff_le_summatory (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    A1 k (x + 1) - A1 k x ≤ summatory k (x + 1) := by
  rw [A1_diff k hx, summatory_succ k hx]
  have h1 : (0 : ℝ) ≤ (dk k (⌊x⌋₊ + 1) : ℝ) := Nat.cast_nonneg _
  have h2 : x - ⌊x⌋₊ ≤ 1 := by linarith [Nat.lt_floor_add_one x]
  nlinarith [mul_le_mul_of_nonneg_left h2 h1]

/-- The main term is bounded on `[1, 2]`. -/
lemma mainTermC_bdd (k : ℕ) : ∃ K : ℝ, ∀ x : ℝ, 1 ≤ x → x ≤ 2 → ‖mainTermC k x‖ ≤ K := by
  have hcont : ContinuousOn riemannZeta (Metric.sphere (1 : ℂ) (1 / 2)) := by
    intro s hs
    have hs1 : s ≠ 1 := by
      rintro rfl
      simp at hs
    exact (differentiableAt_riemannZeta hs1).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_sphere (1 : ℂ) (1 / 2)).exists_bound_of_continuousOn hcont
  refine ⟨B ^ k * 8, fun x hx1 hx2 ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hbound : ∀ s ∈ Metric.sphere (1 : ℂ) (1 / 2),
      ‖riemannZeta s ^ k * (x : ℂ) ^ s / s‖ ≤ B ^ k * 16 := by
    intro s hs
    have hs' : ‖s - 1‖ = 1 / 2 := by simpa [dist_eq_norm] using hs
    have hre : s.re ≤ 3 / 2 := by
      have := (Complex.abs_re_le_norm (s - 1))
      rw [hs'] at this
      have h2 := (abs_le.mp this).2
      simp at h2
      linarith
    have hnorm : 1 / 2 ≤ ‖s‖ := by
      have := norm_sub_norm_le (1 : ℂ) (1 - s)
      have h3 : ‖(1 : ℂ) - s‖ = 1 / 2 := by rw [← norm_neg]; simpa using hs'
      have h4 : (1 : ℂ) - (1 - s) = s := by ring
      rw [h4, h3, norm_one] at this
      linarith
    have hz : ‖riemannZeta s ^ k‖ ≤ B ^ k := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hB s hs) k
    have hBk : 0 ≤ B ^ k := le_trans (norm_nonneg _) hz
    have hx : ‖(x : ℂ) ^ s‖ ≤ 8 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      calc x ^ s.re ≤ x ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hre
        _ ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by linarith) hx2 (by norm_num)
        _ ≤ (2 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 8 := by norm_num
    rw [norm_div, norm_mul]
    have hs0 : 0 < ‖s‖ := by linarith
    rw [div_le_iff₀ hs0]
    calc ‖riemannZeta s ^ k‖ * ‖(x : ℂ) ^ s‖ ≤ B ^ k * 8 :=
          mul_le_mul hz hx (norm_nonneg _) hBk
      _ ≤ B ^ k * 16 * ‖s‖ := by nlinarith
  have hI := circleIntegral.norm_integral_le_of_norm_le_const (c := (1 : ℂ)) (R := 1 / 2)
    (by norm_num) hbound
  unfold mainTermC
  rw [norm_mul, norm_inv]
  have h2pi : ‖(2 * (Real.pi : ℂ) * I)‖ = 2 * Real.pi := by
    simp [abs_of_pos Real.pi_pos]
  rw [h2pi]
  have hpi := Real.pi_pos
  rw [inv_mul_le_iff₀ (by positivity)]
  calc ‖∮ s in C(1, 1 / 2), riemannZeta s ^ k * (x : ℂ) ^ s / s‖
      ≤ 2 * Real.pi * (1 / 2) * (B ^ k * 16) := hI
    _ = 2 * Real.pi * (B ^ k * 8) := by ring

/-- Assembly of the pieces. -/
theorem piltzOfLindelof_of (hP : Iface.PerronSmooth) (hS : Iface.ContourShift)
    (hStrip : Iface.StripOfLindelof) (hE : Iface.ErrorDiff) (hM : Iface.MainDiff)
    (hR : Iface.MainTermReal) : Iface.PiltzOfLindelof := by
  intro hLH k _ ε hε
  have hSB : StripBound := hStrip hLH
  obtain ⟨CE, hCE⟩ := hE hLH k ε hε
  obtain ⟨CM, hCM⟩ := hM k
  obtain ⟨K, hK⟩ := mainTermC_bdd k
  -- the smoothed formula
  have hA : ∀ x : ℝ, 0 < x →
      (A1 k x : ℂ) = M1C k x + (2 * Real.pi : ℂ)⁻¹ * vint (G k x) (1 / 2) := fun x hx ↦ by
    rw [hP k x hx, hS hSB k x hx]
  have h2pi : ‖(2 * Real.pi : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    have : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by simp [abs_of_pos Real.pi_pos]
    rw [this]
    have := Real.pi_gt_three
    exact inv_le_one_of_one_le₀ (by linarith)
  -- one-step estimate
  have hstep : ∀ y : ℝ, 1 ≤ y →
      |A1 k (y + 1) - A1 k y - mainTerm k y| ≤ CM * y ^ (1 / 2 : ℝ) + CE * y ^ (1 / 2 + ε) := by
    intro y hy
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
        ≤ CM * y ^ (1 / 2 : ℝ) + CE * y ^ (1 / 2 + ε) := by
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add (hCM y hy).1 ?_)
      rw [norm_mul]
      calc ‖(2 * Real.pi : ℂ)⁻¹‖ * ‖vint (G k (y + 1)) (1 / 2) - vint (G k y) (1 / 2)‖
          ≤ 1 * ‖vint (G k (y + 1)) (1 / 2) - vint (G k y) (1 / 2)‖ :=
            mul_le_mul_of_nonneg_right h2pi (norm_nonneg _)
        _ ≤ CE * y ^ (1 / 2 + ε) := by rw [one_mul]; exact hCE y hy
    rwa [Complex.norm_real, Real.norm_eq_abs] at hn
  have hmstep : ∀ y : ℝ, 1 ≤ y → |mainTerm k (y + 1) - mainTerm k y| ≤ CM * y ^ (1 / 2 : ℝ) := by
    intro y hy
    have := (hCM y hy).2
    have h2 : |(mainTermC k (y + 1) - mainTermC k y).re| ≤ ‖mainTermC k (y + 1) - mainTermC k y‖ :=
      Complex.abs_re_le_norm _
    simp only [Complex.sub_re] at h2
    exact h2.trans this
  -- constants are nonnegative
  have hCM0 : 0 ≤ CM := by
    have := (norm_nonneg _).trans (hCM 1 le_rfl).2
    simpa using this
  have hCE0 : 0 ≤ CE := by
    have := (norm_nonneg _).trans (hCE 1 le_rfl)
    simpa using this
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 1 le_rfl (by norm_num))
  refine ⟨2 * CM + CE + K, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hpow1 : x ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hpow0 : (1 : ℝ) ≤ x ^ (1 / 2 + ε) := Real.one_le_rpow hx (by linarith)
  have hpos : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
  rw [abs_le]
  constructor
  · -- lower bound
    rcases le_or_gt 2 x with h2 | h2
    · set y := x - 1 with hy
      have hy1 : 1 ≤ y := by linarith
      have hxy : x = y + 1 := by linarith
      have hD : A1 k (y + 1) - A1 k y ≤ summatory k x := by
        rw [hxy]; exact A1_diff_le_summatory k (by linarith)
      have h1 := (abs_le.mp (hstep y hy1)).1
      have h3 := (abs_le.mp (hmstep y hy1)).2
      rw [← hxy] at h3
      have hyx : y ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      have hyx' : y ^ (1 / 2 + ε) ≤ x ^ (1 / 2 + ε) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
      have hypos : 0 ≤ y ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
      have hypos' : 0 ≤ y ^ (1 / 2 + ε) := Real.rpow_nonneg (by linarith) _
      unfold Delta
      nlinarith [mul_le_mul_of_nonneg_left hyx hCM0, mul_le_mul_of_nonneg_left hyx' hCE0,
        mul_le_mul_of_nonneg_left hpow1 hCM0, mul_nonneg hK0 (le_trans zero_le_one hpow0)]
    · have hmt : mainTerm k x ≤ K := by
        have h := hK x hx h2.le
        have h2 : |(mainTermC k x).re| ≤ ‖mainTermC k x‖ := Complex.abs_re_le_norm _
        exact (le_abs_self _).trans (h2.trans h)
      have hD : 0 ≤ summatory k x := by
        unfold summatory
        exact Finset.sum_nonneg fun n _ ↦ Nat.cast_nonneg _
      unfold Delta
      nlinarith [mul_le_mul_of_nonneg_left hpow0 hK0, mul_nonneg hCM0 (le_trans zero_le_one hpow0),
        mul_nonneg hCE0 (le_trans zero_le_one hpow0)]
  · -- upper bound
    have hD := summatory_le_A1_diff k (x := x) hx0.le
    have h1 := (abs_le.mp (hstep x hx)).2
    unfold Delta
    nlinarith [mul_le_mul_of_nonneg_left hpow1 hCM0, mul_nonneg hK0 (le_trans zero_le_one hpow0),
      mul_nonneg hCM0 (le_trans zero_le_one hpow0), mul_nonneg hCE0 (le_trans zero_le_one hpow0)]

end Piltz
