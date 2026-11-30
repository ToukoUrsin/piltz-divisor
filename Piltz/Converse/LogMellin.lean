/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib

/-!
# Mellin transforms of functions cut off to (1, ∞)

* Piltz.Converse.trunc g is g · 1_{t > 1}; mellin (trunc g) w = ∫_1^∞ g(t) t^(w-1) dt.
* Piltz.Converse.mellin_trunc_logPow: for Re w < -1,
  ∫_1^∞ t (log t)^j t^(w-1) dt = j! / (-w-1)^(j+1), by induction on j, differentiating under the
  Mellin integral (mellin_hasDerivAt_of_isBigO_rpow).

Uses Mathlib only (Apache-2.0).
-/

namespace Piltz.Converse

open Complex Set Filter Asymptotics MeasureTheory
open scoped Topology

/-- g cut off to (1, ∞). -/
noncomputable def trunc (g : ℝ → ℂ) : ℝ → ℂ := (Ioi (1 : ℝ)).indicator g

lemma trunc_of_gt (g : ℝ → ℂ) {t : ℝ} (ht : 1 < t) : trunc g t = g t :=
  Set.indicator_of_mem (show t ∈ Ioi (1 : ℝ) from ht) g

lemma trunc_of_le (g : ℝ → ℂ) {t : ℝ} (ht : t ≤ 1) : trunc g t = 0 :=
  Set.indicator_of_notMem (show t ∉ Ioi (1 : ℝ) from not_lt.mpr ht) g

lemma trunc_bigO_zero (g : ℝ → ℂ) (b : ℝ) :
    trunc g =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ (-b)) := by
  refine IsBigO.of_bound 0 ?_
  filter_upwards [(eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
    nhdsWithin_le_nhds] with t ht
  rw [trunc_of_le g ht.le, norm_zero, zero_mul]

/-- A truncated function that is measurable and dominated on (1, ∞) by a continuous function is
locally integrable on (0, ∞). -/
lemma trunc_locallyIntegrableOn {g : ℝ → ℂ} (hg : Measurable (trunc g)) {h : ℝ → ℝ}
    (hh : Continuous h) (hb : ∀ t : ℝ, 1 < t → ‖g t‖ ≤ h t) :
    LocallyIntegrableOn (trunc g) (Ioi (0 : ℝ)) := by
  refine (hh.locallyIntegrable.locallyIntegrableOn (Ioi (0 : ℝ))).mono hg.aestronglyMeasurable ?_
  refine Eventually.of_forall fun t => ?_
  by_cases ht : 1 < t
  · rw [trunc_of_gt g ht]; exact (hb t ht).trans (Real.le_norm_self _)
  · rw [trunc_of_le g (not_lt.mp ht), norm_zero]; exact norm_nonneg _

lemma mellin_smul_trunc (g : ℝ → ℂ) (w : ℂ) :
    (fun t : ℝ => (t : ℂ) ^ (w - 1) • trunc g t) =
      (Ioi (1 : ℝ)).indicator (fun t : ℝ => g t * (t : ℂ) ^ (w - 1)) := by
  funext t
  by_cases ht : 1 < t
  · rw [trunc_of_gt g ht, Set.indicator_of_mem (show t ∈ Ioi (1 : ℝ) from ht), smul_eq_mul,
      mul_comm]
  · rw [trunc_of_le g (not_lt.mp ht), Set.indicator_of_notMem (show t ∉ Ioi (1 : ℝ) from ht),
      smul_zero]

lemma Ioi_one_inter : Ioi (1 : ℝ) ∩ Ioi (0 : ℝ) = Ioi 1 :=
  Set.inter_eq_left.mpr fun t (ht : 1 < t) => show (0 : ℝ) < t from lt_trans zero_lt_one ht

/-- mellin (trunc g) w = ∫_1^∞ g(t) t^(w-1) dt. -/
lemma mellin_trunc (g : ℝ → ℂ) (w : ℂ) :
    mellin (trunc g) w = ∫ t in Ioi (1 : ℝ), g t * (t : ℂ) ^ (w - 1) := by
  rw [mellin, mellin_smul_trunc, setIntegral_indicator measurableSet_Ioi, Set.inter_comm,
    Ioi_one_inter]

lemma mellinConvergent_trunc_iff (g : ℝ → ℂ) (w : ℂ) :
    MellinConvergent (trunc g) w ↔
      IntegrableOn (fun t : ℝ => g t * (t : ℂ) ^ (w - 1)) (Ioi (1 : ℝ)) := by
  rw [MellinConvergent, mellin_smul_trunc,
    integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet, Ioi_one_inter]

lemma mellin_add' {f g : ℝ → ℂ} {w : ℂ} (hf : MellinConvergent f w) (hg : MellinConvergent g w) :
    mellin (fun t => f t + g t) w = mellin f w + mellin g w := by
  simp only [mellin, smul_add]
  exact integral_add hf hg

lemma mellin_sum_const_mul (n : ℕ) (c : ℕ → ℂ) (f : ℕ → ℝ → ℂ) (w : ℂ)
    (h : ∀ j ∈ Finset.range n, MellinConvergent (f j) w) :
    MellinConvergent (fun t => ∑ j ∈ Finset.range n, c j * f j t) w ∧
      mellin (fun t => ∑ j ∈ Finset.range n, c j * f j t) w =
        ∑ j ∈ Finset.range n, c j * mellin (f j) w := by
  have heq : (fun t : ℝ => (t : ℂ) ^ (w - 1) • ∑ j ∈ Finset.range n, c j * f j t) =
      fun t : ℝ => ∑ j ∈ Finset.range n, c j * ((t : ℂ) ^ (w - 1) • f j t) := by
    funext t
    rw [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_mul]; ring
  have hint : ∀ j ∈ Finset.range n,
      Integrable (fun t : ℝ => c j * ((t : ℂ) ^ (w - 1) • f j t)) (volume.restrict (Ioi 0)) :=
    fun j hj => Integrable.const_mul (h j hj) (c j)
  refine ⟨?_, ?_⟩
  · rw [MellinConvergent, heq]; exact integrable_finsetSum _ hint
  · rw [mellin, heq, integral_finsetSum _ hint]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, mellin]

/-! ### The functions t (log t)^j -/

/-- t ↦ t (log t)^j, complex valued. -/
noncomputable def logPow (j : ℕ) (t : ℝ) : ℂ := ((t * Real.log t ^ j : ℝ) : ℂ)

lemma log_smul_trunc_logPow (j : ℕ) :
    (fun t : ℝ => Real.log t • trunc (logPow j) t) = trunc (logPow (j + 1)) := by
  funext t
  by_cases ht : 1 < t
  · rw [trunc_of_gt _ ht, trunc_of_gt _ ht, logPow, logPow, Complex.real_smul]
    push_cast; ring
  · rw [trunc_of_le _ (not_lt.mp ht), trunc_of_le _ (not_lt.mp ht), smul_zero]

lemma measurable_trunc_logPow (j : ℕ) : Measurable (trunc (logPow j)) := by
  refine Measurable.indicator ?_ measurableSet_Ioi
  exact Complex.measurable_ofReal.comp (measurable_id.mul (Real.measurable_log.pow_const j))

lemma norm_logPow_le (j : ℕ) {t : ℝ} (ht : 1 < t) : ‖logPow j t‖ ≤ t ^ (j + 1) := by
  have h0 : 0 ≤ Real.log t := Real.log_nonneg ht.le
  have h1 : Real.log t ≤ t := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have ht0 : 0 ≤ t := by linarith
  rw [logPow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0 (pow_nonneg h0 j)),
    pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 j) ht0

lemma trunc_logPow_locallyIntegrableOn (j : ℕ) :
    LocallyIntegrableOn (trunc (logPow j)) (Ioi (0 : ℝ)) :=
  trunc_locallyIntegrableOn (measurable_trunc_logPow j) (continuous_pow (j + 1))
    fun _ ht => norm_logPow_le j ht

lemma trunc_logPow_bigO_top (j : ℕ) :
    ∀ a : ℝ, a < -1 → trunc (logPow j) =O[atTop] (fun t : ℝ => t ^ (-a)) := by
  induction j with
  | zero =>
    intro a ha
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have ht0 : 0 ≤ t := by linarith
    rw [trunc_of_gt _ ht, logPow, pow_zero, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht0, one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht0 _)]
    exact Real.self_le_rpow_of_one_le ht.le (by linarith)
  | succ j ih =>
    intro a ha
    have h := isBigO_rpow_top_log_smul (a := (a - 1) / 2) (b := a) (by linarith)
      (ih ((a - 1) / 2) (by linarith))
    rwa [log_smul_trunc_logPow] at h

/-- ∫_1^∞ t (log t)^j t^(w-1) dt = j! / (-w-1)^(j+1) for Re w < -1 (absolutely convergent). -/
theorem mellin_trunc_logPow (j : ℕ) : ∀ w : ℂ, w.re < -1 →
    MellinConvergent (trunc (logPow j)) w ∧
      mellin (trunc (logPow j)) w = (j.factorial : ℂ) * ((-w - 1) ^ (j + 1))⁻¹ := by
  induction j with
  | zero =>
    intro w hw
    have hconv : MellinConvergent (trunc (logPow 0)) w :=
      mellinConvergent_of_isBigO_rpow (trunc_logPow_locallyIntegrableOn 0)
        (trunc_logPow_bigO_top 0 ((w.re - 1) / 2) (by linarith)) (by linarith)
        (trunc_bigO_zero _ (w.re - 1)) (by linarith)
    refine ⟨hconv, ?_⟩
    rw [mellin_trunc]
    have h1 : ∀ t ∈ Ioi (1 : ℝ), logPow 0 t * (t : ℂ) ^ (w - 1) = (t : ℂ) ^ w := by
      intro t ht
      have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
      have h2 : (t : ℂ) ^ w = (t : ℂ) * (t : ℂ) ^ (w - 1) := by
        conv_lhs => rw [show w = 1 + (w - 1) by ring, cpow_add _ _ ht0, cpow_one]
      rw [h2, logPow, pow_zero, mul_one]
    rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_Ioi_cpow_of_lt hw zero_lt_one]
    rw [ofReal_one, one_cpow, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one, one_mul,
      neg_div, ← inv_eq_one_div, ← inv_neg]
    congr 1; ring
  | succ j ih =>
    intro w hw
    have hd := mellin_hasDerivAt_of_isBigO_rpow (s := w) (trunc_logPow_locallyIntegrableOn j)
      (trunc_logPow_bigO_top j ((w.re - 1) / 2) (by linarith)) (by linarith)
      (trunc_bigO_zero _ (w.re - 1)) (by linarith)
    rw [log_smul_trunc_logPow] at hd
    refine ⟨hd.1, ?_⟩
    have hev : (fun z : ℂ => (j.factorial : ℂ) * ((-z - 1) ^ (j + 1))⁻¹) =ᶠ[𝓝 w]
        mellin (trunc (logPow j)) := by
      have hopen : IsOpen {z : ℂ | z.re < -1} := isOpen_lt continuous_re continuous_const
      filter_upwards [hopen.mem_nhds hw] with z hz using (ih z hz).2.symm
    have hne : -w - 1 ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      simp only [sub_re, neg_re, one_re, zero_re] at h'
      linarith
    have h1 : HasDerivAt (fun z : ℂ => -z - 1) (-1) w := (hasDerivAt_id w).neg.sub_const 1
    have h3 := ((h1.pow (j + 1)).inv (pow_ne_zero _ hne)).const_mul (j.factorial : ℂ)
    have h4 := hd.2.congr_of_eventuallyEq hev
    simp only [Pi.pow_apply] at h3
    rw [h4.unique h3, Nat.factorial_succ]
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

end Piltz.Converse
