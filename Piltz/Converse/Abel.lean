/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Piltz.Interfaces
import Piltz.Converse.LogMellin

/-!
# From Δ_k(x) ≪ x^θ to a bound for ζ to the right of Re s = θ

Fix k ≥ 1, a real polynomial P of degree < k with mainTerm k x = x P(log x) for x > 0 (interface
MainTermPoly), and a bound |Δ_k(x)| ≤ C x^θ for x ≥ 1 with 0 ≤ θ ≤ 2.

* Abel summation (Mathlib, LSeries_eq_mul_integral) and the interface DkLSeries give, for Re s > 2,
  ζ(s)^k = s ∫_1^∞ D_k(x) x^(-s-1) dx.
* D_k(x) = x P(log x) + Δ_k(x) and ∫_1^∞ x (log x)^j x^(-s-1) dx = j!/(s-1)^(j+1) give, for Re s > 2,
  ζ(s)^k = s ∑_j p_j j!/(s-1)^(j+1) + s I_k(s),   I_k(s) = ∫_1^∞ Δ_k(x) x^(-s-1) dx  (zeta_pow_eq).
* I_k is holomorphic on Re s > θ with ‖I_k(s)‖ ≤ C/(Re s - θ).
* Multiplying by (s-1)^k and using the identity theorem on the half-plane Re s > θ:
  ((s-1)ζ(s))^k = s ∑_j p_j j! (s-1)^(k-1-j) + (s-1)^k s I_k(s) for Re s > θ (zeta₁_pow_eq).
* Hence ‖ζ(σ+it)‖^k ≤ 3 (∑_j |p_j| j! + C/δ) |t| for θ + δ ≤ σ ≤ 2, |t| ≥ 1 (norm_zeta_pow_le).

Uses Mathlib only (Apache-2.0).
-/

namespace Piltz.Converse

open Complex Set Filter Asymptotics MeasureTheory
open scoped Topology

/-- D_k as a complex valued function. -/
noncomputable def Dfun (k : ℕ) (t : ℝ) : ℂ := ((summatory k t : ℝ) : ℂ)

/-- Δ_k as a complex valued function. -/
noncomputable def Efun (k : ℕ) (t : ℝ) : ℂ := ((Delta k t : ℝ) : ℂ)

/-- I_k(s) = ∫_1^∞ Δ_k(x) x^(-s-1) dx. -/
noncomputable def Iint (k : ℕ) (s : ℂ) : ℂ := mellin (trunc (Efun k)) (-s)

/-- The polynomial ∑_{j<k} p_j j! (s-1)^(k-1-j). -/
noncomputable def Qfun (k : ℕ) (P : Polynomial ℝ) (s : ℂ) : ℂ :=
  ∑ j ∈ Finset.range k, (P.coeff j : ℂ) * ((j.factorial : ℂ) * (s - 1) ^ (k - 1 - j))

lemma measurable_summatory (k : ℕ) : Measurable (summatory k) := by
  have h : summatory k =
      (fun n : ℕ => ∑ i ∈ Finset.Icc 1 n, (dk k i : ℝ)) ∘ (fun x : ℝ => ⌊x⌋₊) := rfl
  rw [h]
  exact measurable_from_nat.comp Nat.measurable_floor

lemma riemannZeta₁_eq' {s : ℂ} (hs1 : s ≠ 1) : riemannZeta₁ s = (s - 1) * riemannZeta s := by
  have h : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  rw [riemannZeta_eq_inv_sub_mul hs1, ← mul_assoc, mul_inv_cancel₀ h, one_mul]

section

variable {k : ℕ} {P : Polynomial ℝ} {C θ : ℝ}

lemma measurable_trunc_Efun (hP : ∀ x : ℝ, 0 < x → mainTerm k x = x * P.eval (Real.log x)) :
    Measurable (trunc (Efun k)) := by
  have h : trunc (Efun k) = (Ioi (1 : ℝ)).indicator
      (fun t : ℝ => ((summatory k t - t * P.eval (Real.log t) : ℝ) : ℂ)) := by
    funext t
    by_cases ht : 1 < t
    · rw [trunc_of_gt _ ht, Set.indicator_of_mem (show t ∈ Ioi (1 : ℝ) from ht), Efun, Delta,
        hP t (by linarith)]
    · rw [trunc_of_le _ (not_lt.mp ht), Set.indicator_of_notMem (show t ∉ Ioi (1 : ℝ) from ht)]
  rw [h]
  refine Measurable.indicator ?_ measurableSet_Ioi
  exact Complex.measurable_ofReal.comp ((measurable_summatory k).sub
    (measurable_id.mul (P.continuous.measurable.comp Real.measurable_log)))

lemma norm_Efun_le (hΔ : ∀ x : ℝ, 1 ≤ x → |Delta k x| ≤ C * x ^ θ) {t : ℝ} (ht : 1 < t) :
    ‖Efun k t‖ ≤ C * t ^ θ := by
  rw [Efun, Complex.norm_real, Real.norm_eq_abs]; exact hΔ t ht.le

lemma C_nonneg (hΔ : ∀ x : ℝ, 1 ≤ x → |Delta k x| ≤ C * x ^ θ) : 0 ≤ C := by
  have h := hΔ 1 le_rfl
  rw [Real.one_rpow, mul_one] at h
  exact (abs_nonneg _).trans h

lemma trunc_Efun_locallyIntegrableOn
    (hP : ∀ x : ℝ, 0 < x → mainTerm k x = x * P.eval (Real.log x))
    (hΔ : ∀ x : ℝ, 1 ≤ x → |Delta k x| ≤ C * x ^ θ) (hθ : 0 ≤ θ) :
    LocallyIntegrableOn (trunc (Efun k)) (Ioi (0 : ℝ)) :=
  trunc_locallyIntegrableOn (h := fun t => C * t ^ θ) (measurable_trunc_Efun hP)
    (continuous_const.mul (Real.continuous_rpow_const hθ)) fun _ ht => norm_Efun_le hΔ ht

lemma trunc_Efun_bigO_top (hΔ : ∀ x : ℝ, 1 ≤ x → |Delta k x| ≤ C * x ^ θ) {ρ : ℝ} (hρ : θ ≤ ρ) :
    trunc (Efun k) =O[atTop] (fun t : ℝ => t ^ (-(-ρ))) := by
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have ht0 : 0 ≤ t := by linarith
  rw [trunc_of_gt _ ht, neg_neg, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht0 _)]
  exact (norm_Efun_le hΔ ht).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ht.le hρ) (C_nonneg hΔ))

lemma mellinConvergent_trunc_Efun
    (hP : ∀ x : ℝ, 0 < x → mainTerm k x = x * P.eval (Real.log x))
    (hΔ : ∀ x : ℝ, 1 ≤ x → |Delta k x| ≤ C * x ^ θ) (hθ : 0 ≤ θ) {s : ℂ} (hs : θ < s.re) :
    MellinConvergent (trunc (Efun k)) (-s) :=
  mellinConvergent_of_isBigO_rpow (trunc_Efun_locallyIntegrableOn hP hΔ hθ)
    (trunc_Efun_bigO_top hΔ le_rfl) (by rw [neg_re]; linarith)
    (trunc_bigO_zero _ ((-s).re - 1)) (by linarith)

/-- I_k is holomorphic on Re s > θ. -/
lemma differentiableAt_Iint
    (hP : ∀ x : ℝ, 0 < x → mainTerm k x = x * P.eval (Real.log x))
    (hΔ : ∀ x : ℝ, 1 ≤ x → |Delta k x| ≤ C * x ^ θ) (hθ : 0 ≤ θ) {s : ℂ} (hs : θ < s.re) :
    DifferentiableAt ℂ (Iint k) s := by
  have hm : DifferentiableAt ℂ (mellin (trunc (Efun k))) (-s) :=
    mellin_differentiableAt_of_isBigO_rpow (trunc_Efun_locallyIntegrableOn hP hΔ hθ)
      (trunc_Efun_bigO_top hΔ le_rfl) (by rw [neg_re]; linarith)
      (trunc_bigO_zero _ ((-s).re - 1)) (by linarith)
  have heq : Iint k = fun z => mellin (trunc (Efun k)) (-z) := rfl
  rw [heq]
  exact hm.comp s differentiableAt_id.neg

/-- ‖I_k(s)‖ ≤ C/(Re s - θ). -/
lemma norm_Iint_le (hΔ : ∀ x : ℝ, 1 ≤ x → |Delta k x| ≤ C * x ^ θ) {s : ℂ} (hs : θ < s.re) :
    ‖Iint k s‖ ≤ C / (s.re - θ) := by
  have hexp : θ - s.re - 1 < -1 := by linarith
  rw [Iint, mellin_trunc]
  calc ‖∫ t in Ioi (1 : ℝ), Efun k t * (t : ℂ) ^ (-s - 1)‖
      ≤ ∫ t in Ioi (1 : ℝ), C * t ^ (θ - s.re - 1) := by
        apply norm_integral_le_of_norm_le
          (Integrable.const_mul (integrableOn_Ioi_rpow_of_lt hexp zero_lt_one) C)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, sub_re, neg_re, one_re,
          show θ - s.re - 1 = θ + (-s.re - 1) by ring, Real.rpow_add ht0, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (norm_Efun_le hΔ ht) (Real.rpow_nonneg ht0.le _)
    _ = C / (s.re - θ) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt hexp zero_lt_one, Real.one_rpow,
          show θ - s.re - 1 + 1 = -(s.re - θ) by ring, neg_div_neg_eq, mul_one_div]

/-- D_k(t) = t P(log t) + Δ_k(t) on (1, ∞), in truncated form. -/
lemma trunc_Dfun_eq (hP : ∀ x : ℝ, 0 < x → mainTerm k x = x * P.eval (Real.log x))
    (hdeg : P.natDegree < k) :
    trunc (Dfun k) = fun t =>
      (∑ j ∈ Finset.range k, (P.coeff j : ℂ) * trunc (logPow j) t) + trunc (Efun k) t := by
  funext t
  by_cases ht : 1 < t
  · have h1 : ∀ g : ℝ → ℂ, trunc g t = g t := fun g => trunc_of_gt g ht
    have hreal : t * P.eval (Real.log t) =
        ∑ j ∈ Finset.range k, P.coeff j * (t * Real.log t ^ j) := by
      rw [Polynomial.eval_eq_sum_range' hdeg, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hE : Efun k t = Dfun k t - ((t * P.eval (Real.log t) : ℝ) : ℂ) := by
      rw [Efun, Dfun, Delta, hP t (by linarith), Complex.ofReal_sub]
    simp only [h1]
    rw [hE, hreal]
    simp only [logPow]
    push_cast
    ring
  · have h0 : ∀ g : ℝ → ℂ, trunc g t = 0 := fun g => trunc_of_le g (not_lt.mp ht)
    simp [h0]

lemma trunc_Dfun_bigO_top (hP : ∀ x : ℝ, 0 < x → mainTerm k x = x * P.eval (Real.log x))
    (hdeg : P.natDegree < k) (hΔ : ∀ x : ℝ, 1 ≤ x → |Delta k x| ≤ C * x ^ θ) (hθ2 : θ ≤ 2) :
    trunc (Dfun k) =O[atTop] (fun t : ℝ => t ^ (-(-2 : ℝ))) := by
  rw [trunc_Dfun_eq hP hdeg]
  refine IsBigO.add (IsBigO.fun_sum fun j _ => ?_) (trunc_Efun_bigO_top hΔ hθ2)
  exact (trunc_logPow_bigO_top j (-2) (by norm_num)).const_mul_left _

lemma partialSum_bigO (hP : ∀ x : ℝ, 0 < x → mainTerm k x = x * P.eval (Real.log x))
    (hdeg : P.natDegree < k) (hΔ : ∀ x : ℝ, 1 ≤ x → |Delta k x| ≤ C * x ^ θ) (hθ2 : θ ≤ 2) :
    (fun n : ℕ => ∑ i ∈ Finset.Icc 1 n, (dk k i : ℂ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (2 : ℝ) := by
  have h := (trunc_Dfun_bigO_top hP hdeg hΔ hθ2).comp_tendsto tendsto_natCast_atTop_atTop
  refine h.congr' ?_ (Eventually.of_forall fun n => by simp)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h1 : (1 : ℝ) < n := by
    have : 1 < n := by omega
    exact_mod_cast this
  simp only [Function.comp_apply]
  rw [trunc_of_gt _ h1, Dfun, summatory, Nat.floor_natCast]
  push_cast
  rfl

/-- Abel summation: ζ(s)^k = s ∫_1^∞ D_k(x) x^(-s-1) dx for Re s > 2. -/
theorem zeta_pow_eq_mellin (hL : Iface.DkLSeries)
    (hP : ∀ x : ℝ, 0 < x → mainTerm k x = x * P.eval (Real.log x))
    (hdeg : P.natDegree < k) (hΔ : ∀ x : ℝ, 1 ≤ x → |Delta k x| ≤ C * x ^ θ) (hθ2 : θ ≤ 2)
    {s : ℂ} (hs : 2 < s.re) :
    riemannZeta s ^ k = s * mellin (trunc (Dfun k)) (-s) := by
  obtain ⟨hS, hval⟩ := hL k s (by linarith)
  have hA := LSeries_eq_mul_integral (fun n => (dk k n : ℂ)) (r := 2) (by norm_num) hs hS
    (partialSum_bigO hP hdeg hΔ hθ2)
  have hint : (∫ t in Ioi (1 : ℝ), Dfun k t * (t : ℂ) ^ (-s - 1)) =
      ∫ t in Ioi (1 : ℝ), (∑ i ∈ Finset.Icc 1 ⌊t⌋₊, (dk k i : ℂ)) * (t : ℂ) ^ (-(s + 1)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ => by
      simp only [Dfun, summatory, Complex.ofReal_sum, Complex.ofReal_natCast,
        show -s - 1 = -(s + 1) from by ring]
  rw [← hval, hA, mellin_trunc, hint]

/-- ζ(s)^k = s ∑_j p_j j!/(s-1)^(j+1) + s I_k(s) for Re s > 2. -/
theorem zeta_pow_eq (hL : Iface.DkLSeries)
    (hP : ∀ x : ℝ, 0 < x → mainTerm k x = x * P.eval (Real.log x))
    (hdeg : P.natDegree < k) (hΔ : ∀ x : ℝ, 1 ≤ x → |Delta k x| ≤ C * x ^ θ)
    (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) {s : ℂ} (hs : 2 < s.re) :
    riemannZeta s ^ k =
      s * (∑ j ∈ Finset.range k,
        (P.coeff j : ℂ) * ((j.factorial : ℂ) * ((s - 1) ^ (j + 1))⁻¹)) + s * Iint k s := by
  have hw : (-s).re < -1 := by rw [neg_re]; linarith
  have hlog : ∀ j ∈ Finset.range k, MellinConvergent (trunc (logPow j)) (-s) :=
    fun j _ => (mellin_trunc_logPow j (-s) hw).1
  obtain ⟨hc, hv⟩ := mellin_sum_const_mul k (fun j => (P.coeff j : ℂ))
    (fun j => trunc (logPow j)) (-s) hlog
  have hE := mellinConvergent_trunc_Efun hP hΔ hθ0 (show θ < s.re by linarith)
  have hsplit := mellin_add' hc hE
  rw [zeta_pow_eq_mellin hL hP hdeg hΔ hθ2 hs, trunc_Dfun_eq hP hdeg, hsplit, hv, mul_add, Iint]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(mellin_trunc_logPow j (-s) hw).2, neg_neg]

/-- The identity continued to Re s > θ: ((s-1)ζ(s))^k = s Q(s) + (s-1)^k s I_k(s). -/
theorem zeta₁_pow_eq (hL : Iface.DkLSeries)
    (hP : ∀ x : ℝ, 0 < x → mainTerm k x = x * P.eval (Real.log x))
    (hdeg : P.natDegree < k) (hΔ : ∀ x : ℝ, 1 ≤ x → |Delta k x| ≤ C * x ^ θ)
    (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) {s : ℂ} (hs : θ < s.re) :
    riemannZeta₁ s ^ k = s * Qfun k P s + (s - 1) ^ k * (s * Iint k s) := by
  set U : Set ℂ := {z : ℂ | θ < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt θ).isPreconnected
  have hf : AnalyticOnNhd ℂ (fun z => riemannZeta₁ z ^ k) U :=
    (differentiable_riemannZeta₁.pow k).differentiableOn.analyticOnNhd hUo
  have hg : AnalyticOnNhd ℂ (fun z => z * Qfun k P z + (z - 1) ^ k * (z * Iint k z)) U := by
    refine DifferentiableOn.analyticOnNhd
      (fun z hz => DifferentiableAt.differentiableWithinAt ?_) hUo
    have hI : DifferentiableAt ℂ (Iint k) z :=
      differentiableAt_Iint hP hΔ hθ0 (show θ < z.re from hz)
    have hQ : DifferentiableAt ℂ (Qfun k P) z := by unfold Qfun; fun_prop
    exact (differentiableAt_id.mul hQ).add
      (((differentiableAt_id.sub_const 1).pow k).mul (differentiableAt_id.mul hI))
  have h3re : (3 : ℂ).re = 3 := by norm_num
  have h3 : (3 : ℂ) ∈ U := by show θ < (3 : ℂ).re; rw [h3re]; linarith
  have hev : (fun z => riemannZeta₁ z ^ k) =ᶠ[𝓝 (3 : ℂ)]
      (fun z => z * Qfun k P z + (z - 1) ^ k * (z * Iint k z)) := by
    have ho : IsOpen {z : ℂ | 2 < z.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [ho.mem_nhds (show (2 : ℝ) < (3 : ℂ).re by rw [h3re]; norm_num)] with z hz
    have hz' : 2 < z.re := hz
    have hz1 : z ≠ 1 := by intro h; rw [h, one_re] at hz'; linarith
    have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    rw [riemannZeta₁_eq' hz1, mul_pow, zeta_pow_eq hL hP hdeg hΔ hθ0 hθ2 hz', mul_add, Qfun]
    congr 1
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : (z - 1) ^ k = (z - 1) ^ (k - 1 - j) * (z - 1) ^ (j + 1) := by
      rw [← pow_add]; congr 1; have := Finset.mem_range.mp hj; omega
    have hne' : (z - 1) ^ (j + 1) ≠ 0 := pow_ne_zero _ hne
    rw [hjk]
    field_simp
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hUc h3 hev hs

/-- ‖ζ(σ+it)‖^k ≤ 3 (∑_j |p_j| j! + C/δ) |t| for θ + δ ≤ σ ≤ 2, |t| ≥ 1. -/
theorem norm_zeta_pow_le (hL : Iface.DkLSeries)
    (hP : ∀ x : ℝ, 0 < x → mainTerm k x = x * P.eval (Real.log x))
    (hdeg : P.natDegree < k) (hΔ : ∀ x : ℝ, 1 ≤ x → |Delta k x| ≤ C * x ^ θ)
    (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) {δ : ℝ} (hδ : 0 < δ) {σ t : ℝ} (hσ : θ + δ ≤ σ) (hσ2 : σ ≤ 2)
    (ht : 1 ≤ |t|) :
    ‖riemannZeta (σ + t * I)‖ ^ k ≤
      3 * ((∑ j ∈ Finset.range k, |P.coeff j| * j.factorial) + C / δ) * |t| := by
  set A : ℝ := ∑ j ∈ Finset.range k, |P.coeff j| * j.factorial with hA
  set s : ℂ := σ + t * I with hsdef
  have hre : s.re = σ := by simp [hsdef]
  have him : s.im = t := by simp [hsdef]
  have hs : θ < s.re := by rw [hre]; linarith
  have hs1 : s ≠ 1 := by
    intro h
    have h' := congrArg Complex.im h
    rw [him, one_im] at h'
    rw [h', abs_zero] at ht
    linarith
  have h1 : 1 ≤ ‖s - 1‖ := by
    have h := Complex.abs_im_le_norm (s - 1)
    rw [sub_im, one_im, sub_zero, him] at h
    linarith
  have hC0 : 0 ≤ C := C_nonneg hΔ
  have hid := zeta₁_pow_eq hL hP hdeg hΔ hθ0 hθ2 hs
  rw [riemannZeta₁_eq' hs1, mul_pow] at hid
  have hQ : ‖Qfun k P s‖ ≤ A * ‖s - 1‖ ^ k := by
    calc ‖Qfun k P s‖
        ≤ ∑ j ∈ Finset.range k,
            ‖(P.coeff j : ℂ) * ((j.factorial : ℂ) * (s - 1) ^ (k - 1 - j))‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range k, |P.coeff j| * j.factorial * ‖s - 1‖ ^ k := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_natCast, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ h1 (by omega)) (Nat.cast_nonneg _)) (abs_nonneg _)
      _ = A * ‖s - 1‖ ^ k := by rw [hA, Finset.sum_mul]
  have hI : ‖Iint k s‖ ≤ C / δ :=
    (norm_Iint_le hΔ hs).trans (div_le_div_of_nonneg_left hC0 hδ (by rw [hre]; linarith))
  have hsn : ‖s‖ ≤ 3 * |t| := by
    have h := Complex.norm_le_abs_re_add_abs_im s
    rw [hre, him, abs_of_nonneg (by linarith : (0 : ℝ) ≤ σ)] at h
    linarith
  have hpos : 0 < ‖s - 1‖ ^ k := pow_pos (by linarith) k
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  have hCδ : 0 ≤ C / δ := div_nonneg hC0 hδ.le
  have hkey : ‖s - 1‖ ^ k * ‖riemannZeta s‖ ^ k ≤ ‖s - 1‖ ^ k * (‖s‖ * (A + C / δ)) := by
    calc ‖s - 1‖ ^ k * ‖riemannZeta s‖ ^ k
        = ‖(s - 1) ^ k * riemannZeta s ^ k‖ := by rw [norm_mul, norm_pow, norm_pow]
      _ = ‖s * Qfun k P s + (s - 1) ^ k * (s * Iint k s)‖ := by rw [hid]
      _ ≤ ‖s‖ * ‖Qfun k P s‖ + ‖s - 1‖ ^ k * (‖s‖ * ‖Iint k s‖) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_mul, norm_pow]
      _ ≤ ‖s‖ * (A * ‖s - 1‖ ^ k) + ‖s - 1‖ ^ k * (‖s‖ * (C / δ)) := by
          gcongr
      _ = ‖s - 1‖ ^ k * (‖s‖ * (A + C / δ)) := by ring
  have h2 : ‖riemannZeta s‖ ^ k ≤ ‖s‖ * (A + C / δ) := le_of_mul_le_mul_left hkey hpos
  calc ‖riemannZeta s‖ ^ k ≤ ‖s‖ * (A + C / δ) := h2
    _ ≤ 3 * |t| * (A + C / δ) := mul_le_mul_of_nonneg_right hsn (by linarith)
    _ = 3 * (A + C / δ) * |t| := by ring

end

end Piltz.Converse
