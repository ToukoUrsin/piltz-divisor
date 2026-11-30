/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Piltz.Interfaces

/-!
# The residue of `ζ(s)^k x^s / s` at `s = 1`: the main-term polynomial

`resW k s = ((s - 1) ζ(s))^k / s` is holomorphic near `s = 1` (Mathlib's entire function `riemannZeta₁`),
so `ζ(s)^k x^s / s = resW k s · x^s / (s - 1)^k` and Cauchy's formula for derivatives gives

  `(2πi)⁻¹ ∮_{|s-1| = r} ζ(s)^k x^s / s ds = x · P_k(log x)`   (`0 < r < 1`, `x > 0`),

with `P_k = mainPoly k = ∑_{j<k} (w_{k-1-j} / j!) X^j`, `w_i = resCoeff k i` the (real) Taylor coefficients of
`resW k` at `1`.

Uses Mathlib only (Apache-2.0): `riemannZeta₁`, `riemannZeta_conj` (Mathlib/NumberTheory/Harmonic/ZetaAsymp.lean),
`DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul` (Mathlib/Analysis/Complex/CauchyIntegral.lean).
-/

namespace Piltz

open Complex Metric Set
open scoped ComplexConjugate

/-- `W_k(s) = ((s - 1) ζ(s))^k / s`, holomorphic on `s ≠ 0`, with `W_k(1) = 1`. -/
noncomputable def resW (k : ℕ) (s : ℂ) : ℂ := riemannZeta₁ s ^ k / s

/-- The `i`-th Taylor coefficient of `W_k` at `s = 1` (a real number; see `iteratedDeriv_resW_one`). -/
noncomputable def resCoeff (k i : ℕ) : ℝ := (iteratedDeriv i (resW k) 1).re / i.factorial

/-- The main-term polynomial `P_k`: `Res_{s=1} ζ(s)^k x^s / s = x · P_k(log x)`. (`P_0 = 0`.) -/
noncomputable def mainPoly (k : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range k, Polynomial.monomial j (resCoeff k (k - 1 - j) / j.factorial)

/-! ### Conjugation symmetry: the Taylor coefficients are real -/

lemma riemannZeta₁_conj (s : ℂ) : riemannZeta₁ (conj s) = conj (riemannZeta₁ s) := by
  by_cases hs : s = 1
  · subst hs; simp
  · have hs' : conj s ≠ 1 := fun h => hs (by simpa using congrArg conj h)
    simp [riemannZeta₁, riemannZeta₀, hs, hs', riemannZeta_conj]

lemma resW_conj (k : ℕ) (s : ℂ) : resW k (conj s) = conj (resW k s) := by
  simp [resW, riemannZeta₁_conj]

lemma iteratedDeriv_conj_conj (n : ℕ) (f : ℂ → ℂ) :
    iteratedDeriv n (conj ∘ f ∘ conj) = conj ∘ iteratedDeriv n f ∘ conj := by
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ, ih, deriv_conj_conj, iteratedDeriv_succ]

lemma iteratedDeriv_resW_one_im (k i : ℕ) : (iteratedDeriv i (resW k) 1).im = 0 := by
  have h : (conj ∘ resW k ∘ conj) = resW k := by
    funext s; simp [resW_conj]
  have h2 := congrFun (iteratedDeriv_conj_conj i (resW k)) 1
  rw [h] at h2
  simp only [Function.comp_apply, map_one] at h2
  exact conj_eq_iff_im.mp h2.symm

/-- The derivatives of `W_k` at `1` are real: they are `i! ·` the Taylor coefficients `resCoeff k i`. -/
lemma iteratedDeriv_resW_one (k i : ℕ) :
    iteratedDeriv i (resW k) 1 = ((resCoeff k i : ℝ) : ℂ) * (i.factorial : ℂ) := by
  have h : iteratedDeriv i (resW k) 1 = (((iteratedDeriv i (resW k) 1).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [iteratedDeriv_resW_one_im]
  rw [resCoeff]
  push_cast
  rw [div_mul_cancel₀ _ (by exact_mod_cast i.factorial_ne_zero)]
  exact h

/-! ### Values of the first coefficients -/

@[simp] lemma resW_one (k : ℕ) : resW k 1 = 1 := by simp [resW]

@[simp] lemma resCoeff_zero (k : ℕ) : resCoeff k 0 = 1 := by simp [resCoeff]

lemma deriv_resW_one (k : ℕ) :
    deriv (resW k) 1 = k * (Real.eulerMascheroniConstant : ℂ) - 1 := by
  have hc : HasDerivAt riemannZeta₁ (Real.eulerMascheroniConstant : ℂ) 1 := by
    simpa using (differentiable_riemannZeta₁ 1).hasDerivAt
  have h := (hc.fun_pow k).div (hasDerivAt_id (1 : ℂ)) one_ne_zero
  have h' : deriv (resW k) 1 = _ := h.deriv
  rw [h']
  simp

lemma resCoeff_one (k : ℕ) : resCoeff k 1 = k * Real.eulerMascheroniConstant - 1 := by
  simp [resCoeff, deriv_resW_one]

/-! ### Regularity -/

lemma ne_zero_of_mem_closedBall_one {r : ℝ} (hr1 : r < 1) {s : ℂ} (hs : s ∈ closedBall (1 : ℂ) r) :
    s ≠ 0 := by
  rintro rfl
  rw [mem_closedBall, dist_eq_norm] at hs
  simp at hs
  linarith

lemma differentiableAt_resW (k : ℕ) {s : ℂ} (hs : s ≠ 0) : DifferentiableAt ℂ (resW k) s :=
  ((differentiable_riemannZeta₁ s).fun_pow k).fun_div differentiableAt_id hs

lemma analyticAt_resW_one (k : ℕ) : AnalyticAt ℂ (resW k) 1 := by
  have h : DifferentiableOn ℂ (resW k) {0}ᶜ := fun s hs =>
    (differentiableAt_resW k hs).differentiableWithinAt
  exact h.analyticAt (isOpen_compl_singleton.mem_nhds (by simp))

lemma iteratedDeriv_ofReal_cpow {x : ℝ} (hx : 0 < x) (m : ℕ) :
    iteratedDeriv m (fun s : ℂ => (x : ℂ) ^ s) = fun s => (Real.log x : ℂ) ^ m * (x : ℂ) ^ s := by
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have h : (fun s : ℂ => (x : ℂ) ^ s) = fun s => cexp ((Real.log x : ℂ) * s) := by
    funext s; rw [cpow_def_of_ne_zero hx', ofReal_log hx.le]
  rw [h, iteratedDeriv_cexp_const_mul]
  funext s
  rw [cpow_def_of_ne_zero hx', ofReal_log hx.le]

/-! ### The polynomial -/

lemma mainPoly_eval (k : ℕ) (t : ℝ) :
    (mainPoly k).eval t = ∑ j ∈ Finset.range k, resCoeff k (k - 1 - j) / j.factorial * t ^ j := by
  simp [mainPoly, Polynomial.eval_finsetSum, Polynomial.eval_monomial]

lemma mainPoly_coeff (k m : ℕ) :
    (mainPoly k).coeff m = if m < k then resCoeff k (k - 1 - m) / m.factorial else 0 := by
  simp only [mainPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
    Finset.sum_ite_eq',
    Finset.mem_range]

lemma natDegree_mainPoly {k : ℕ} (hk : 1 ≤ k) : (mainPoly k).natDegree = k - 1 := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    have := Finset.mem_range.mp hj
    exact (Polynomial.natDegree_monomial_le _).trans (by omega)
  · have hlt : k - 1 < k := by omega
    simp [mainPoly_coeff, hlt, Nat.factorial_ne_zero]

lemma leadingCoeff_mainPoly {k : ℕ} (hk : 1 ≤ k) :
    (mainPoly k).leadingCoeff = 1 / ((k - 1).factorial : ℝ) := by
  have hlt : k - 1 < k := by omega
  simp [Polynomial.leadingCoeff, natDegree_mainPoly hk, mainPoly_coeff, hlt]

/-! ### The residue -/

/-- **The residue of `ζ(s)^k x^s / s` at `s = 1`**, computed on any circle `|s - 1| = r`, `0 < r < 1`:
it is `x · P_k(log x)` with the real polynomial `P_k = mainPoly k`. -/
theorem circleIntegral_zeta_pow_eq (k : ℕ) {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (hr1 : r < 1) :
    (2 * Real.pi * I)⁻¹ * ∮ s in C(1, r), riemannZeta s ^ k * (x : ℂ) ^ s / s
      = ((x * (mainPoly k).eval (Real.log x) : ℝ) : ℂ) := by
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hxd : Differentiable ℂ (fun s : ℂ => (x : ℂ) ^ s) := fun s =>
    differentiableAt_id.const_cpow (Or.inl hx')
  cases k with
  | zero =>
    have hd : DifferentiableOn ℂ (fun s : ℂ => (x : ℂ) ^ s / s) (closedBall 1 r) := fun s hs =>
      ((hxd s).fun_div differentiableAt_id
        (ne_zero_of_mem_closedBall_one hr1 hs)).differentiableWithinAt
    have h0 : (∮ s in C(1, r), (x : ℂ) ^ s / s) = 0 :=
      (hd.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hr.le
    simp [h0, mainPoly]
  | succ n =>
    have hF : DifferentiableOn ℂ (fun s : ℂ => resW (n + 1) s * (x : ℂ) ^ s) (closedBall 1 r) :=
      fun s hs => ((differentiableAt_resW (n + 1) (ne_zero_of_mem_closedBall_one hr1 hs)).fun_mul
        (hxd s)).differentiableWithinAt
    have hC := hF.circleIntegral_one_div_sub_center_pow_smul hr n
    have hcongr : (∮ s in C(1, r), riemannZeta s ^ (n + 1) * (x : ℂ) ^ s / s)
        = ∮ z in C(1, r), (1 / (z - 1) ^ (n + 1)) • (resW (n + 1) z * (x : ℂ) ^ z) := by
      refine circleIntegral.integral_congr hr.le fun s hs => ?_
      have hs1 : s ≠ 1 := by
        rintro rfl
        rw [mem_sphere, dist_self] at hs
        exact hr.ne hs
      simp only [resW, smul_eq_mul]
      rw [riemannZeta_eq_inv_sub_mul hs1, mul_pow, inv_pow]
      ring
    rw [hcongr, hC, iteratedDeriv_fun_mul (analyticAt_resW_one _).contDiffAt hxd.contDiff.contDiffAt]
    simp only [iteratedDeriv_ofReal_cpow hx, cpow_one, iteratedDeriv_resW_one, smul_eq_mul]
    set L : ℂ := (Real.log x : ℂ) with hL
    set c : ℕ → ℂ := fun i => ((resCoeff (n + 1) i : ℝ) : ℂ) with hc
    have hfac : ∀ m : ℕ, (m.factorial : ℂ) ≠ 0 := fun m => by exact_mod_cast m.factorial_ne_zero
    have e1 : ∀ i ∈ Finset.range (n + 1),
        (n.choose i : ℂ) * (c i * (i.factorial : ℂ)) * (L ^ (n - i) * (x : ℂ))
          = (n.factorial : ℂ) * ((x : ℂ) * (c i / ((n - i).factorial : ℂ) * L ^ (n - i))) := by
      intro i hi
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hch : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) = (n.factorial : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
      rw [← hch]
      have := hfac (n - i)
      field_simp
    have e2 : (((x * (mainPoly (n + 1)).eval (Real.log x) : ℝ)) : ℂ)
        = (x : ℂ) * ∑ j ∈ Finset.range (n + 1), c (n - j) / (j.factorial : ℂ) * L ^ j := by
      rw [mainPoly_eval]
      push_cast
      simp [hc, hL]
    have e3 : ∑ i ∈ Finset.range (n + 1), c i / ((n - i).factorial : ℂ) * L ^ (n - i)
        = ∑ j ∈ Finset.range (n + 1), c (n - j) / (j.factorial : ℂ) * L ^ j := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h1 : n + 1 - 1 - j = n - j := by omega
      have h2 : n - (n - j) = j := by omega
      rw [h1, h2]
    rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, ← Finset.mul_sum, e3, e2]
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have := hfac n
    field_simp [I_ne_zero]

end Piltz
