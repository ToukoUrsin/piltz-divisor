/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.

Under Littlewood's bound, the integral over the critical line of the smoothed Perron integrand changes by
O(x^(1/2) exp(A log x/log log x) log x) when x moves by 1.
Only Mathlib (Apache-2.0) is used; no third-party code is copied.
-/
import Piltz.Sharp.Basic
import Piltz.MainDiff

namespace Piltz

open Complex MeasureTheory

namespace Sharp

/-- ∫ (1+|t|)^(-(1+θ)) dt ≤ 2 + 2/θ. -/
lemma integral_one_add_abs_rpow_le {θ : ℝ} (hθ : 0 < θ) :
    ∫ t : ℝ, (1 + |t|) ^ (-(1 + θ)) ≤ 2 + 2 / θ := by
  have h1 : ∫ t : ℝ, (1 + |t|) ^ (-(1 + θ)) = 2 * ∫ t in Set.Ioi (0 : ℝ), (1 + t) ^ (-(1 + θ)) :=
    integral_comp_abs (f := fun t ↦ (1 + t) ^ (-(1 + θ)))
  have hint : IntegrableOn (fun t : ℝ ↦ (1 + t) ^ (-(1 + θ))) (Set.Ioi 0) := by
    have := integrableOn_add_rpow_Ioi_of_lt (a := -(1 + θ)) (c := 0) (m := 1) (by linarith)
      (by norm_num)
    simpa [add_comm] using this
  have hI1 : IntegrableOn (fun t : ℝ ↦ (1 + t) ^ (-(1 + θ))) (Set.Ioc 0 1) :=
    hint.mono_set Set.Ioc_subset_Ioi_self
  have hI2 : IntegrableOn (fun t : ℝ ↦ (1 + t) ^ (-(1 + θ))) (Set.Ioi 1) :=
    hint.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), (1 + t) ^ (-(1 + θ))
      = (∫ t in Set.Ioc (0 : ℝ) 1, (1 + t) ^ (-(1 + θ)))
        + ∫ t in Set.Ioi (1 : ℝ), (1 + t) ^ (-(1 + θ)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
    exact setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hI1 hI2
  have hA : ∫ t in Set.Ioc (0 : ℝ) 1, (1 + t) ^ (-(1 + θ)) ≤ 1 := by
    have hc : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc 0 1) :=
      continuous_const.integrableOn_Ioc
    calc ∫ t in Set.Ioc (0 : ℝ) 1, (1 + t) ^ (-(1 + θ)) ≤ ∫ _t in Set.Ioc (0 : ℝ) 1, (1 : ℝ) :=
          setIntegral_mono_on hI1 hc measurableSet_Ioc fun t ht ↦
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith [ht.1]) (by linarith)
      _ = 1 := by simp
  have hB : ∫ t in Set.Ioi (1 : ℝ), (1 + t) ^ (-(1 + θ)) ≤ 1 / θ := by
    have hg : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 + θ))) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    calc ∫ t in Set.Ioi (1 : ℝ), (1 + t) ^ (-(1 + θ)) ≤ ∫ t in Set.Ioi (1 : ℝ), t ^ (-(1 + θ)) :=
          setIntegral_mono_on hI2 hg measurableSet_Ioi fun t ht ↦ by
            have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
            rw [Real.rpow_neg (by linarith), Real.rpow_neg ht0.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos ht0 _)
              (Real.rpow_le_rpow ht0.le (by linarith) (by linarith))
      _ = 1 / θ := by
          rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow,
            show -(1 + θ) + 1 = -θ by ring, neg_div_neg_eq]
  rw [h1, hsplit]
  have : 2 / θ = 2 * (1 / θ) := by ring
  linarith

/-- The two bounds for (y^(s+1) - x^(s+1))/(s+1) combined with the growth factor max(1, ((1+|t|)/x)^(1/2)). -/
lemma kernel_le {x : ℝ} (hx : 1 ≤ x) (t : ℝ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2) :
    max 1 (((1 + |t|) / x) ^ (1 / 2 : ℝ)) *
      ‖(((x + 1 : ℝ) : ℂ) ^ ((1 / 2 + t * I : ℂ) + 1) - (x : ℂ) ^ ((1 / 2 + t * I : ℂ) + 1)) /
        ((1 / 2 + t * I : ℂ) + 1)‖ ≤
      12 * (x + 1) ^ (1 / 2 : ℝ) * ((6 * (x + 1)) ^ θ * (1 + |t|) ^ (-θ)) := by
  have hx0 : 0 < x := by linarith
  have hw : 0 < 1 + |t| := by positivity
  have hP : 0 ≤ (6 * (x + 1)) ^ θ * (1 + |t|) ^ (-θ) := by positivity
  have hy12 : 0 ≤ (x + 1) ^ (1 / 2 : ℝ) := by positivity
  rcases le_or_gt (1 + |t|) x with h | h
  · have hmax : max 1 (((1 + |t|) / x) ^ (1 / 2 : ℝ)) = 1 :=
      max_eq_left (Real.rpow_le_one (by positivity) ((div_le_one hx0).mpr h) (by norm_num))
    rw [hmax, one_mul]
    refine (norm_cpow_diff_le hx0 t hθ0 (by linarith)).trans ?_
    nlinarith [mul_nonneg hy12 hP]
  · have hmax : max 1 (((1 + |t|) / x) ^ (1 / 2 : ℝ)) = ((1 + |t|) / x) ^ (1 / 2 : ℝ) :=
      max_eq_right (Real.one_le_rpow (by rw [le_div_iff₀ hx0]; linarith) (by norm_num))
    rw [hmax]
    have hE := norm_cpow_diff_le hx0 t (θ := 1 / 2 + θ) (by linarith) (by linarith)
    have hw12 : 0 < (1 + |t|) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hw _
    have hx12 : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx0 _
    have key : ((1 + |t|) / x) ^ (1 / 2 : ℝ) *
        ((6 * (x + 1)) ^ (1 / 2 + θ) * (1 + |t|) ^ (-(1 / 2 + θ)))
        ≤ 12 * ((6 * (x + 1)) ^ θ * (1 + |t|) ^ (-θ)) := by
      have e1 : (6 * (x + 1)) ^ (1 / 2 + θ) = (6 * (x + 1)) ^ (1 / 2 : ℝ) * (6 * (x + 1)) ^ θ :=
        Real.rpow_add (by positivity) _ _
      have e2 : (1 + |t|) ^ (-(1 / 2 + θ)) = ((1 + |t|) ^ (1 / 2 : ℝ))⁻¹ * (1 + |t|) ^ (-θ) := by
        rw [← Real.rpow_neg hw.le, ← Real.rpow_add hw]; congr 1; ring
      have e3 : ((1 + |t|) / x) ^ (1 / 2 : ℝ) = (1 + |t|) ^ (1 / 2 : ℝ) / x ^ (1 / 2 : ℝ) :=
        Real.div_rpow hw.le hx0.le _
      have e4 : (6 * (x + 1)) ^ (1 / 2 : ℝ) / x ^ (1 / 2 : ℝ) ≤ 12 := by
        rw [← Real.div_rpow (by positivity) hx0.le]
        calc (6 * (x + 1) / x) ^ (1 / 2 : ℝ) ≤ (12 : ℝ) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by positivity) (by rw [div_le_iff₀ hx0]; linarith) (by norm_num)
          _ ≤ (12 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 12 := Real.rpow_one _
      rw [e1, e2, e3]
      calc (1 + |t|) ^ (1 / 2 : ℝ) / x ^ (1 / 2 : ℝ) * ((6 * (x + 1)) ^ (1 / 2 : ℝ) * (6 * (x + 1)) ^ θ *
            (((1 + |t|) ^ (1 / 2 : ℝ))⁻¹ * (1 + |t|) ^ (-θ)))
          = ((6 * (x + 1)) ^ (1 / 2 : ℝ) / x ^ (1 / 2 : ℝ)) * ((6 * (x + 1)) ^ θ * (1 + |t|) ^ (-θ)) := by
            field_simp
        _ ≤ 12 * ((6 * (x + 1)) ^ θ * (1 + |t|) ^ (-θ)) := mul_le_mul_of_nonneg_right e4 hP
    calc ((1 + |t|) / x) ^ (1 / 2 : ℝ) *
          ‖(((x + 1 : ℝ) : ℂ) ^ ((1 / 2 + t * I : ℂ) + 1) - (x : ℂ) ^ ((1 / 2 + t * I : ℂ) + 1)) /
            ((1 / 2 + t * I : ℂ) + 1)‖
        ≤ ((1 + |t|) / x) ^ (1 / 2 : ℝ) * ((x + 1) ^ (1 / 2 : ℝ) *
            ((6 * (x + 1)) ^ (1 / 2 + θ) * (1 + |t|) ^ (-(1 / 2 + θ)))) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ = (x + 1) ^ (1 / 2 : ℝ) * (((1 + |t|) / x) ^ (1 / 2 : ℝ) *
            ((6 * (x + 1)) ^ (1 / 2 + θ) * (1 + |t|) ^ (-(1 / 2 + θ)))) := by ring
      _ ≤ (x + 1) ^ (1 / 2 : ℝ) * (12 * ((6 * (x + 1)) ^ θ * (1 + |t|) ^ (-θ))) :=
          mul_le_mul_of_nonneg_left key hy12
      _ = 12 * (x + 1) ^ (1 / 2 : ℝ) * ((6 * (x + 1)) ^ θ * (1 + |t|) ^ (-θ)) := by ring

/-- The sharp analogue of Piltz.errorDiff under Littlewood's bound. -/
theorem errorDiff_sharp (hLW : Iface.LittlewoodBound) (k : ℕ) :
    ∃ A x₀ M : ℝ, 0 ≤ A ∧ Real.exp (Real.exp 1) ≤ x₀ ∧ 0 ≤ M ∧ ∀ x : ℝ, x₀ ≤ x →
      ‖vint (G k (x + 1)) (1 / 2) - vint (G k x) (1 / 2)‖ ≤
        M * Real.exp (A * L x) * x ^ (1 / 2 : ℝ) * (1 + Real.log x) := by
  have hL : LindelofHypothesis := lindelofOfLittlewood hLW
  obtain ⟨A, x₀, M, hA, hx₀, hM0, hM⟩ := zeta_pow_le hLW k
  refine ⟨A, x₀, 5184 * M, hA, hx₀, by positivity, fun x hx ↦ ?_⟩
  have hxe : Real.exp (Real.exp 1) ≤ x := hx₀.trans hx
  have hx3 : 3 ≤ x := three_le_exp_exp.trans hxe
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < x + 1 := by linarith
  have hlog : Real.exp 1 ≤ Real.log x := exp_one_le_log hxe
  have hlog2 : 2 ≤ Real.log x := Real.exp_one_gt_two.le.trans hlog
  have hlog0 : 0 < Real.log x := by linarith
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = 1 / Real.log x := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθdef]; exact one_div_pos.mpr hlog0
  have hθ : θ ≤ 1 / 2 := by rw [hθdef]; exact one_div_le_one_div_of_le (by norm_num) hlog2
  have hE0 : 0 < Real.exp (A * L x) := Real.exp_pos _
  have hJint : Integrable (fun t : ℝ ↦ (1 + |t|) ^ (-(1 + θ))) :=
    integrable_one_add_abs_rpow (by linarith)
  have hJ := integral_one_add_abs_rpow_le hθ0
  have hJ' : ∫ t : ℝ, (1 + |t|) ^ (-(1 + θ)) ≤ 2 * (1 + Real.log x) := by
    have : 2 / θ = 2 * Real.log x := by rw [hθdef]; field_simp
    linarith
  have hhalf : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; rfl
  unfold vint
  rw [hhalf, ← integral_sub (integrable_G_line hL k hy0) (integrable_G_line hL k hx0)]
  have hpt : ∀ t : ℝ, ‖G k (x + 1) (1 / 2 + t * I) - G k x (1 / 2 + t * I)‖ ≤
      36 * M * Real.exp (A * L x) * ((x + 1) ^ (1 / 2 : ℝ) * (6 * (x + 1)) ^ θ) *
        (1 + |t|) ^ (-(1 + θ)) := by
    intro t
    have hw : 0 < 1 + |t| := by positivity
    rw [G_sub, norm_mul, norm_div, norm_pow]
    have hK := kernel_le (le_trans (by norm_num) hx3) t hθ0.le hθ
    have hZ : ‖riemannZeta (1 / 2 + t * I)‖ ^ k / ‖(1 / 2 + t * I : ℂ)‖ ≤
        M * Real.exp (A * L x) * max 1 (((1 + |t|) / x) ^ (1 / 2 : ℝ)) / ((1 + |t|) / 3) :=
      div_le_div₀ (by positivity) (hM x hx t) (by positivity) (line_norm_ge t)
    have e : (1 + |t|) ^ (-(1 + θ)) = (1 + |t|)⁻¹ * (1 + |t|) ^ (-θ) := by
      rw [← Real.rpow_neg_one (1 + |t|), ← Real.rpow_add hw]
      congr 1; ring
    generalize hN : ‖(((x + 1 : ℝ) : ℂ) ^ ((1 / 2 + t * I : ℂ) + 1) -
      (x : ℂ) ^ ((1 / 2 + t * I : ℂ) + 1)) / ((1 / 2 + t * I : ℂ) + 1)‖ = N at hK ⊢
    have hN0 : 0 ≤ N := by rw [← hN]; exact norm_nonneg _
    calc ‖riemannZeta (1 / 2 + t * I)‖ ^ k / ‖(1 / 2 + t * I : ℂ)‖ * N
        ≤ M * Real.exp (A * L x) * max 1 (((1 + |t|) / x) ^ (1 / 2 : ℝ)) / ((1 + |t|) / 3) * N :=
          mul_le_mul_of_nonneg_right hZ hN0
      _ = 3 * M * Real.exp (A * L x) * (1 + |t|)⁻¹ *
            (max 1 (((1 + |t|) / x) ^ (1 / 2 : ℝ)) * N) := by
          field_simp
      _ ≤ 3 * M * Real.exp (A * L x) * (1 + |t|)⁻¹ *
            (12 * (x + 1) ^ (1 / 2 : ℝ) * ((6 * (x + 1)) ^ θ * (1 + |t|) ^ (-θ))) :=
          mul_le_mul_of_nonneg_left hK (by positivity)
      _ = 36 * M * Real.exp (A * L x) * ((x + 1) ^ (1 / 2 : ℝ) * (6 * (x + 1)) ^ θ) *
            (1 + |t|) ^ (-(1 + θ)) := by rw [e]; ring
  have hY : (x + 1) ^ (1 / 2 : ℝ) * (6 * (x + 1)) ^ θ ≤ 72 * x ^ (1 / 2 : ℝ) := by
    have h1 : (x + 1) ^ (1 / 2 : ℝ) ≤ 2 * x ^ (1 / 2 : ℝ) := rpow_half_succ_le (by linarith)
    have h2 : (6 * (x + 1)) ^ θ ≤ 36 := by
      calc (6 * (x + 1)) ^ θ ≤ (12 * x) ^ θ :=
            Real.rpow_le_rpow (by positivity) (by linarith) hθ0.le
        _ = 12 ^ θ * x ^ θ := Real.mul_rpow (by norm_num) hx0.le
        _ ≤ 12 * 3 := by
            apply mul_le_mul _ _ (by positivity) (by norm_num)
            · calc (12 : ℝ) ^ θ ≤ 12 ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                _ = 12 := Real.rpow_one _
            · rw [Real.rpow_def_of_pos hx0, hθdef, mul_one_div_cancel hlog0.ne']
              exact Real.exp_one_lt_three.le
        _ = 36 := by norm_num
    calc (x + 1) ^ (1 / 2 : ℝ) * (6 * (x + 1)) ^ θ ≤ 2 * x ^ (1 / 2 : ℝ) * 36 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 72 * x ^ (1 / 2 : ℝ) := by ring
  calc ‖∫ t : ℝ, (G k (x + 1) (1 / 2 + t * I) - G k x (1 / 2 + t * I))‖
      ≤ ∫ t : ℝ, 36 * M * Real.exp (A * L x) * ((x + 1) ^ (1 / 2 : ℝ) * (6 * (x + 1)) ^ θ) *
          (1 + |t|) ^ (-(1 + θ)) :=
        norm_integral_le_of_norm_le (hJint.const_mul _) (Filter.Eventually.of_forall hpt)
    _ = 36 * M * Real.exp (A * L x) * ((x + 1) ^ (1 / 2 : ℝ) * (6 * (x + 1)) ^ θ) *
          ∫ t : ℝ, (1 + |t|) ^ (-(1 + θ)) := integral_const_mul _ _
    _ ≤ 36 * M * Real.exp (A * L x) * (72 * x ^ (1 / 2 : ℝ)) * (2 * (1 + Real.log x)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hY (by positivity)) hJ'
          (integral_nonneg fun t ↦ by positivity) (by positivity)
    _ = 5184 * M * Real.exp (A * L x) * x ^ (1 / 2 : ℝ) * (1 + Real.log x) := by ring

end Sharp

end Piltz
