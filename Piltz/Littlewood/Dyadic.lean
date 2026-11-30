/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Piltz.Littlewood.SumBound

/-!
# Littlewood's bound from Soundararajan's Proposition

New file of this project; Mathlib only.

`SoundProp` is the statement of Soundararajan's Proposition (arXiv:math/0612106), written out with Mathlib terms
only, as `ZetaMomentsStatement.Proposition` of the companion project zeta-moments (that file is not included here;
`Piltz.Littlewood.soundProp_of_RH` in `Piltz/Littlewood/Main.lean` proves `SoundProp` from the included files). Taking `λ = 1` and
`x = (log T)²` in it and bounding the Dirichlet polynomial trivially by `∑_{n ≤ x} Λ(n)/(√n log n) ≪ √x / log x`
gives `log |ζ(1/2+it)| ≤ B log T / log log T` on `T ≤ t ≤ 2T` (`dyadic_of_soundProp`), and from there the
bound for all `|t| ≥ 3` (`littlewood_of_dyadic`).
-/

namespace Piltz.Littlewood

open Finset
open ArithmeticFunction (vonMangoldt)

/-- Soundararajan's Proposition, in exponentiated form (statement only; proved under RH in
`Piltz/Littlewood/Main.lean` from the files of zeta-moments). The condition `exp (-λ) ≤ λ + λ²/2` is the paper's
`λ ≥ λ₀`; the constant `C` and the threshold `T₀` depend on the upper bound `L` for `λ`. -/
def SoundProp : Prop :=
  ∀ L : ℝ, ∃ C T₀ : ℝ, ∀ T t x lam : ℝ, T₀ ≤ T → T ≤ t → t ≤ 2 * T → 2 ≤ x → x ≤ T ^ 2 →
    0 < lam → lam ≤ L → Real.exp (-lam) ≤ lam + lam ^ 2 / 2 →
    ‖riemannZeta (1 / 2 + t * Complex.I)‖ ≤
      Real.exp ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (ArithmeticFunction.vonMangoldt n : ℂ)
              / ((n : ℂ) ^ ((((1 / 2 + lam / Real.log x : ℝ) : ℂ)) + t * Complex.I)
                  * (Real.log n : ℂ))
              * ((Real.log (x / n) / Real.log x : ℝ) : ℂ)).re
        + (1 + lam) / 2 * (Real.log T / Real.log x) + C / Real.log x)

/-- The dyadic form of Littlewood's bound: `|ζ(1/2+it)| ≤ exp(B log T / log log T)` for `T ≤ t ≤ 2T`, `T ≥ T₁`. -/
def DyadicBound : Prop :=
  ∃ B T₁ : ℝ, 0 ≤ B ∧ 3 ≤ T₁ ∧ ∀ T t : ℝ, T₁ ≤ T → T ≤ t → t ≤ 2 * T →
    ‖riemannZeta (1 / 2 + t * Complex.I)‖ ≤ Real.exp (B * Real.log T / Real.log (Real.log T))

/-- Trivial bound for the real part of Soundararajan's Dirichlet polynomial: each term has absolute value at
most `Λ(n) / (√n log n)`. -/
theorem re_soundPoly_le (x lam t : ℝ) (hx : 2 ≤ x) (hlam : 0 ≤ lam) :
    (∑ n ∈ Icc 1 ⌊x⌋₊,
        (vonMangoldt n : ℂ)
          / ((n : ℂ) ^ ((((1 / 2 + lam / Real.log x : ℝ) : ℂ)) + t * Complex.I) * (Real.log n : ℂ))
          * ((Real.log (x / n) / Real.log x : ℝ) : ℂ)).re
      ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, vonMangoldt n / (Real.sqrt n * Real.log n) := by
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  refine le_trans (Complex.re_le_norm _) (le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n hn => ?_))
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0.le).mp (Finset.mem_Icc.mp hn).2
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnpos : (0 : ℝ) < n := by linarith
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  have hΛ0 : 0 ≤ vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  have hln0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1'
  have hre : ((((1 / 2 + lam / Real.log x : ℝ) : ℂ)) + t * Complex.I).re = 1 / 2 + lam / Real.log x := by
    simp
  rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos (by omega), hre, Complex.norm_real,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hΛ0, Real.norm_of_nonneg hln0]
  -- the weight log(x/n)/log x lies in [0, 1]
  have hw : ‖Real.log (x / n) / Real.log x‖ ≤ 1 := by
    have h0 : 0 ≤ Real.log (x / n) := Real.log_nonneg ((one_le_div hnpos).mpr hnx)
    have h1 : Real.log (x / n) ≤ Real.log x :=
      Real.log_le_log (div_pos hx0 hnpos) (div_le_self hx0.le hn1')
    rw [Real.norm_of_nonneg (div_nonneg h0 hlx.le)]
    exact (div_le_one hlx).mpr h1
  -- n^σ ≥ √n for σ ≥ 1/2
  have hpow : Real.sqrt n ≤ (n : ℝ) ^ (1 / 2 + lam / Real.log x) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn1' (by linarith [div_nonneg hlam hlx.le])
  have hpow0 : 0 < (n : ℝ) ^ (1 / 2 + lam / Real.log x) := lt_of_lt_of_le hsq hpow
  rcases hln0.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, div_zero, zero_mul, mul_zero, div_zero]
  · calc vonMangoldt n / ((n : ℝ) ^ (1 / 2 + lam / Real.log x) * Real.log n)
          * ‖Real.log (x / n) / Real.log x‖
        ≤ vonMangoldt n / ((n : ℝ) ^ (1 / 2 + lam / Real.log x) * Real.log n) * 1 :=
          mul_le_mul_of_nonneg_left hw (div_nonneg hΛ0 (mul_nonneg hpow0.le hln0))
      _ = vonMangoldt n / ((n : ℝ) ^ (1 / 2 + lam / Real.log x) * Real.log n) := mul_one _
      _ ≤ vonMangoldt n / (Real.sqrt n * Real.log n) :=
          div_le_div_of_nonneg_left hΛ0 (mul_pos hsq hpos) (mul_le_mul_of_nonneg_right hpow hpos.le)

/-- Soundararajan's Proposition gives the dyadic form of Littlewood's bound. -/
theorem dyadic_of_soundProp (hP : SoundProp) : DyadicBound := by
  obtain ⟨C, T₀, h⟩ := hP 1
  obtain ⟨A, hA0, hA⟩ := sum_vonMangoldt_div_sqrt_log_le
  refine ⟨(A + 1 + |C|) / 2, max T₀ (Real.exp 2), by positivity, ?_, fun T t hT hTt ht2 => ?_⟩
  · exact le_trans (by linarith [Real.add_one_le_exp (2 : ℝ)]) (le_max_right _ _)
  have hT0 : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have hTe : Real.exp 2 ≤ T := le_trans (le_max_right _ _) hT
  have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos 2) hTe
  have hl2 : 2 ≤ Real.log T := (Real.le_log_iff_exp_le hTpos).mpr hTe
  have hlT : Real.log T ≤ T := by have := Real.log_le_sub_one_of_pos hTpos; linarith
  generalize hl : Real.log T = l at hl2 hlT
  have hll : 0 < Real.log l := Real.log_pos (by linarith)
  have hx2 : (2 : ℝ) ≤ l ^ 2 := by nlinarith
  have hxT : l ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by linarith) hlT 2
  have hlogx : Real.log (l ^ 2) = 2 * Real.log l := by rw [Real.log_pow]; norm_num
  have hsqrt : Real.sqrt (l ^ 2) = l := Real.sqrt_sq (by linarith)
  have hexp : Real.exp (-1) ≤ 1 + 1 ^ 2 / 2 := by
    have := Real.exp_le_one_iff.mpr (show (-1 : ℝ) ≤ 0 by norm_num); linarith
  refine le_trans (h T t (l ^ 2) 1 hT0 hTt ht2 hx2 hxT one_pos le_rfl hexp) (Real.exp_le_exp.mpr ?_)
  have hS := (re_soundPoly_le (l ^ 2) 1 t hx2 zero_le_one).trans (hA (l ^ 2) hx2)
  rw [hsqrt] at hS
  rw [hlogx] at hS
  rw [hlogx, hl]
  have hC : C / (2 * Real.log l) ≤ |C| * l / (2 * Real.log l) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc C ≤ |C| := le_abs_self C
      _ = |C| * 1 := (mul_one _).symm
      _ ≤ |C| * l := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
  have e : (A + 1 + |C|) / 2 * l / Real.log l = A * l / (2 * Real.log l)
      + (1 + 1) / 2 * (l / (2 * Real.log l)) + |C| * l / (2 * Real.log l) := by
    field_simp; ring
  rw [e]; linarith

/-- The dyadic form gives Littlewood's bound for all `|t| ≥ 3`: take `T = t` for large `t`, use compactness on
the bounded range (there `log t / log log t ≥ 1`), and `ζ(conj s) = conj ζ(s)` for negative `t`. -/
theorem littlewood_of_dyadic (hD : DyadicBound) :
    ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * Complex.I)‖ ≤ Real.exp (C * Real.log |t| / Real.log (Real.log |t|)) := by
  obtain ⟨B, T₁, -, -, h⟩ := hD
  have hcont : ContinuousOn (fun t : ℝ => ‖riemannZeta (1 / 2 + t * Complex.I)‖) (Set.Icc 3 T₁) := by
    refine ContinuousOn.norm (fun t _ => ContinuousAt.continuousWithinAt ?_)
    have hne : (1 / 2 + (t : ℂ) * Complex.I) ≠ 1 := by
      intro heq
      have h1 := congrArg Complex.re heq
      simp at h1
    exact ContinuousAt.comp (f := fun t : ℝ => (1 / 2 + (t : ℂ) * Complex.I))
      (differentiableAt_riemannZeta hne).continuousAt (by fun_prop)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hM1 : (0 : ℝ) < max M 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hK0 : 0 ≤ Real.log (max M 1) := Real.log_nonneg (le_max_right _ _)
  have hpos : ∀ t : ℝ, 3 ≤ t → ‖riemannZeta (1 / 2 + t * Complex.I)‖ ≤
      Real.exp (max B (Real.log (max M 1)) * Real.log t / Real.log (Real.log t)) := by
    intro t ht
    have hlt1 : 1 < Real.log t := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]
      exact lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) ht
    have hll : 0 < Real.log (Real.log t) := Real.log_pos hlt1
    have hr : 1 ≤ Real.log t / Real.log (Real.log t) := by
      rw [le_div_iff₀ hll]
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log t); linarith
    rcases le_or_gt T₁ t with h1 | h1
    · refine le_trans (h t t h1 le_rfl (by linarith)) (Real.exp_le_exp.mpr ?_)
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    · have hm := hM t ⟨ht, h1.le⟩
      rw [norm_norm] at hm
      calc ‖riemannZeta (1 / 2 + t * Complex.I)‖ ≤ max M 1 := le_trans hm (le_max_left _ _)
        _ = Real.exp (Real.log (max M 1)) := (Real.exp_log hM1).symm
        _ ≤ Real.exp (max B (Real.log (max M 1)) * Real.log t / Real.log (Real.log t)) := by
            apply Real.exp_le_exp.mpr
            rw [mul_div_assoc]
            have hK : Real.log (max M 1) ≤ max B (Real.log (max M 1)) := le_max_right _ _
            nlinarith
  refine ⟨max B (Real.log (max M 1)), fun t ht => ?_⟩
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht ⊢; exact hpos t ht
  · rw [abs_of_neg h0] at ht ⊢
    have h2 := hpos (-t) ht
    have hconj : riemannZeta (1 / 2 + (t : ℂ) * Complex.I)
        = (starRingEnd ℂ) (riemannZeta (1 / 2 + ((-t : ℝ) : ℂ) * Complex.I)) := by
      rw [← riemannZeta_conj]
      congr 1
      apply Complex.ext <;> simp
    rw [hconj, Complex.norm_conj]
    exact h2

end Piltz.Littlewood
