/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib

/-!
# A Chebyshev-type bound: `∑_{n ≤ x} Λ(n) / (√n log n) ≪ √x / log x`

New file of this project; Mathlib only. Uses Mathlib's Chebyshev bound
`Chebyshev.psi_le_const_mul_self` (`ψ(x) ≤ (log 4 + 4) x`) and a discrete partial summation inequality.
-/

namespace Piltz.Littlewood

open Finset
open ArithmeticFunction (vonMangoldt)

/-- Partial summation as an inequality: if the partial sums of `a` are at most `c N` and `b` is nonnegative
and nonincreasing on `n ≥ 1`, then `∑_{n ≤ N} a n b n ≤ c ∑_{n ≤ N} b n`. -/
theorem sum_mul_le_of_partial_le (a b : ℕ → ℝ) (c : ℝ)
    (hA : ∀ N : ℕ, ∑ n ∈ Icc 1 N, a n ≤ c * N) (hb0 : ∀ n, 0 ≤ b n)
    (hb : ∀ n, 1 ≤ n → b (n + 1) ≤ b n) (N : ℕ) :
    ∑ n ∈ Icc 1 N, a n * b n ≤ c * ∑ n ∈ Icc 1 N, b n := by
  have key : ∀ N : ℕ, (c * N - ∑ n ∈ Icc 1 N, a n) * b N ≤
      c * ∑ n ∈ Icc 1 N, b n - ∑ n ∈ Icc 1 N, a n * b n := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
        Finset.sum_Icc_succ_top (by omega)]
      push_cast
      have h1 : (c * N - ∑ n ∈ Icc 1 N, a n) * b (N + 1) ≤
          c * ∑ n ∈ Icc 1 N, b n - ∑ n ∈ Icc 1 N, a n * b n := by
        rcases Nat.eq_zero_or_pos N with rfl | hN
        · simp
        · exact le_trans (mul_le_mul_of_nonneg_left (hb N hN) (sub_nonneg.mpr (hA N))) ih
      linarith
  have h1 := key N
  have h2 : 0 ≤ (c * N - ∑ n ∈ Icc 1 N, a n) * b N :=
    mul_nonneg (sub_nonneg.mpr (hA N)) (hb0 N)
  linarith

/-- `∑_{n ≤ N} 1/√n ≤ 2 √N`. -/
theorem sum_inv_sqrt_le (N : ℕ) : ∑ n ∈ Icc 1 N, 1 / Real.sqrt n ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hu2 : Real.sqrt ((N + 1 : ℕ) : ℝ) ^ 2 = N + 1 := by
      rw [Real.sq_sqrt (by positivity)]; push_cast; ring
    have hv2 : Real.sqrt (N : ℝ) ^ 2 = N := Real.sq_sqrt (by positivity)
    have hu : 0 < Real.sqrt ((N + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hv : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
    generalize Real.sqrt ((N + 1 : ℕ) : ℝ) = u at *
    generalize Real.sqrt (N : ℝ) = v at *
    have h1 : 1 / u ≤ 2 * (u - v) := by
      rw [div_le_iff₀ hu]
      nlinarith [sq_nonneg (u - v)]
    linarith

/-- Chebyshev: `ψ(N) = ∑_{n ≤ N} Λ(n) ≤ (log 4 + 4) N` (Mathlib's `Chebyshev.psi_le_const_mul_self`). -/
theorem sum_vonMangoldt_Icc_le (N : ℕ) :
    ∑ n ∈ Icc 1 N, vonMangoldt n ≤ (Real.log 4 + 4) * N := by
  have h := Chebyshev.psi_le_const_mul_self (x := (N : ℝ)) (Nat.cast_nonneg N)
  rw [Chebyshev.psi, Nat.floor_natCast] at h
  have e : Icc 1 N = Ioc 0 N := Finset.ext fun n => by
    simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rwa [e]

/-- `∑_{n ≤ x} Λ(n) / (√n log n) ≤ A √x / log x` for `x ≥ 2` (the term `n = 1` is `0 / 0 = 0`). -/
theorem sum_vonMangoldt_div_sqrt_log_le :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ n ∈ Icc 1 ⌊x⌋₊, vonMangoldt n / (Real.sqrt n * Real.log n)
        ≤ A * Real.sqrt x / Real.log x := by
  have hc0 : 0 ≤ Real.log 4 + 4 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num); linarith
  generalize hc : Real.log 4 + 4 = c at hc0
  refine ⟨8 + 4 * c, by linarith, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have h2lx : 0 ≤ 2 / Real.log x := div_nonneg zero_le_two hlx.le
  -- termwise bound: small n trivially, large n using log n > log x / 2
  have hterm : ∀ n ∈ Icc 1 ⌊x⌋₊, vonMangoldt n / (Real.sqrt n * Real.log n) ≤
      (if (n : ℝ) ^ 2 ≤ x then 1 / Real.sqrt n else 0)
        + 2 / Real.log x * (vonMangoldt n * (1 / Real.sqrt n)) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
    have hΛ0 : 0 ≤ vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have hΛle : vonMangoldt n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
    have hln0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hsecond : 0 ≤ 2 / Real.log x * (vonMangoldt n * (1 / Real.sqrt n)) :=
      mul_nonneg h2lx (mul_nonneg hΛ0 (by positivity))
    split_ifs with h
    · have h3 : vonMangoldt n / (Real.sqrt n * Real.log n) ≤ 1 / Real.sqrt n := by
        rcases hln0.eq_or_lt with h0 | hpos
        · rw [← h0, mul_zero, div_zero]; positivity
        · rw [div_le_div_iff₀ (mul_pos hsq hpos) hsq]
          nlinarith [mul_le_mul_of_nonneg_right hΛle hsq.le]
      linarith
    · rw [not_le] at h
      have hlog : Real.log x / 2 < Real.log n := by
        have h4 : Real.log x < Real.log ((n : ℝ) ^ 2) := Real.log_lt_log hx0 h
        rw [Real.log_pow] at h4
        push_cast at h4; linarith
      have h3 : vonMangoldt n / (Real.sqrt n * Real.log n) ≤
          2 / Real.log x * (vonMangoldt n * (1 / Real.sqrt n)) := by
        have e : 2 / Real.log x * (vonMangoldt n * (1 / Real.sqrt n))
            = vonMangoldt n / (Real.sqrt n * (Real.log x / 2)) := by
          field_simp
        rw [e]
        exact div_le_div_of_nonneg_left hΛ0 (mul_pos hsq (by linarith))
          (mul_le_mul_of_nonneg_left hlog.le hsq.le)
      linarith
  have hsum1 : ∑ n ∈ Icc 1 ⌊x⌋₊, (if (n : ℝ) ^ 2 ≤ x then 1 / Real.sqrt n else 0)
      ≤ 2 * Real.sqrt (Real.sqrt x) := by
    rw [← Finset.sum_filter]
    have hsub : (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => (n : ℝ) ^ 2 ≤ x) ⊆ Icc 1 ⌊Real.sqrt x⌋₊ := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_Icc]
      exact ⟨hn.1.1, Nat.le_floor (Real.le_sqrt_of_sq_le hn.2)⟩
    calc ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => (n : ℝ) ^ 2 ≤ x), 1 / Real.sqrt n
        ≤ ∑ n ∈ Icc 1 ⌊Real.sqrt x⌋₊, 1 / Real.sqrt n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity)
      _ ≤ 2 * Real.sqrt ⌊Real.sqrt x⌋₊ := sum_inv_sqrt_le _
      _ ≤ 2 * Real.sqrt (Real.sqrt x) := by
          gcongr
          exact Nat.floor_le (Real.sqrt_nonneg x)
  have hsum2 : ∑ n ∈ Icc 1 ⌊x⌋₊, vonMangoldt n * (1 / Real.sqrt n) ≤ c * (2 * Real.sqrt x) := by
    calc ∑ n ∈ Icc 1 ⌊x⌋₊, vonMangoldt n * (1 / Real.sqrt n)
        ≤ c * ∑ n ∈ Icc 1 ⌊x⌋₊, 1 / Real.sqrt n := by
          refine sum_mul_le_of_partial_le _ _ c (fun N => hc ▸ sum_vonMangoldt_Icc_le N)
            (fun n => by positivity) (fun n hn => ?_) _
          refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by exact_mod_cast hn))
            (Real.sqrt_le_sqrt ?_)
          push_cast; linarith
      _ ≤ c * (2 * Real.sqrt ⌊x⌋₊) := by gcongr; exact sum_inv_sqrt_le _
      _ ≤ c * (2 * Real.sqrt x) := by gcongr; exact Nat.floor_le hx0.le
  have hlogle : Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx0))
    rw [Real.log_sqrt (Real.sqrt_nonneg x), Real.log_sqrt hx0.le] at h
    linarith
  have hss : Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x) = Real.sqrt x :=
    Real.mul_self_sqrt (Real.sqrt_nonneg x)
  have hssn : 0 ≤ Real.sqrt (Real.sqrt x) := Real.sqrt_nonneg _
  calc ∑ n ∈ Icc 1 ⌊x⌋₊, vonMangoldt n / (Real.sqrt n * Real.log n)
      ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, ((if (n : ℝ) ^ 2 ≤ x then 1 / Real.sqrt n else 0)
          + 2 / Real.log x * (vonMangoldt n * (1 / Real.sqrt n))) := Finset.sum_le_sum hterm
    _ = ∑ n ∈ Icc 1 ⌊x⌋₊, (if (n : ℝ) ^ 2 ≤ x then 1 / Real.sqrt n else 0)
          + 2 / Real.log x * ∑ n ∈ Icc 1 ⌊x⌋₊, vonMangoldt n * (1 / Real.sqrt n) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 2 * Real.sqrt (Real.sqrt x) + 2 / Real.log x * (c * (2 * Real.sqrt x)) :=
        add_le_add hsum1 (mul_le_mul_of_nonneg_left hsum2 h2lx)
    _ ≤ (8 + 4 * c) * Real.sqrt x / Real.log x := by
        rw [le_div_iff₀ hlx]
        have e : (2 * Real.sqrt (Real.sqrt x) + 2 / Real.log x * (c * (2 * Real.sqrt x))) * Real.log x
            = 2 * (Real.sqrt (Real.sqrt x) * Real.log x) + 4 * c * Real.sqrt x := by
          field_simp; ring
        rw [e]
        nlinarith [mul_le_mul_of_nonneg_left hlogle hssn]

end Piltz.Littlewood
