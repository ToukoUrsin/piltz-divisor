/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Piltz.Interfaces
import Piltz.Lindelof.Hadamard

/-!
# RH implies the Lindelöf hypothesis

`Piltz.lindelofOfRH : Piltz.Iface.LindelofOfRH`, by Littlewood's argument as formalised in
anaxia-research/lindelof-rh (commit 33c7ae7e, MIT; ported in `Piltz/Lindelof/{ZetaBound,Disk,Strip,Hadamard}.lean`,
see NOTICE; this file is new): logarithmic control (Borel–Carathéodory + Hadamard three circles)
gives `ζ(σ+it) ≪ (3+|t|)^ε` slightly to the right of the critical line, and Hadamard's three-lines theorem
between `Re s = 1/4` (unconditional bound) and `Re s = 1/2 + 8e` gives the bound on the critical line.
-/

namespace Piltz

open Complex

/-- Mathlib's `RiemannHypothesis` gives the zero-free half-plane `Re s > 1/2`. -/
theorem riemannZeta_ne_zero_of_riemannHypothesis (hRH : RiemannHypothesis) (s : ℂ)
    (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 := by
  by_cases hs1 : s = 1
  · rw [hs1]; exact riemannZeta_one_ne_zero
  intro h0
  have hre := hRH s h0 (by
    rintro ⟨n, hn⟩
    have h := congrArg Complex.re hn
    have h2 : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by
      simp
    rw [h2] at h
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith) hs1
  linarith

/-- Unconditional a-priori bound: `‖ζ(s)‖ ≤ 1/‖s - 1‖ + 1 + 4‖s‖` for `Re s ≥ 1/4`, `s ≠ 1`. -/
theorem norm_riemannZeta_le_quarter {s : ℂ} (hs : 1 / 4 ≤ s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s‖ ≤ 1 / ‖s - 1‖ + 1 + 4 * ‖s‖ :=
  LiouvilleEnergyRH.Lindelof.norm_riemannZeta_le_quarter hs hs1

/-- Unconditional: `‖ζ(s)‖ ≤ 1/‖s - 1‖ + 1 + ‖s‖ / Re s` for `Re s > 0`, `s ≠ 1`. -/
theorem norm_riemannZeta_le_of_re_pos {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s‖ ≤ 1 / ‖s - 1‖ + 1 + ‖s‖ / s.re := by
  have hz : riemannZeta s = (s - 1)⁻¹ + 1 + LiouvilleEnergyRH.ZetaBound.abel s := by
    rw [LiouvilleEnergyRH.ZetaBound.abel_eq hs, riemannZeta_eq_inv_sub_add hs1]; ring
  rw [hz]
  calc ‖(s - 1)⁻¹ + 1 + LiouvilleEnergyRH.ZetaBound.abel s‖
      ≤ ‖(s - 1)⁻¹‖ + ‖(1 : ℂ)‖ + ‖LiouvilleEnergyRH.ZetaBound.abel s‖ := norm_add₃_le
    _ ≤ 1 / ‖s - 1‖ + 1 + ‖s‖ / s.re := by
        rw [norm_inv, norm_one, one_div]
        linarith [LiouvilleEnergyRH.ZetaBound.abel_norm hs]

/-- Zero-free half-plane ⟹ `ζ(σ + it) ≪_{e,ε} (2 (3 + |t|)^2)^ε` uniformly on `1/2 + 8e ≤ σ ≤ 3/4`. -/
theorem zeta_strip_bound (hz : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {e ε : ℝ} (he : 0 < e) (he' : e < 1 / 1000) (hε : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ σ t : ℝ, 1 / 2 + 8 * e ≤ σ → σ ≤ 3 / 4 →
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ D * (2 * (3 + |t|) ^ 2) ^ ε := by
  obtain ⟨D, hD, h⟩ := LiouvilleEnergyRH.Lindelof.zeta_strip_bound hz he he' hε
  refine ⟨D, hD, fun σ t h1 h2 => ?_⟩
  have := h σ t h1 h2
  simpa using this

/-- Zero-free half-plane ⟹ Lindelöf on the critical line, for all real `t`:
`‖ζ(1/2 + it)‖ ≤ K (3 + |t|)^η`. -/
theorem lindelof_of_zeroFree (hz : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, ∀ t : ℝ, ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖ ≤ K * (3 + |t|) ^ η :=
  LiouvilleEnergyRH.Lindelof.lindelof hz hη

/-- **(L1) RH implies the Lindelöf hypothesis.** -/
theorem lindelofOfRH : Piltz.Iface.LindelofOfRH := by
  intro hRH ε hε
  obtain ⟨K, hK⟩ := lindelof_of_zeroFree
    (fun s hs _ => riemannZeta_ne_zero_of_riemannHypothesis hRH s hs) hε
  refine ⟨|K| * 4 ^ ε, fun t ht => ?_⟩
  have h3 : 3 + |t| ≤ 4 * |t| := by linarith
  have h0 : (0 : ℝ) ≤ 3 + |t| := by positivity
  have hp : (3 + |t|) ^ ε ≤ 4 ^ ε * |t| ^ ε := by
    rw [← Real.mul_rpow (by norm_num) (abs_nonneg t)]
    exact Real.rpow_le_rpow h0 h3 hε.le
  calc ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖ ≤ K * (3 + |t|) ^ ε := hK t
    _ ≤ |K| * (3 + |t|) ^ ε := mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
    _ ≤ |K| * (4 ^ ε * |t| ^ ε) := mul_le_mul_of_nonneg_left hp (abs_nonneg K)
    _ = |K| * 4 ^ ε * |t| ^ ε := by ring

end Piltz
