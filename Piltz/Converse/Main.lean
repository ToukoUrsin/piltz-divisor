/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Piltz.Interfaces
import Piltz.Converse.Abel
import Piltz.Converse.ThreeLines

/-!
# The converse half of condition (13.4.1) of Titchmarsh's Theorem 13.4

If Δ_k(x) ≪ x^(1/2+ε) for every k ≥ 2 and every ε > 0, then the Lindelöf hypothesis holds.

* Piltz.rightBound_of_piltz: the hypothesis gives ‖ζ(σ + it)‖ ≤ C |t|^η on 1/2 + δ ≤ σ ≤ 2, |t| ≥ 1,
  for all δ, η > 0 (Abel summation, analytic continuation of ζ(s)^k - (main part) to Re s > 1/2,
  with k ≥ 1/η; see Piltz/Converse/Abel.lean).
* Piltz.lindelof_of_rightBound: such a bound gives the Lindelöf hypothesis (Hadamard three lines with
  a Gaussian factor between Re s = 1/4 and Re s = 1/2 + 8e; see Piltz/Converse/ThreeLines.lean).
* Piltz.lindelofOfPiltz: the interface statement Piltz.Iface.LindelofOfPiltz.

The interface statements MainTermPoly (proved in Piltz/Residue) and DkLSeries (proved in Piltz/Sanity) are explicit hypotheses.
Everything is unconditional (RH is not used).
-/

namespace Piltz

open Complex

/-- Δ_k(x) ≪ x^(1/2+ε) for all k ≥ 2, ε > 0 implies ζ(σ + it) ≪ |t|^η uniformly on
1/2 + δ ≤ σ ≤ 2, |t| ≥ 1, for all δ, η > 0. -/
theorem rightBound_of_piltz (hPoly : Iface.MainTermPoly) (hL : Iface.DkLSeries)
    (h : ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |Delta k x| ≤ C * x ^ (1 / 2 + ε)) :
    ∀ δ > (0 : ℝ), ∀ η > (0 : ℝ), ∃ C : ℝ, ∀ σ t : ℝ, 1 / 2 + δ ≤ σ → σ ≤ 2 → 1 ≤ |t| →
      ‖riemannZeta (σ + t * I)‖ ≤ C * |t| ^ η := by
  intro δ hδ η hη
  have hδ0 : 0 < δ := hδ
  have hη0 : 0 < η := hη
  set k : ℕ := max 2 ⌈1 / η⌉₊ with hk
  have hk2 : 2 ≤ k := le_max_left _ _
  have hkη : ((k : ℝ))⁻¹ ≤ η := by
    have h1 : 1 / η ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 ⌈1 / η⌉₊)
    rw [one_div] at h1
    exact inv_le_of_inv_le₀ hη0 h1
  set ε : ℝ := min (δ / 2) 1 with hε
  have hε0 : 0 < ε := lt_min (by linarith) one_pos
  have hεδ : ε ≤ δ / 2 := min_le_left _ _
  have hε1 : ε ≤ 1 := min_le_right _ _
  obtain ⟨P, hdeg, -, hP⟩ := hPoly k (by omega)
  obtain ⟨C, hC⟩ := h k hk2 ε hε0
  have hdeg' : P.natDegree < k := by omega
  have hC0 : 0 ≤ C := Converse.C_nonneg hC
  set B : ℝ := 3 * ((∑ j ∈ Finset.range k, |P.coeff j| * j.factorial) + C / (δ / 2)) with hB
  have hB0 : 0 ≤ B := by
    have hA0 : 0 ≤ ∑ j ∈ Finset.range k, |P.coeff j| * (j.factorial : ℝ) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
    have hCδ : 0 ≤ C / (δ / 2) := div_nonneg hC0 (by linarith)
    rw [hB]; linarith
  have hk0 : k ≠ 0 := by omega
  refine ⟨B ^ ((k : ℝ)⁻¹), fun σ t hσ hσ2 ht => ?_⟩
  have hpow : ‖riemannZeta (σ + t * I)‖ ^ k ≤ B * |t| :=
    Converse.norm_zeta_pow_le hL hP hdeg' hC (by linarith) (by linarith) (half_pos hδ0)
      (by linarith) hσ2 ht
  calc ‖riemannZeta (σ + t * I)‖
      = (‖riemannZeta (σ + t * I)‖ ^ k) ^ ((k : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast (norm_nonneg _) hk0).symm
    _ ≤ (B * |t|) ^ ((k : ℝ)⁻¹) :=
        Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) k) hpow (inv_nonneg.mpr (Nat.cast_nonneg k))
    _ = B ^ ((k : ℝ)⁻¹) * |t| ^ ((k : ℝ)⁻¹) := Real.mul_rpow hB0 (abs_nonneg t)
    _ ≤ B ^ ((k : ℝ)⁻¹) * |t| ^ η :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht hkη)
          (Real.rpow_nonneg hB0 _)

/-- A bound ζ(σ + it) ≪ |t|^η on 1/2 + δ ≤ σ ≤ 2, |t| ≥ 1 for all δ, η > 0 implies the Lindelöf
hypothesis (convexity: Hadamard's three-lines theorem). -/
theorem lindelof_of_rightBound
    (hR : ∀ δ > (0 : ℝ), ∀ η > (0 : ℝ), ∃ C : ℝ, ∀ σ t : ℝ, 1 / 2 + δ ≤ σ → σ ≤ 2 → 1 ≤ |t| →
      ‖riemannZeta (σ + t * I)‖ ≤ C * |t| ^ η) :
    LindelofHypothesis := by
  intro ε hε
  obtain ⟨K, hK⟩ := Converse.lindelof_three_lines hR hε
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

/-- **The converse half of condition (13.4.1) of Titchmarsh's Theorem 13.4**: if Δ_k(x) ≪ x^(1/2+ε) for every k ≥ 2 and
every ε > 0, then the Lindelöf hypothesis holds. -/
theorem lindelofOfPiltz (hPoly : Iface.MainTermPoly) (hL : Iface.DkLSeries) :
    Iface.LindelofOfPiltz :=
  fun h => lindelof_of_rightBound (rightBound_of_piltz hPoly hL h)

end Piltz
