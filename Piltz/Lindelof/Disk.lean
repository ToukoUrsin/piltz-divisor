/-
Third-party material: two lemmas, from two sources.
* `zeta_norm_on_disk`: from https://github.com/anaxia-research/lindelof-rh, commit
  33c7ae7ef543a806e7654f534b762bb606539919, file LiouvilleEnergyRH/Mertens/Main.lean.
  Copyright (c) 2026 anaxia (that repository's LICENSE; its NOTICE names Deep Bhattacharjee and Ushashi
  Bhattacharya). MIT License: the text is in LICENSES/MIT-lindelof-rh.txt and in NOTICE.
* `norm_le_of_mem_ball`: from https://github.com/anaxia-research/Breakthrough-problems-3, commit
  46b2f31c3061236339af17978296ecf7bb283bcf, file lean/Vinogradov/Analytic.lean, in the form ported to Lean 4.36.0 by
  the companion project montgomery-vaughan. Copyright 2026 Deep Bhattacharjee and Ushashi Bhattacharya.
  Apache License 2.0; see LICENSE and NOTICE.
Changed by Touko Ursin in November 2026, for Lean 4.36.0 / Mathlib fc4f59e5: only these two lemmas are
kept (the rest of both files is not needed here); `norm_le_of_mem_ball` is put in the namespace
`LiouvilleEnergyRH.Mertens` instead of `Vinogradov.Analytic`. Statements and proofs are unchanged.
-/
import Piltz.Lindelof.ZetaBound

namespace LiouvilleEnergyRH.Mertens

open Complex Set Metric Filter

/-- Points of a disk of radius `< 3/2` about `2 + t i` have norm at most `4 + |t|`. -/
theorem norm_le_of_mem_ball {t r : ℝ} {z : ℂ} (hr : r ≤ 3 / 2)
    (hz : z ∈ ball (2 + (t : ℂ) * I) r) : ‖z‖ ≤ 4 + |t| := by
  have hn : ‖z - (2 + (t : ℂ) * I)‖ < r := by simpa [mem_ball, dist_eq_norm] using hz
  have hc : ‖(2 : ℂ) + (t : ℂ) * I‖ ≤ 2 + |t| := by
    refine (norm_add_le _ _).trans ?_
    simp
  calc ‖z‖ = ‖(z - (2 + (t : ℂ) * I)) + (2 + (t : ℂ) * I)‖ := by ring_nf
    _ ≤ ‖z - (2 + (t : ℂ) * I)‖ + ‖(2 : ℂ) + (t : ℂ) * I‖ := norm_add_le _ _
    _ ≤ 4 + |t| := by linarith

/-- The polynomial bound for `ζ` on the disks used by the logarithmic control lemma. -/
lemma zeta_norm_on_disk {t : ℝ} (ht : 2 < |t|) {r : ℝ} (hr : r ≤ 3 / 2) {z : ℂ}
    (hzb : z ∈ ball (2 + (t : ℂ) * I) r) (hre : 1 / 2 ≤ z.re) :
    z ≠ 1 ∧ ‖riemannZeta z‖ ≤ 2 * 1 * (3 + |t|) ^ 2 := by
  have hn : ‖z - (2 + (t : ℂ) * I)‖ < r := by simpa [mem_ball, dist_eq_norm] using hzb
  have him : |z.im - t| < 3 / 2 := by
    have h := Complex.abs_im_le_norm (z - (2 + (t : ℂ) * I))
    simp at h
    linarith
  have hzim : 1 / 2 < |z.im| := by
    have := abs_sub_abs_le_abs_sub t z.im
    rw [abs_sub_comm] at this
    linarith
  have hz1 : z ≠ 1 := by
    intro h; rw [h] at hzim; simp at hzim; linarith
  refine ⟨hz1, ?_⟩
  have hd : 1 / 2 < ‖z - 1‖ := by
    have h := Complex.abs_im_le_norm (z - 1)
    simp at h
    linarith
  have hinv : 1 / ‖z - 1‖ ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hzn := norm_le_of_mem_ball hr hzb
  have hb := ZetaBound.norm_riemannZeta_le hre hz1
  nlinarith [abs_nonneg t]

end LiouvilleEnergyRH.Mertens
