/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
import Piltz.Interfaces

/-!
# Sanity lemmas pinning down `Piltz.dk`, `Piltz.summatory` and `Piltz.A1`

* `Piltz.dkCard`    : `d_k(n)` is the number of `k`-tuples of positive integers with product `n`.
* `Piltz.dkLSeries` : `∑ d_k(n) n^(-s) = ζ(s)^k` for `Re s > 1` (absolutely convergent).
* small facts: `d_0`, `d_1`, `d_2 = σ_0`, `d_k(1) = 1`, positivity, the recursion
  `d_{k+1}(n) = ∑_{d ∣ n} d_k(d)`, multiplicativity, `d_k(p^a) = C(a+k-1, k-1)`,
  `D_1(x) = ⌊x⌋`, `D_2(x) = ∑_{n ≤ x} d(n)`, and `A1 k x = ∫₀ˣ D_k(u) du`.

Everything here is unconditional.
-/

namespace Piltz

open ArithmeticFunction Finset

/-! ### The recursion -/

theorem dk_zero : dk 0 = 1 := pow_zero _

theorem dk_one : dk 1 = zeta := pow_one _

theorem dk_succ (k : ℕ) : dk (k + 1) = dk k * zeta := pow_succ _ _

theorem dk_succ' (k : ℕ) : dk (k + 1) = zeta * dk k := pow_succ' _ _

theorem dk_apply_zero (k : ℕ) : dk k 0 = 0 := (dk k).map_zero

theorem dk_zero_apply (n : ℕ) : dk 0 n = if n = 1 then 1 else 0 := by
  rw [dk_zero, ArithmeticFunction.one_apply]

theorem dk_one_apply (n : ℕ) : dk 1 n = if n = 0 then 0 else 1 := by
  rw [dk_one, zeta_apply]

/-- `d_{k+1}(n) = ∑_{d ∣ n} d_k(d)`. -/
theorem dk_succ_apply (k n : ℕ) : dk (k + 1) n = ∑ d ∈ n.divisors, dk k d := by
  rw [dk_succ, mul_zeta_apply]

/-- `d_2` is the number-of-divisors function. -/
theorem dk_two_apply (n : ℕ) : dk 2 n = n.divisors.card := by
  rw [dk_succ_apply, card_eq_sum_ones]
  refine sum_congr rfl fun d hd => ?_
  simp [dk_one_apply, (Nat.pos_of_mem_divisors hd).ne']

theorem dk_two_eq_sigma_zero : dk 2 = sigma 0 := by
  ext n
  rw [dk_two_apply, sigma_zero_apply]

theorem dk_two_apply_eq_sigma (n : ℕ) : dk 2 n = sigma 0 n := by rw [dk_two_eq_sigma_zero]

/-- `d_k` is multiplicative. -/
theorem dk_isMultiplicative (k : ℕ) : IsMultiplicative (dk k) := by
  induction k with
  | zero => rw [dk_zero]; exact isMultiplicative_one
  | succ k ih => rw [dk_succ]; exact ih.mul isMultiplicative_zeta

theorem dk_mul_of_coprime (k : ℕ) {m n : ℕ} (h : m.Coprime n) : dk k (m * n) = dk k m * dk k n :=
  (dk_isMultiplicative k).map_mul_of_coprime h

theorem dk_apply_one (k : ℕ) : dk k 1 = 1 := (dk_isMultiplicative k).map_one

/-- `d_k(n) ≥ 1` for `k ≥ 1`, `n ≥ 1`. -/
theorem dk_pos {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) : 0 < dk k n := by
  induction k, hk using Nat.le_induction generalizing n with
  | base => simp [dk_one_apply, Nat.pos_iff_ne_zero.1 hn]
  | succ k hk ih =>
    rw [dk_succ_apply]
    exact sum_pos (fun d hd => ih (Nat.pos_of_mem_divisors hd))
      ⟨1, Nat.one_mem_divisors.2 (by omega)⟩

/-- `d_k(p^a) = C(a + k - 1, k - 1)` for `p` prime and `k ≥ 1`. -/
theorem dk_prime_pow {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) (a : ℕ) :
    dk k (p ^ a) = Nat.choose (a + k - 1) (k - 1) := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel, ← Nat.add_assoc]
  clear hk
  induction k generalizing a with
  | zero => simp [dk_one_apply, hp.ne_zero]
  | succ k ih =>
    rw [dk_succ_apply, Nat.sum_divisors_prime_pow hp]
    simp only [ih]
    clear ih
    induction a with
    | zero => simp
    | succ a iha =>
      rw [sum_range_succ, iha, show a + 1 + (k + 1) = (a + 1 + k) + 1 by ring,
        Nat.choose_succ_succ' (a + 1 + k) k, show a + (k + 1) = a + 1 + k by ring, add_comm]

/-! ### `d_k(n)` counts ordered factorisations -/

/-- Splitting off the first coordinate of a `(k+1)`-tuple with product `n`. -/
theorem card_finMulAntidiag_succ (k n : ℕ) :
    (Nat.finMulAntidiag (k + 1) n).card = ∑ d ∈ n.divisors, (Nat.finMulAntidiag k d).card := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [card_eq_sum_card_fiberwise (f := fun f : Fin (k + 1) → ℕ => ∏ i : Fin k, f i.succ)
    (t := n.divisors)]
  · refine sum_congr rfl fun d hd => ?_
    rw [Nat.mem_divisors] at hd
    refine card_nbij' (fun f => Fin.tail f) (fun g => Fin.cons (n / d) g) ?_ ?_ ?_ ?_
    · intro f hf
      simp only [coe_filter, Set.mem_ofPred_eq, Nat.mem_finMulAntidiag, mem_coe] at hf ⊢
      exact ⟨hf.2, ne_zero_of_dvd_ne_zero hn hd.1⟩
    · intro g hg
      simp only [coe_filter, Set.mem_ofPred_eq, Nat.mem_finMulAntidiag, mem_coe] at hg ⊢
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hg.1]
      exact ⟨⟨Nat.div_mul_cancel hd.1, hn⟩, trivial⟩
    · intro f hf
      simp only [coe_filter, Set.mem_ofPred_eq, Nat.mem_finMulAntidiag] at hf
      have h0 : f 0 * d = n := by rw [← hf.1.1, Fin.prod_univ_succ, hf.2]
      have hd0 : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hn hd.1)
      have : n / d = f 0 := by rw [← h0, Nat.mul_div_cancel _ hd0]
      simp only [this]
      exact Fin.cons_self_tail f
    · intro g _
      exact Fin.tail_cons _ _
  · intro f hf
    simp only [mem_coe, Nat.mem_finMulAntidiag, Nat.mem_divisors] at hf ⊢
    refine ⟨?_, hf.2⟩
    rw [← hf.1, Fin.prod_univ_succ]
    exact Dvd.intro_left _ rfl

/-- `d_k(n)` is the number of `k`-tuples of natural numbers with product `n` (none for `n = 0`). -/
theorem dkCard : Iface.DkCard := by
  intro k
  induction k with
  | zero =>
    intro n
    rw [dk_zero_apply]
    split_ifs with h
    · subst h; simp [Nat.finMulAntidiag_one]
    · simp [Nat.finMulAntidiag_zero_left h]
  | succ k ih =>
    intro n
    rw [dk_succ_apply, card_finMulAntidiag_succ]
    exact sum_congr rfl fun d _ => ih d

theorem dk_eq_card (k n : ℕ) : dk k n = (Nat.finMulAntidiag k n).card := dkCard k n

/-! ### The Dirichlet series -/

/-- `∑ d_k(n) n^(-s) = ζ(s)^k`, absolutely convergent, for `Re s > 1`. -/
theorem dkLSeries : Iface.DkLSeries := by
  intro k s hs
  induction k with
  | zero =>
    have h0 : (fun n ↦ (dk 0 n : ℂ)) = LSeries.delta := by
      ext n
      rw [dk_zero_apply, LSeries.delta]
      split_ifs <;> simp
    rw [h0, LSeries_delta]
    refine ⟨?_, by simp⟩
    have ht : LSeries.term LSeries.delta s = fun n => if n = 1 then 1 else 0 :=
      funext (LSeries.term_delta s)
    rw [LSeriesSummable, ht]
    exact (hasSum_ite_eq 1 (1 : ℂ)).summable
  | succ k ih =>
    have hz : LSeriesSummable (fun n ↦ ((zeta n : ℕ) : ℂ)) s := LSeriesSummable_zeta_iff.2 hs
    have e : (fun n ↦ (dk (k + 1) n : ℂ)) =
        ⇑(((dk k : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) *
          ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)) := by
      funext n
      rw [← natCoe_mul (R := ℂ), natCoe_apply, dk_succ]
    have hF1 : LSeriesSummable (⇑((dk k : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)) s := ih.1
    have hF2 : LSeries (⇑((dk k : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)) s =
        riemannZeta s ^ k := ih.2
    have hZ1 : LSeriesSummable (⇑((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)) s := hz
    have hZ2 : LSeries (⇑((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)) s =
        riemannZeta s := LSeries_zeta_eq_riemannZeta hs
    rw [e]
    exact ⟨LSeriesSummable_mul (f := ((dk k : ArithmeticFunction ℕ) : ArithmeticFunction ℂ))
        (g := ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)) hF1 hZ1,
      by rw [LSeries_mul' (f := ((dk k : ArithmeticFunction ℕ) : ArithmeticFunction ℂ))
        (g := ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)) hF1 hZ1, hF2, hZ2, pow_succ]⟩

/-! ### The summatory function -/

theorem summatory_one (x : ℝ) : summatory 1 x = ⌊x⌋₊ := by
  unfold summatory
  have h : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, (dk 1 n : ℝ) = 1 := by
    intro n hn
    have := (mem_Icc.1 hn).1
    simp [dk_one_apply, Nat.pos_iff_ne_zero.1 this]
  rw [sum_congr rfl h]
  simp

theorem summatory_two (x : ℝ) :
    summatory 2 x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ) := by
  unfold summatory
  simp_rw [dk_two_apply]

theorem summatory_nonneg (k : ℕ) (x : ℝ) : 0 ≤ summatory k x :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

/-- `D_k(u) = ∑_{n ≤ x} d_k(n) 1_{n ≤ u}` for `0 ≤ u ≤ x`. -/
theorem summatory_eq_sum_indicator (k : ℕ) {u x : ℝ} (hu : 0 ≤ u) (hux : u ≤ x) :
    summatory k u = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (Set.Ici (n : ℝ)).indicator (fun _ => (dk k n : ℝ)) u := by
  unfold summatory
  have : Finset.Icc 1 ⌊u⌋₊ = (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => (n : ℝ) ≤ u) := by
    ext n
    simp only [mem_Icc, mem_filter]
    rw [Nat.le_floor_iff hu, Nat.le_floor_iff (hu.trans hux)]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans hux⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
  rw [this, sum_filter]
  refine sum_congr rfl fun n _ => ?_
  simp [Set.indicator_apply]

/-- `A1 k x = ∑_{n ≤ x} d_k(n)(x - n)` is the integral of the summatory function. -/
theorem A1_eq_integral (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    A1 k x = ∫ u in (0 : ℝ)..x, summatory k u := by
  rw [intervalIntegral.integral_of_le hx]
  have h1 : ∫ u in Set.Ioc 0 x, summatory k u = ∫ u in Set.Ioc 0 x,
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Set.Ici (n : ℝ)).indicator (fun _ => (dk k n : ℝ)) u := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    exact summatory_eq_sum_indicator k hu.1.le hu.2
  rw [h1, MeasureTheory.integral_finsetSum]
  · unfold A1
    refine sum_congr rfl fun n hn => ?_
    rw [mem_Icc, Nat.le_floor_iff hx] at hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ici]
    have : Set.Ioc 0 x ∩ Set.Ici (n : ℝ) = Set.Icc (n : ℝ) x := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨hn0.trans_le h1, h2⟩, h1⟩
    rw [this, MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le hn.2, smul_eq_mul,
      mul_comm]
  · intro n _
    exact (MeasureTheory.integrableOn_const (by simp)).indicator measurableSet_Ici

end Piltz
