/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Statistics.Nonparametric.SignedRank
import Mathlib.Data.Sym.Card
import Mathlib.Order.Sym2

/-!
# The Hodges–Lehmann estimator

The *Walsh averages* of a sample `x : Fin n → ℝ` are the `M = n(n + 1)/2` numbers
`(x i + x j)/2` with `i ≤ j`, counted with multiplicity. The *Hodges–Lehmann estimator*
`hodgesLehmann x` is their median, the midpoint of the lower and the upper median. It is
equivariant under translations (for `n ≠ 0`) and under multiplication by real numbers.

Tukey's identity expresses the Wilcoxon signed-rank statistic `W⁺` of the shifted sample `x - θ`
as the number of Walsh averages above `θ`, for a sample with distinct entries no two of which have
average `θ`. Consequently the Hodges–Lehmann estimator is the point where the step function
`θ ↦ W⁺ (x - θ)` crosses `M/2`, the mean of `W⁺` under a symmetric law with null singletons.

## Main definitions

* `TauCeti.walshCount x t`: the number of Walsh averages of `x` at most `t`.
* `TauCeti.hodgesLehmann x`: the Hodges–Lehmann estimator.

## Main results

* `TauCeti.walshCount_add_card_lt`: the Walsh averages at most `t` and those above `t` are
  `n(n + 1)/2` in number; `TauCeti.walshCount_of_forall_le`: `walshCount x t = n(n + 1)/2` as soon
  as `t` is at least every observation; `TauCeti.monotone_walshCount`.
* `TauCeti.hodgesLehmann_eq_orderStatistic`: the estimator as the midpoint of the two middle order
  statistics of the Walsh averages; `TauCeti.hodgesLehmann_fin_zero`: the convention for `n = 0`.
* `TauCeti.hodgesLehmann_add_const`, `TauCeti.hodgesLehmann_smul`,
  `TauCeti.hodgesLehmann_add_const_smul`: equivariance.
* `TauCeti.measurable_hodgesLehmann`: the estimator is measurable.
* `TauCeti.card_lt_walsh_le_signedRankStatistic_sub`: `W⁺ (x - θ)` is at least the number of Walsh
  averages above `θ`, for every sample; `TauCeti.signedRankStatistic_sub_eq`: Tukey's identity.
* `TauCeti.lt_hodgesLehmann_of_walshCount_lt`, `TauCeti.hodgesLehmann_lt_of_lt_walshCount`: the
  estimator is above `θ` when fewer than half of the Walsh averages are at most `θ`, and below `θ`
  when more than half are and `θ` is not a Walsh average.
* `TauCeti.lt_hodgesLehmann_of_lt_signedRankStatistic`,
  `TauCeti.hodgesLehmann_lt_of_signedRankStatistic_lt`, `TauCeti.hodgesLehmann_crossing`: the
  estimator is where `θ ↦ W⁺ (x - θ)` crosses `M/2`.

## References

* M. Hollander, D. A. Wolfe and E. Chicken, *Nonparametric Statistical Methods*, 3rd edition,
  Wiley, 2014, (3.23)–(3.25), p. 56, and Comment 17, pp. 57–58.
-/

public section

open Finset

namespace TauCeti

variable {n : ℕ}

/-! ### The Walsh averages -/

/-- The number of Walsh averages `(x i + x j)/2`, `i ≤ j`, of the sample `x` that are at most
`t`. -/
noncomputable def walshCount (x : Fin n → ℝ) (t : ℝ) : ℕ :=
  #{p : Fin n × Fin n | p.1 ≤ p.2 ∧ (x p.1 + x p.2) / 2 ≤ t}

/-- The defining formula of the count of Walsh averages. -/
theorem walshCount_def (x : Fin n → ℝ) (t : ℝ) :
    walshCount x t = #{p : Fin n × Fin n | p.1 ≤ p.2 ∧ (x p.1 + x p.2) / 2 ≤ t} :=
  (rfl)

/-- The number of Walsh averages at most `t` is nondecreasing in `t`. -/
theorem monotone_walshCount (x : Fin n → ℝ) : Monotone (walshCount x) := fun s t hst ↦ by
  simp only [walshCount_def]
  exact card_le_card (monotone_filter_right _ fun p _ hp ↦ ⟨hp.1, hp.2.trans hst⟩)

/-- There are `n(n + 1)/2` pairs of indices `i ≤ j`. -/
private theorem card_subtype_le (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} = n * (n + 1) / 2 := by
  rw [← Fintype.card_congr Sym2.sortEquiv, Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm]

/-- A sample of size `n` has `n(n + 1)/2` Walsh averages: those at most `t` and those above
`t`. -/
theorem walshCount_add_card_lt (x : Fin n → ℝ) (t : ℝ) :
    walshCount x t + #{p : Fin n × Fin n | p.1 ≤ p.2 ∧ t < (x p.1 + x p.2) / 2} =
      n * (n + 1) / 2 := by
  simp only [walshCount_def, ← not_le, ← filter_filter]
  rw [card_filter_add_card_filter_not, ← card_subtype_le, Fintype.card_subtype]

/-- All `n(n + 1)/2` Walsh averages are at most `t` when all observations are. -/
theorem walshCount_of_forall_le {x : Fin n → ℝ} {t : ℝ} (h : ∀ i, x i ≤ t) :
    walshCount x t = n * (n + 1) / 2 := by
  rw [← walshCount_add_card_lt x t, left_eq_add, card_eq_zero, filter_eq_empty_iff]
  exact fun p _ hp ↦ hp.2.not_ge (by linarith [h p.1, h p.2])

/-- If `m` indices enumerate the pairs `i ≤ j`, then `m = n(n + 1)/2`. -/
private theorem card_walsh_eq_of_equiv {m : ℕ} (e : Fin m ≃ {p : Fin n × Fin n // p.1 ≤ p.2}) :
    n * (n + 1) / 2 = m := by
  rw [← card_subtype_le, ← Fintype.card_congr e, Fintype.card_fin]

/-- Along an enumeration of the pairs `i ≤ j`, `walshCount` counts the entries at most `t` of the
tuple of Walsh averages. -/
private theorem card_filter_walsh_le {m : ℕ} (e : Fin m ≃ {p : Fin n × Fin n // p.1 ≤ p.2})
    (x : Fin n → ℝ) (t : ℝ) :
    #{k | (x (e k).val.1 + x (e k).val.2) / 2 ≤ t} = walshCount x t := by
  rw [walshCount_def]
  refine card_bij (fun k _ ↦ (e k).val) (fun k hk ↦ ?_)
    (fun k _ l _ h ↦ e.injective (Subtype.ext h)) fun p hp ↦ ?_
  · simpa [(e k).property] using hk
  · rw [mem_filter_univ] at hp
    exact ⟨e.symm ⟨p, hp.1⟩, by simpa using hp.2, by simp⟩

/-! ### The estimator -/

/-- The **Hodges–Lehmann estimator**: the midpoint of the lower and the upper median of the
`M = n(n + 1)/2` Walsh averages `(x i + x j)/2`, `i ≤ j`. The lower median is the least `t` with
`M/2 ≤ walshCount x t`, the upper median the least `t` with `M/2 < walshCount x t`. For `n = 0`,
where there are no Walsh averages, the value is `0` by convention. -/
noncomputable def hodgesLehmann (x : Fin n → ℝ) : ℝ :=
  if n = 0 then 0 else
    (sInf {t | ((n * (n + 1) / 2 : ℕ) : ℝ) / 2 ≤ walshCount x t} +
      sInf {t | ((n * (n + 1) / 2 : ℕ) : ℝ) / 2 < walshCount x t}) / 2

/-- The defining formula of the Hodges–Lehmann estimator. -/
theorem hodgesLehmann_def (x : Fin n → ℝ) :
    hodgesLehmann x = if n = 0 then 0 else
      (sInf {t | ((n * (n + 1) / 2 : ℕ) : ℝ) / 2 ≤ walshCount x t} +
        sInf {t | ((n * (n + 1) / 2 : ℕ) : ℝ) / 2 < walshCount x t}) / 2 :=
  (rfl)

/-- The Hodges–Lehmann estimator of the empty sample is `0`. -/
@[simp]
theorem hodgesLehmann_fin_zero (x : Fin 0 → ℝ) : hodgesLehmann x = 0 := by
  simp [hodgesLehmann_def]

/-- The Hodges–Lehmann estimator is the midpoint of the two middle order statistics of the Walsh
averages: if `e` lists the `m + 1` pairs `i ≤ j`, these are the order statistics with the
zero-based positions `⌊m/2⌋` and `⌊(m + 1)/2⌋`, which coincide when the number `m + 1` of Walsh
averages is odd. -/
theorem hodgesLehmann_eq_orderStatistic {m : ℕ}
    (e : Fin (m + 1) ≃ {p : Fin n × Fin n // p.1 ≤ p.2}) (x : Fin n → ℝ) :
    hodgesLehmann x =
      (orderStatistic ⟨m / 2, by omega⟩ (fun k ↦ (x (e k).val.1 + x (e k).val.2) / 2) +
        orderStatistic ⟨(m + 1) / 2, by omega⟩
          (fun k ↦ (x (e k).val.1 + x (e k).val.2) / 2)) / 2 := by
  have hn : n ≠ 0 := (Fin.pos (e 0).val.1).ne'
  have hlower (c : ℕ) : ((m + 1 : ℕ) : ℝ) / 2 ≤ c ↔ m / 2 < c := by
    rw [div_le_iff₀ two_pos]
    norm_cast
    omega
  have hupper (c : ℕ) : ((m + 1 : ℕ) : ℝ) / 2 < c ↔ (m + 1) / 2 < c := by
    rw [div_lt_iff₀ two_pos]
    norm_cast
    omega
  -- Each median is the infimum of the closed half-line to the right of an order statistic.
  have hInf (k : Fin (m + 1)) : sInf {t | (k : ℕ) < walshCount x t} =
      orderStatistic k fun k ↦ (x (e k).val.1 + x (e k).val.2) / 2 := by
    simp only [← card_filter_walsh_le e, ← orderStatistic_le_iff]
    exact csInf_Ici
  simp only [hodgesLehmann_def, ite_eq_right hn, card_walsh_eq_of_equiv e, hlower, hupper, ← hInf]

/-- The pairs `i ≤ j` of indices of a nonempty sample can be listed. -/
private theorem exists_equiv_pairs (hn : n ≠ 0) :
    ∃ m, Nonempty (Fin (m + 1) ≃ {p : Fin n × Fin n // p.1 ≤ p.2}) := by
  have i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  have : Nonempty {p : Fin n × Fin n // p.1 ≤ p.2} := ⟨⟨(i, i), le_rfl⟩⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_ne_zero (α := {p : Fin n × Fin n // p.1 ≤ p.2}))
  exact ⟨m, ⟨(Fintype.equivFinOfCardEq hm).symm⟩⟩

/-- The Hodges–Lehmann estimator is measurable. -/
@[fun_prop]
theorem measurable_hodgesLehmann : Measurable (hodgesLehmann (n := n)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact measurable_of_countable _
  obtain ⟨m, ⟨e⟩⟩ := exists_equiv_pairs hn
  simp only [funext (hodgesLehmann_eq_orderStatistic e)]
  fun_prop

/-- The Hodges–Lehmann estimator of a nonempty sample is translation equivariant. For `n = 0` the
estimator is `0` by convention, which is not translation equivariant. -/
theorem hodgesLehmann_add_const (hn : n ≠ 0) (x : Fin n → ℝ) (c : ℝ) :
    hodgesLehmann (fun i ↦ x i + c) = hodgesLehmann x + c := by
  obtain ⟨m, ⟨e⟩⟩ := exists_equiv_pairs hn
  have h (k : Fin (m + 1)) :
      orderStatistic k (fun l ↦ (x (e l).val.1 + c + (x (e l).val.2 + c)) / 2) =
        orderStatistic k (fun l ↦ (x (e l).val.1 + x (e l).val.2) / 2) + c := by
    rw [← orderStatistic_comp_of_monotone (· + c) (add_left_mono (a := c))]
    congr 1 with l
    simp only [Function.comp_apply]
    ring
  rw [hodgesLehmann_eq_orderStatistic e, hodgesLehmann_eq_orderStatistic e, h, h]
  ring

/-- The Hodges–Lehmann estimator is equivariant under multiplication by a real number of any
sign. -/
theorem hodgesLehmann_smul (a : ℝ) (x : Fin n → ℝ) :
    hodgesLehmann (a • x) = a * hodgesLehmann x := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  obtain ⟨m, ⟨e⟩⟩ := exists_equiv_pairs hn
  have h : (fun l ↦ ((a • x) (e l).val.1 + (a • x) (e l).val.2) / 2) =
      (a * ·) ∘ fun l ↦ (x (e l).val.1 + x (e l).val.2) / 2 := by
    ext l
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    ring
  rw [hodgesLehmann_eq_orderStatistic e, hodgesLehmann_eq_orderStatistic e, h]
  rcases le_total 0 a with ha | ha
  · simp only [orderStatistic_comp_of_monotone _ (monotone_mul_left_of_nonneg ha)]
    ring
  · -- Multiplication by `a ≤ 0` exchanges the lower and the upper median.
    have hrev : Fin.rev (⟨m / 2, by omega⟩ : Fin (m + 1)) = ⟨(m + 1) / 2, by omega⟩ := by
      ext
      simp only [Fin.val_rev]
      omega
    simp only [orderStatistic_comp_of_antitone _ (antitone_mul_left ha), ← hrev, Fin.rev_rev]
    ring

/-- The Hodges–Lehmann estimator of a nonempty sample is translation and scale equivariant. -/
theorem hodgesLehmann_add_const_smul (hn : n ≠ 0) (x : Fin n → ℝ) (c a : ℝ) :
    hodgesLehmann (fun i ↦ x i + c) = hodgesLehmann x + c ∧
      hodgesLehmann (a • x) = a * hodgesLehmann x :=
  ⟨hodgesLehmann_add_const hn x c, hodgesLehmann_smul a x⟩

/-! ### Tukey's identity -/

/-- A Walsh average of `x` exceeds `θ` exactly when the sum of the two entries of `x - θ` is
positive. -/
private theorem lt_walsh_iff {a b θ : ℝ} : θ < (a + b) / 2 ↔ 0 < (a - θ) + (b - θ) := by
  constructor <;> intro h <;> linarith

/-- The signed-rank statistic of `x - θ` is at least the number of Walsh averages of `x` above
`θ`. Equality can fail when `|x i - θ| = |x j - θ|` for some `i ≠ j`. -/
theorem card_lt_walsh_le_signedRankStatistic_sub (x : Fin n → ℝ) (θ : ℝ) :
    (#{p : Fin n × Fin n | p.1 ≤ p.2 ∧ θ < (x p.1 + x p.2) / 2} : ℝ) ≤
      signedRankStatistic fun i ↦ x i - θ := by
  rw [signedRankStatistic_eq_card, Nat.cast_le]
  simp only [lt_walsh_iff]
  -- A pair with a positive sum is counted with the member of larger value in second place.
  refine card_le_card_of_surjOn (fun p ↦ (min p.1 p.2, max p.1 p.2)) ?_
  rintro ⟨i, j⟩ hp
  simp only [mem_coe, mem_filter_univ] at hp
  obtain ⟨hij, h⟩ := hp
  simp only [Set.mem_image, mem_coe, mem_filter_univ, Prod.exists, Prod.mk.injEq, abs_le]
  rcases le_total (x i - θ) (x j - θ) with hy | hy
  · exact ⟨i, j, ⟨by linarith, by linarith, hy⟩, min_eq_left hij, max_eq_right hij⟩
  · exact ⟨j, i, ⟨by linarith, by linarith, hy⟩, min_eq_right hij, max_eq_left hij⟩

/-- **Tukey's identity**: for a sample with distinct entries, no two of which have average `θ`,
the signed-rank statistic of `x - θ` is the number of Walsh averages of `x` above `θ`. An entry
may be equal to `θ`. -/
theorem signedRankStatistic_sub_eq {x : Fin n → ℝ} (hx : Function.Injective x) {θ : ℝ}
    (hθ : Pairwise fun i j ↦ (x i + x j) / 2 ≠ θ) :
    signedRankStatistic (fun i ↦ x i - θ) =
      #{p : Fin n × Fin n | p.1 ≤ p.2 ∧ θ < (x p.1 + x p.2) / 2} := by
  refine le_antisymm ?_ (card_lt_walsh_le_signedRankStatistic_sub x θ)
  rw [signedRankStatistic_eq_card, Nat.cast_le]
  simp only [lt_walsh_iff]
  have habs {i j : Fin n} (h : |x i - θ| = |x j - θ|) : i = j := by
    by_contra hij
    rcases abs_eq_abs.1 h with h | h
    · exact hij (hx (by linarith))
    · exact hθ hij (by linarith)
  -- Sorting the members of a pair is injective on the pairs counted by the statistic.
  refine card_le_card_of_injOn (fun p ↦ (min p.1 p.2, max p.1 p.2)) ?_ ?_
  · rintro ⟨i, j⟩ hp
    simp only [mem_coe, mem_filter_univ] at hp ⊢
    obtain ⟨hj, hle⟩ := hp
    have hadd : 0 < (x i - θ) + (x j - θ) := by
      rcases hle.lt_or_eq with h | h
      · linarith [(abs_lt.1 h).1]
      · rw [habs (h.trans (abs_of_pos hj).symm)]
        exact add_pos hj hj
    rcases le_total i j with hij | hij
    · simpa [hij] using hadd
    · simpa [hij, add_comm] using hadd
  · rintro ⟨i, j⟩ hp ⟨k, l⟩ hq h
    simp only [mem_coe, mem_filter_univ, Prod.mk.injEq] at hp hq h ⊢
    have hcases : i = k ∧ j = l ∨ i = l ∧ j = k := by
      rcases le_total i j with hij | hij <;> rcases le_total k l with hkl | hkl <;>
        simp only [hij, hkl, min_eq_left, min_eq_right, max_eq_left, max_eq_right] at h <;>
        tauto
    rcases hcases with h | ⟨rfl, rfl⟩
    · exact h
    · have hij : i = j :=
        habs (le_antisymm (hp.2.trans (le_abs_self _)) (hq.2.trans (le_abs_self _)))
      exact ⟨hij, hij.symm⟩

/-! ### The crossing of the signed-rank statistic -/

/-- If fewer than half of the Walsh averages are at most `θ`, then `θ` is below the Hodges–Lehmann
estimator. -/
theorem lt_hodgesLehmann_of_walshCount_lt {x : Fin n → ℝ} {θ : ℝ}
    (h : walshCount x θ < ((n * (n + 1) / 2 : ℕ) : ℝ) / 2) : θ < hodgesLehmann x := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [walshCount_def] at h
  obtain ⟨m, ⟨e⟩⟩ := exists_equiv_pairs hn
  have hcount : walshCount x θ * 2 < m + 1 := by
    rw [card_walsh_eq_of_equiv e, lt_div_iff₀ two_pos] at h
    exact_mod_cast h
  have hlt (k : Fin (m + 1)) (hk : m / 2 ≤ k) :
      θ < orderStatistic k fun l ↦ (x (e l).val.1 + x (e l).val.2) / 2 := by
    rw [← not_le, orderStatistic_le_iff, card_filter_walsh_le e]
    omega
  rw [hodgesLehmann_eq_orderStatistic e]
  linarith [hlt ⟨m / 2, by omega⟩ le_rfl, hlt ⟨(m + 1) / 2, by omega⟩ (by simp only; omega)]

/-- If more than half of the Walsh averages are at most `θ`, and `θ` is not itself a Walsh average,
then `θ` is above the Hodges–Lehmann estimator. -/
theorem hodgesLehmann_lt_of_lt_walshCount {x : Fin n → ℝ} {θ : ℝ}
    (hθ : ∀ i j, (x i + x j) / 2 ≠ θ)
    (h : ((n * (n + 1) / 2 : ℕ) : ℝ) / 2 < walshCount x θ) : hodgesLehmann x < θ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [walshCount_def] at h
  obtain ⟨m, ⟨e⟩⟩ := exists_equiv_pairs hn
  have hcount : m + 1 < walshCount x θ * 2 := by
    rw [card_walsh_eq_of_equiv e, div_lt_iff₀ two_pos] at h
    exact_mod_cast h
  have hlt (k : Fin (m + 1)) (hk : (k : ℕ) ≤ (m + 1) / 2) :
      (orderStatistic k fun l ↦ (x (e l).val.1 + x (e l).val.2) / 2) < θ := by
    refine lt_of_le_of_ne ?_ ?_
    · rw [orderStatistic_le_iff, card_filter_walsh_le e]
      omega
    · rw [orderStatistic_def]
      exact hθ _ _
  rw [hodgesLehmann_eq_orderStatistic e]
  linarith [hlt ⟨m / 2, by omega⟩ (by simp only; omega), hlt ⟨(m + 1) / 2, by omega⟩ le_rfl]

/-- If the signed-rank statistic of `x - θ` exceeds half the number `n(n + 1)/2` of Walsh averages,
then `θ` is below the Hodges–Lehmann estimator, for a sample with distinct entries no two of which
have average `θ`. -/
theorem lt_hodgesLehmann_of_lt_signedRankStatistic {x : Fin n → ℝ} (hx : Function.Injective x)
    {θ : ℝ} (hθ : Pairwise fun i j ↦ (x i + x j) / 2 ≠ θ)
    (h : ((n * (n + 1) / 2 : ℕ) : ℝ) / 2 < signedRankStatistic fun i ↦ x i - θ) :
    θ < hodgesLehmann x := by
  refine lt_hodgesLehmann_of_walshCount_lt ?_
  rw [signedRankStatistic_sub_eq hx hθ] at h
  have hadd := congrArg (Nat.cast (R := ℝ)) (walshCount_add_card_lt x θ)
  rw [Nat.cast_add] at hadd
  linarith

/-- If the signed-rank statistic of `x - θ` is less than half the number `n(n + 1)/2` of Walsh
averages, then `θ` is above the Hodges–Lehmann estimator, for every sample of which `θ` is not a
Walsh average. Ties in the sample are allowed. -/
theorem hodgesLehmann_lt_of_signedRankStatistic_lt {x : Fin n → ℝ} {θ : ℝ}
    (hθ : ∀ i j, (x i + x j) / 2 ≠ θ)
    (h : (signedRankStatistic fun i ↦ x i - θ) < ((n * (n + 1) / 2 : ℕ) : ℝ) / 2) :
    hodgesLehmann x < θ := by
  refine hodgesLehmann_lt_of_lt_walshCount hθ ?_
  have hle := card_lt_walsh_le_signedRankStatistic_sub x θ
  have hadd := congrArg (Nat.cast (R := ℝ)) (walshCount_add_card_lt x θ)
  rw [Nat.cast_add] at hadd
  linarith

/-- The Hodges–Lehmann estimator is the point where `θ ↦ W⁺ (x - θ)` crosses half the number
`n(n + 1)/2` of Walsh averages, for a sample with distinct entries and `θ` not a Walsh average. -/
theorem hodgesLehmann_crossing {x : Fin n → ℝ} (hx : Function.Injective x) {θ : ℝ}
    (hθ : ∀ i j, (x i + x j) / 2 ≠ θ) :
    (((n * (n + 1) / 2 : ℕ) : ℝ) / 2 < signedRankStatistic (fun i ↦ x i - θ) →
        θ < hodgesLehmann x) ∧
      (signedRankStatistic (fun i ↦ x i - θ) < ((n * (n + 1) / 2 : ℕ) : ℝ) / 2 →
        hodgesLehmann x < θ) :=
  ⟨lt_hodgesLehmann_of_lt_signedRankStatistic hx fun i j _ ↦ hθ i j,
    hodgesLehmann_lt_of_signedRankStatistic_lt hθ⟩

end TauCeti
