/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import TauCeti.Statistics.Samples.EmpiricalCdf

/-!
# Breakdown points

The finite-sample *replacement breakdown point* of an estimator `T : (Fin n → E) → F` at a sample
`x` is the least fraction `m / n` of observations whose arbitrary replacement makes `T` unbounded:

`breakdownPoint T x = ⨅ m ≤ n, ¬ IsBounded (T '' {y | #{i | y i ≠ x i} ≤ m}), m / n`,

and `⊤` when no number `m ≤ n` of replacements does, that is when `T` has bounded range. This is
the case for a constant estimator and for `n = 0`.

The sample mean has breakdown point `1 / n` at every sample of size `n`: one replaced
observation moves it anywhere. The sample median of `2 m + 1` observations has breakdown point
`(m + 1) / (2 m + 1)`: after at most `m` replacements at least `m + 1` original observations
remain, so at most `m` observations lie below the original minimum or above the original
maximum, and the median stays between these two; `m + 1` observations replaced by a large value
`t` move the median to at least `t`.

## Main definitions

* `TauCeti.breakdownPoint T x`: the replacement breakdown point of `T` at the sample `x`.

## Main results

* `TauCeti.breakdownPoint_le`, `TauCeti.le_breakdownPoint_iff`: the two bounds of the infimum.
* `TauCeti.breakdownPoint_eq_div`: if `k` replacements make `T` unbounded and fewer do not,
  the breakdown point is `k / n`.
* `TauCeti.breakdownPoint_eq_top_iff`: the breakdown point is `⊤` exactly when `T` has bounded
  range; `TauCeti.breakdownPoint_const`, `TauCeti.breakdownPoint_of_subsingleton`.
* `TauCeti.breakdownPoint_eq_one_div`: if `T` is unbounded along the replacements of one
  observation, the breakdown point is `1 / n`.
* `TauCeti.breakdownPoint_smul_sum`, `TauCeti.breakdownPoint_sampleMean`: a nonzero multiple of
  the sum of the observations, in particular the sample mean, has breakdown point `1 / n`.
* `TauCeti.breakdownPoint_sampleMedian`: the median of `2 m + 1` real observations has breakdown
  point `(m + 1) / (2 m + 1)`.

## References

* J. Jurečková and P. K. Sen, *Robust Statistical Procedures: Asymptotics and Interrelations*,
  Wiley, 1996, (2.3.16), p. 26.
-/

public section

noncomputable section

open Finset Bornology
open scoped ENNReal

namespace TauCeti

variable {E F : Type*} [Bornology F] {n : ℕ}

open Classical in
/-- The finite-sample **replacement breakdown point** of an estimator `T` at a sample `x`: the
least fraction `m / n` of observations whose replacement can make `T` unbounded, and `⊤` when no
number `m ≤ n` of replacements does (in particular for `n = 0`). -/
def breakdownPoint (T : (Fin n → E) → F) (x : Fin n → E) : ℝ≥0∞ :=
  ⨅ (m : ℕ) (_ : m ≤ n) (_ : ¬ IsBounded (T '' {y | #{i | y i ≠ x i} ≤ m})), (m : ℝ≥0∞) / n

variable {T : (Fin n → E) → F} {x : Fin n → E}

section DecidableEq

variable [DecidableEq E]

/-- The defining formula of `TauCeti.breakdownPoint`, for any decidable equality on `E`. -/
theorem breakdownPoint_def (T : (Fin n → E) → F) (x : Fin n → E) :
    breakdownPoint T x =
      ⨅ (m : ℕ) (_ : m ≤ n) (_ : ¬ IsBounded (T '' {y | #{i | y i ≠ x i} ≤ m})),
        (m : ℝ≥0∞) / n := by
  unfold breakdownPoint
  congr!

/-- If `m` replacements make `T` unbounded, the breakdown point is at most `m / n`. -/
theorem breakdownPoint_le {m : ℕ} (h : ¬ IsBounded (T '' {y | #{i | y i ≠ x i} ≤ m})) :
    breakdownPoint T x ≤ m / n := by
  rw [breakdownPoint_def]
  rcases le_or_gt m n with hm | hm
  · exact iInf₂_le_of_le m hm (iInf_le _ h)
  · -- More than `n` replacements are `n` replacements.
    have hsub : {y : Fin n → E | #{i | y i ≠ x i} ≤ m} ⊆ {y | #{i | y i ≠ x i} ≤ n} :=
      fun y _ ↦ (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin])
    have hn : ¬ IsBounded (T '' {y | #{i | y i ≠ x i} ≤ n}) :=
      fun hb ↦ h (hb.subset (Set.image_mono hsub))
    refine le_trans ?_ (ENNReal.div_le_div_right (Nat.cast_le.2 hm.le) _)
    exact iInf₂_le_of_le n le_rfl (iInf_le _ hn)

/-- A lower bound for the breakdown point is a lower bound for every fraction `m / n` of
replacements that make `T` unbounded. -/
theorem le_breakdownPoint_iff {a : ℝ≥0∞} :
    a ≤ breakdownPoint T x ↔
      ∀ m ≤ n, ¬ IsBounded (T '' {y | #{i | y i ≠ x i} ≤ m}) → a ≤ m / n := by
  rw [breakdownPoint_def]
  simp only [le_iInf_iff]

/-- If `k` replacements make `T` unbounded and fewer replacements do not, the breakdown point is
`k / n`. -/
theorem breakdownPoint_eq_div {k : ℕ}
    (hlt : ∀ m < k, IsBounded (T '' {y | #{i | y i ≠ x i} ≤ m}))
    (h : ¬ IsBounded (T '' {y | #{i | y i ≠ x i} ≤ k})) : breakdownPoint T x = k / n := by
  refine le_antisymm (breakdownPoint_le h) (le_breakdownPoint_iff.2 fun m _ hm ↦ ?_)
  exact ENNReal.div_le_div_right (Nat.cast_le.2 (le_of_not_gt fun hmk ↦ hm (hlt m hmk))) _

end DecidableEq

/-- The breakdown point is `⊤` exactly when the estimator has bounded range. -/
theorem breakdownPoint_eq_top_iff : breakdownPoint T x = ⊤ ↔ IsBounded (Set.range T) := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ top_le_iff.1 (le_breakdownPoint_iff.2 fun m _ hm ↦
    (hm (h.subset (Set.image_subset_range _ _))).elim)⟩
  by_contra hb
  -- Replacing all `n` observations gives every sample.
  have huniv : {y : Fin n → E | #{i | y i ≠ x i} ≤ n} = Set.univ :=
    Set.eq_univ_of_forall fun y ↦ (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin])
  have hle := breakdownPoint_le (T := T) (x := x) (m := n) (by rwa [huniv, Set.image_univ])
  rw [h, top_le_iff, ENNReal.div_eq_top_iff] at hle
  rcases hle with ⟨h0, h0'⟩ | ⟨htop, -⟩
  · exact h0 h0'
  · exact ENNReal.natCast_ne_top n htop

/-- A constant estimator has breakdown point `⊤`. -/
@[simp] theorem breakdownPoint_const (c : F) (x : Fin n → E) :
    breakdownPoint (fun _ : Fin n → E ↦ c) x = ⊤ :=
  breakdownPoint_eq_top_iff.2 (isBounded_singleton.subset Set.range_const_subset)

/-- An estimator with values in a subsingleton has breakdown point `⊤`. -/
theorem breakdownPoint_of_subsingleton [Subsingleton F] (T : (Fin n → E) → F)
    (x : Fin n → E) : breakdownPoint T x = ⊤ :=
  breakdownPoint_eq_top_iff.2 Set.subsingleton_of_subsingleton.finite.isBounded

/-- An estimator on samples of size `0` has breakdown point `⊤`. -/
@[simp] theorem breakdownPoint_fin_zero (T : (Fin 0 → E) → F) (x : Fin 0 → E) :
    breakdownPoint T x = ⊤ :=
  breakdownPoint_eq_top_iff.2 (Set.subsingleton_range T).finite.isBounded

/-- If `T` is unbounded along the replacements of the single observation `i` of the sample `x`,
its breakdown point at `x` is `1 / n`. -/
theorem breakdownPoint_eq_one_div (i : Fin n)
    (h : ¬ IsBounded (Set.range fun t ↦ T (Function.update x i t))) :
    breakdownPoint T x = 1 / n := by
  classical
  rw [← Nat.cast_one]
  refine breakdownPoint_eq_div (fun m hm ↦ ?_) fun hb ↦ h (hb.subset ?_)
  · -- Without replacements the only sample is `x` itself.
    refine (isBounded_singleton (x := T x)).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    have hy0 : #{i | y i ≠ x i} = 0 := by
      have : #{i | y i ≠ x i} ≤ m := hy
      omega
    rw [card_eq_zero, filter_eq_empty_iff] at hy0
    exact congrArg T (funext fun j ↦ not_not.1 (hy0 (mem_univ j)))
  · rintro _ ⟨t, rfl⟩
    refine Set.mem_image_of_mem T ((card_le_card fun j hj ↦ ?_).trans (card_singleton i).le)
    rw [mem_singleton]
    by_contra hji
    exact (mem_filter.1 hj).2 (Function.update_of_ne hji t x)

/-- A nonzero multiple of the sum of the observations, with values in a nontrivial normed space,
has breakdown point `1 / n` at every sample (for `n = 0` both sides are `⊤`). -/
theorem breakdownPoint_smul_sum {𝕜 V : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [Nontrivial V] {c : 𝕜} (hc : c ≠ 0)
    (x : Fin n → V) : breakdownPoint (fun z : Fin n → V ↦ c • ∑ i, z i) x = 1 / n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [breakdownPoint_fin_zero, Nat.cast_zero, ENNReal.div_zero one_ne_zero]
  -- Replacing the first observation moves the estimator to every point of `V`.
  have hrange : (Set.range fun t ↦ c • ∑ j, Function.update x ⟨0, hn⟩ t j) = Set.univ := by
    refine Set.range_eq_univ.2 fun v ↦ ⟨c⁻¹ • v - ∑ j ∈ univ \ {⟨0, hn⟩}, x j, ?_⟩
    rw [sum_update_of_mem (mem_univ _), sub_add_cancel, smul_inv_smul₀ hc]
  refine breakdownPoint_eq_one_div ⟨0, hn⟩ fun hb ↦ NormedSpace.unbounded_univ 𝕜 V ?_
  rwa [hrange] at hb

/-- **The breakdown point of the sample mean.** The mean of `n` real observations has breakdown
point `1 / n` at every sample (for `n = 0` both sides are `⊤`). -/
theorem breakdownPoint_sampleMean (x : Fin n → ℝ) :
    breakdownPoint (fun z : Fin n → ℝ ↦ (n : ℝ)⁻¹ * ∑ i, z i) x = 1 / n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [breakdownPoint_fin_zero, Nat.cast_zero, ENNReal.div_zero one_ne_zero]
  · exact breakdownPoint_smul_sum (𝕜 := ℝ) (V := ℝ) (c := (n : ℝ)⁻¹)
      (inv_ne_zero (Nat.cast_ne_zero.2 hn.ne')) x

/-- The median of `2 m + 1` observations is at most `t` exactly when more than `m` of them are at
most `t`. -/
private theorem sampleQuantile_half_le_iff {m : ℕ} (y : Fin (2 * m + 1) → ℝ) (t : ℝ) :
    sampleQuantile y (1 / 2) ≤ t ↔ m < #{i | y i ≤ t} := by
  rw [sampleQuantile_le_iff y (by norm_num) (by norm_num), empiricalCdf_eq_card_filter_div,
    Fintype.card_fin, le_div_iff₀ (by positivity)]
  -- In natural numbers the inequality reads `2 * m + 1 ≤ 2 * #{i | y i ≤ t}`.
  have hcast : (1 / 2 : ℝ) * ((2 * m + 1 : ℕ) : ℝ) ≤ (#{i | y i ≤ t} : ℝ) ↔
      2 * m + 1 ≤ 2 * #{i | y i ≤ t} := by
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    constructor <;> intro h <;> linarith
  rw [hcast]
  omega

/-- **The breakdown point of the sample median.** The median of `2 m + 1` real observations has
breakdown point `(m + 1) / (2 m + 1)` at every sample. -/
theorem breakdownPoint_sampleMedian (m : ℕ) (x : Fin (2 * m + 1) → ℝ) :
    breakdownPoint (fun z : Fin (2 * m + 1) → ℝ ↦ sampleQuantile z (1 / 2)) x =
      ((m + 1 : ℕ) : ℝ≥0∞) / ((2 * m + 1 : ℕ) : ℝ≥0∞) := by
  refine breakdownPoint_eq_div (fun k hk ↦ ?_) fun hb ↦ ?_
  · -- At most `m` replacements keep the median between the extremes of `x`.
    obtain ⟨L, hL⟩ := (Set.finite_range x).bddBelow
    obtain ⟨M, hM⟩ := (Set.finite_range x).bddAbove
    refine (Metric.isBounded_Icc L M).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    have hy' : #{i | y i ≠ x i} ≤ m := le_trans hy (by omega)
    have hsplit : #{i | y i = x i} + #{i | y i ≠ x i} = 2 * m + 1 :=
      (card_filter_add_card_filter_not _).trans (by rw [card_univ, Fintype.card_fin])
    refine ⟨le_of_forall_lt fun t ht ↦ ?_, (sampleQuantile_half_le_iff y M).2 ?_⟩
    · rw [← not_le, sampleQuantile_half_le_iff, not_lt]
      refine (card_le_card fun i hi ↦ ?_).trans hy'
      rw [mem_filter] at hi ⊢
      exact ⟨hi.1, fun h ↦ (ht.trans_le (hL ⟨i, rfl⟩)).not_ge (h ▸ hi.2)⟩
    · have hsub : #{i | y i = x i} ≤ #{i | y i ≤ M} := card_le_card fun i hi ↦ by
        rw [mem_filter] at hi ⊢
        exact ⟨hi.1, hi.2 ▸ hM ⟨i, rfl⟩⟩
      omega
  · -- Replacing `m + 1` observations by a value above a bound of the medians moves the median.
    obtain ⟨R, hR⟩ := (isBounded_iff_bddBelow_bddAbove.1 hb).2
    obtain ⟨s, -, hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (2 * m + 1))))
      (n := m + 1) (by rw [card_univ, Fintype.card_fin]; omega)
    have hmem : s.piecewise (fun _ ↦ R + 1) x ∈ {y | #{i | y i ≠ x i} ≤ m + 1} := by
      refine (card_le_card fun i hi ↦ ?_).trans hs.le
      by_contra his
      exact (mem_filter.1 hi).2 (piecewise_eq_of_notMem _ _ _ his)
    have hlt := (sampleQuantile_half_le_iff _ R).1 (hR (Set.mem_image_of_mem _ hmem))
    have hcompl : #{i | s.piecewise (fun _ ↦ R + 1) x i ≤ R} ≤ #sᶜ := card_le_card fun i hi ↦ by
      rw [mem_compl]
      intro his
      rw [mem_filter, piecewise_eq_of_mem _ _ _ his] at hi
      linarith [hi.2]
    rw [card_compl, Fintype.card_fin, hs] at hcompl
    omega

/-- **Breakdown points of the mean and the median.** The sample mean has breakdown point `1 / n`
at every sample of size `n`, and the sample median of `2 m + 1` observations has breakdown
point `(m + 1) / (2 m + 1)`. -/
theorem breakdownPoint_sampleMean_and_median (n m : ℕ) (x : Fin n → ℝ)
    (y : Fin (2 * m + 1) → ℝ) :
    breakdownPoint (fun z : Fin n → ℝ ↦ (n : ℝ)⁻¹ * ∑ i, z i) x = 1 / (n : ℝ≥0∞) ∧
      breakdownPoint (fun z : Fin (2 * m + 1) → ℝ ↦ sampleQuantile z (1 / 2)) y =
        ((m + 1 : ℕ) : ℝ≥0∞) / ((2 * m + 1 : ℕ) : ℝ≥0∞) :=
  ⟨breakdownPoint_sampleMean x, breakdownPoint_sampleMedian m y⟩

end TauCeti
