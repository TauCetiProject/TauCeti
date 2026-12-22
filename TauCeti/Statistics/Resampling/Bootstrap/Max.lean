/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Resampling.Bootstrap.Basic
public import TauCeti.Probability.Cdf.KolmogorovDist
import TauCeti.Order.ConditionallyCompleteLattice.Finite
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import Mathlib.Data.Finset.CastCard

/-!
# The bootstrap of the sample maximum

For a sample of size `n ≥ 1` in a conditionally complete linear order, a resample of size `m ≥ 1`
has the same maximum as the sample exactly when it includes a maximizing index. If singletons
are measurable and the maximum is unique, this happens with probability `1 - (1 - 1/n)ᵐ`.
Ties can only increase this probability.

For a real sample the bootstrap law of `b (X₍ₙ₎ - X*₍ₘ₎)` therefore has an atom of mass at least
`1 - (1 - 1/n)ᵐ` at zero. By the jump bound its Kolmogorov distance from every law whose
distribution function is continuous at zero is at least `(1 - (1 - 1/n)ᵐ)/2`. For `m = n` this is
at least `(1 - e⁻¹)/2`, and `1 - (1 - 1/n)ⁿ` decreases to `1 - e⁻¹` (see
`TauCeti.Analysis.SpecificLimits.OneSubDivPow`).

## Main results

* `TauCeti.bootstrapKernel_iSup_eq_one_sub_pow` gives the exact atom for any sample with
  measurable singletons in the observation space.
* `TauCeti.bootstrapKernel_iSup_eq` specializes this formula to a unique maximum under the
  same measurability assumption.
* `TauCeti.le_bootstrapKernel_iSup` bounds the outer measure from below even with ties and
  without assuming measurable singletons.
* `TauCeti.le_kolmogorovDist_bootstrapLaw_max` gives the finite-sample inconsistency bound for
  every resample size `m`.
* `TauCeti.le_kolmogorovDist_bootstrapLaw_max_uniform` gives the bound uniform in `n` for `m = n`.

## References

* J. Shao, D. Tu, *The Jackknife and Bootstrap*, Springer, 1995, (3.79) and Example 3.9, p. 123.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Problem 23.3,
  p. 340.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace TauCeti

section Atom

variable {E : Type*} [ConditionallyCompleteLinearOrder E]

/-- Among the index maps `k : Fin m → Fin n`, drawn uniformly, the proportion for which `x ∘ k`
attains the maximum of `x` is one minus the proportion of those that avoid every maximizer. -/
private theorem uniformOn_iSup_comp_eq_one_sub_pow {n m : ℕ} [NeZero n] [NeZero m]
    (x : Fin n → E) :
    (uniformOn (Set.univ : Set (Fin m → Fin n))).real
        ((fun k ↦ x ∘ k) ⁻¹' {y | ⨆ j, y j = ⨆ j, x j}) =
      1 - (((Finset.univ.filter fun i ↦ x i ≠ ⨆ j, x j).card : ℝ) / n) ^ m := by
  set s := Finset.univ.filter fun i ↦ x i ≠ ⨆ j, x j
  set A : Finset (Fin m → Fin n) := Fintype.piFinset fun _ ↦ s
  have hpre : (fun k : Fin m → Fin n ↦ x ∘ k) ⁻¹' {y | ⨆ j, y j = ⨆ j, x j} = (↑A)ᶜ := by
    ext k
    simp [ciSup_comp_eq_ciSup_iff (Finite.bddAbove_range x), A, s]
  rw [hpre, measureReal_compl A.measurableSet, probReal_univ, Finset.uniformOn_univ_real_finset A]
  simp [A, div_pow]

/-- All but one of the `n` indices make up the proportion `1 - 1/n`. -/
private theorem card_erase_div_eq {n : ℕ} (i : Fin n) :
    ((Finset.univ.erase i).card : ℝ) / n = 1 - 1 / (n : ℝ) := by
  rw [Finset.cast_card_erase_of_mem (R := ℝ) (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, one_sub_div (Nat.cast_ne_zero.2 i.pos.ne')]

variable [MeasurableSpace E]

/-- The probability of retaining the sample maximum is one minus the probability that
every draw comes from the indices at which the maximum is missed. -/
theorem bootstrapKernel_iSup_eq_one_sub_pow [MeasurableSingletonClass E] {n m : ℕ} [NeZero n]
    [NeZero m] (x : Fin n → E) :
    (bootstrapKernel n m x).real {y | ⨆ j, y j = ⨆ j, x j} =
      1 - (((Finset.univ.filter fun i ↦ x i ≠ ⨆ j, x j).card : ℝ) / n) ^ m := by
  have hS : NullMeasurableSet {y : Fin m → E | ⨆ j, y j = ⨆ j, x j} (bootstrapKernel n m x) :=
    (aemeasurable_bootstrapKernel n m x fun y ↦ ⨆ j, y j).nullMeasurableSet_preimage
      (measurableSet_singleton (⨆ j, x j))
  rw [bootstrapKernel_eq_map_uniformOn] at hS ⊢
  rw [← uniformOn_iSup_comp_eq_one_sub_pow, measureReal_def, measureReal_def,
    Measure.map_apply₀ (measurable_of_finite _).aemeasurable hS]

/-- **The bootstrap atom of the maximum** (Shao–Tu, (3.79)). For a unique maximum, the
resample maximum equals it with probability one minus the probability of missing its index. -/
theorem bootstrapKernel_iSup_eq [MeasurableSingletonClass E] {n m : ℕ} [NeZero m] (x : Fin n → E)
    (huniq : ∃! i, x i = ⨆ j, x j) :
    (bootstrapKernel n m x).real {y | ⨆ j, y j = ⨆ j, x j} = 1 - (1 - 1 / (n : ℝ)) ^ m := by
  have : NeZero n := ⟨huniq.choose.pos.ne'⟩
  have hs : (Finset.univ.filter fun j ↦ x j ≠ ⨆ l, x l) = Finset.univ.erase huniq.choose := by
    rw [← Finset.filter_ne]
    exact Finset.filter_congr fun _ _ ↦ not_congr huniq.choose_eq_iff.symm
  rw [bootstrapKernel_iSup_eq_one_sub_pow, hs, card_erase_div_eq]

/-- For every sample, ties allowed, the resample maximum equals the sample maximum with probability
at least `1 - (1 - 1/n)ᵐ`, the probability of drawing a fixed maximizing index. If `E` does not have
measurable singletons, the bound is for the outer measure of the event. For `n = 0` or `m = 0` it is
`0`. -/
theorem le_bootstrapKernel_iSup {n m : ℕ} (x : Fin n → E) :
    1 - (1 - 1 / (n : ℝ)) ^ m ≤ (bootstrapKernel n m x).real {y | ⨆ j, y j = ⨆ j, x j} := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  obtain rfl | hm := eq_or_ne m 0
  · simp
  have : NeZero n := ⟨hn⟩
  have : NeZero m := ⟨hm⟩
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := x)
  have hs : (Finset.univ.filter fun j ↦ x j ≠ ⨆ l, x l) ⊆ Finset.univ.erase i :=
    Finset.subset_erase.mpr ⟨Finset.subset_univ _, by simp [hi]⟩
  calc 1 - (1 - 1 / (n : ℝ)) ^ m = 1 - (((Finset.univ.erase i).card : ℝ) / n) ^ m := by
        rw [card_erase_div_eq]
    _ ≤ 1 - (((Finset.univ.filter fun j ↦ x j ≠ ⨆ l, x l).card : ℝ) / n) ^ m := by gcongr
    _ ≤ (bootstrapKernel n m x).real {y | ⨆ j, y j = ⨆ j, x j} := by
        rw [← uniformOn_iSup_comp_eq_one_sub_pow, measureReal_def, measureReal_def]
        refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
        rw [bootstrapKernel_eq_map_uniformOn]
        exact Measure.le_map_apply (measurable_of_finite _).aemeasurable _

end Atom

/-- **Inconsistency of the bootstrap of the maximum** (Shao–Tu, Example 3.9). For any sample, any
resample size `m` and any normalization `b`, the bootstrap law of `b (X₍ₙ₎ - X*₍ₘ₎)` is at distance
at least `(1 - (1 - 1/n)ᵐ)/2` from any law whose distribution function is continuous at zero. -/
theorem le_kolmogorovDist_bootstrapLaw_max {n m : ℕ} (x : Fin n → ℝ)
    (b : ℝ) (G : Measure ℝ) (hG : ContinuousAt (cdf G) 0) :
    (1 - (1 - 1 / (n : ℝ)) ^ m) / 2 ≤
      kolmogorovDist (bootstrapLaw n m (fun x y ↦ b * ((⨆ j, x j) - ⨆ j, y j)) x) G := by
  obtain rfl | hn := eq_or_ne n 0
  · simpa using kolmogorovDist_nonneg _ _
  have : NeZero n := ⟨hn⟩
  have hR := aemeasurable_bootstrapKernel n m x fun y ↦ b * ((⨆ j, x j) - ⨆ j, y j)
  refine le_trans ?_ (measureReal_singleton_div_two_le_kolmogorovDist _ _ (x := 0) hG)
  gcongr
  refine (le_bootstrapKernel_iSup x).trans ?_
  rw [bootstrapLaw_def, map_measureReal_apply_of_aemeasurable hR (measurableSet_singleton 0)]
  refine measureReal_mono fun y hy ↦ ?_
  simp only [Set.mem_ofPred_eq] at hy
  simp [hy]

/-- The distance bound `(1 - e⁻¹)/2` for a resample of the size of the sample holds uniformly
over all nonempty samples. -/
theorem le_kolmogorovDist_bootstrapLaw_max_uniform {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    (b : ℝ) (G : Measure ℝ) (hG : ContinuousAt (cdf G) 0) :
    (1 - Real.exp (-1)) / 2 ≤
      kolmogorovDist (bootstrapLaw n n (fun x y ↦ b * ((⨆ j, x j) - ⨆ j, y j)) x) G := by
  refine le_trans ?_ (le_kolmogorovDist_bootstrapLaw_max (m := n) x b G hG)
  linarith [Real.one_sub_div_pow_le_exp_neg (n := n) (t := 1)
    (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n))]

end TauCeti
