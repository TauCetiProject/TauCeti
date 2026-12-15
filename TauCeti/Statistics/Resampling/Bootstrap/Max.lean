/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Resampling.Bootstrap.Basic
public import TauCeti.Probability.Cdf.KolmogorovDist
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Order.ConditionallyCompleteLattice.Finite
import TauCeti.Analysis.SpecificLimits.OneSubOneDivPow

/-!
# The bootstrap of the sample maximum

For a sample `x : Fin n → ℝ` whose maximum is attained at exactly one index, a resample of size
`n` drawn with replacement has the same maximum exactly when that index is drawn, which happens
with probability `1 - (1 - 1/n)ⁿ` (`TauCeti.bootstrapKernel_iSup_eq`). This number decreases in
`n ≥ 1` to `1 - e⁻¹` (`TauCeti.monotoneOn_one_sub_one_div_pow`,
`TauCeti.tendsto_one_sub_one_div_pow`). Consequently the bootstrap law of `b (X₍ₙ₎ - X*₍ₙ₎)` has
an atom of mass at least `1 - (1 - 1/n)ⁿ` at `0`. By the jump bound of the Kolmogorov distance it
is at distance at least `(1 - (1 - 1/n)ⁿ)/2 ≥ (1 - e⁻¹)/2` from every law whose distribution
function is continuous at `0`, in particular from every law with a continuous distribution
function, so the bootstrap of the maximum is inconsistent. A sample with distinct values has a
unique maximum (`TauCeti.existsUnique_eq_iSup_of_injective`), which is the almost sure situation
for a continuous distribution function.

## Main results

* `TauCeti.bootstrapKernel_iSup_eq`: the bootstrap atom `1 - (1 - 1/n)ⁿ`.
* `TauCeti.le_kolmogorovDist_bootstrapLaw_max`: the inconsistency bound at a fixed sample.
* `TauCeti.le_kolmogorovDist_bootstrapLaw_max_of_injective`: the bound `(1 - e⁻¹)/2`, uniform in
  `n`, at a sample with distinct values.

## References

* J. Shao, D. Tu, *The Jackknife and Bootstrap*, Springer, 1995, (3.79) and Example 3.9, p. 123.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Problem 23.3,
  p. 340.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace TauCeti

/-- **The bootstrap atom of the maximum** (Shao–Tu, (3.79)): if the maximum of `x : Fin n → ℝ`
is attained at exactly one index, then the resample maximum equals the sample maximum with
probability `1 - (1 - 1/n)ⁿ`, one minus the probability that this index is never drawn. -/
theorem bootstrapKernel_iSup_eq {n : ℕ} (x : Fin n → ℝ) (huniq : ∃! i, x i = ⨆ j, x j) :
    (bootstrapKernel n n x).real {y | ⨆ j, y j = ⨆ j, x j} = 1 - (1 - 1 / (n : ℝ)) ^ n := by
  have hn : n ≠ 0 := fun h ↦ (h ▸ huniq.exists.choose).elim0
  have : NeZero n := ⟨hn⟩
  obtain ⟨i, hi0, hi⟩ := huniq
  have hiff (j : Fin n) : x j = ⨆ l, x l ↔ j = i := ⟨hi j, fun h ↦ h ▸ hi0⟩
  set A : Finset (Fin n → Fin n) := Fintype.piFinset fun _ ↦ Finset.univ.erase i
  have hpre : (fun k : Fin n → Fin n ↦ x ∘ k) ⁻¹' {y | ⨆ j, y j = ⨆ j, x j} = (↑A)ᶜ := by
    ext k
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply,
      iSup_comp_eq_iSup_iff hiff k, Set.mem_compl_iff, Finset.mem_coe, A,
      Fintype.mem_piFinset, Finset.mem_erase, Finset.mem_univ, and_true, not_forall, not_not,
      Set.mem_range]
  have hS : MeasurableSet {y : Fin n → ℝ | ⨆ j, y j = ⨆ j, x j} :=
    (measurableSet_singleton _).preimage (Measurable.iSup fun j ↦ measurable_pi_apply j)
  have hcard : (A.card : ℝ) = ((n : ℝ) - 1) ^ n := by
    simp [A, Finset.card_erase_of_mem, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hn)]
  rw [bootstrapKernel_eq_map_uniformOn, map_measureReal_apply (measurable_of_finite _) hS, hpre,
    measureReal_compl A.measurableSet, probReal_univ, measureReal_def, uniformOn_univ,
    Measure.count_apply_finset, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, hcard, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [one_sub_div hn', div_pow]

/-- **Inconsistency of the bootstrap of the maximum** (Shao–Tu, Example 3.9): if the maximum of
the sample `x : Fin n → ℝ` is attained at exactly one index, then for every normalization `b`
and every law `G` whose distribution function is continuous at `0`, the bootstrap law of
`b (X₍ₙ₎ - X*₍ₙ₎)` is at Kolmogorov distance at least `(1 - (1 - 1/n)ⁿ)/2` from `G`. -/
theorem le_kolmogorovDist_bootstrapLaw_max {n : ℕ} (x : Fin n → ℝ)
    (huniq : ∃! i, x i = ⨆ j, x j) (b : ℝ) (G : Measure ℝ) (hG : ContinuousAt (cdf G) 0) :
    (1 - (1 - 1 / (n : ℝ)) ^ n) / 2 ≤
      kolmogorovDist (bootstrapLaw n n (fun x y ↦ b * ((⨆ j, x j) - ⨆ j, y j)) x) G := by
  have hn : n ≠ 0 := fun h ↦ (h ▸ huniq.exists.choose).elim0
  have := isMarkovKernel_bootstrapKernel (E := ℝ) n n hn
  have hR := aemeasurable_bootstrapKernel n n x fun y ↦ b * ((⨆ j, x j) - ⨆ j, y j)
  have : IsProbabilityMeasure
      (bootstrapLaw n n (fun x y ↦ b * ((⨆ j, x j) - ⨆ j, y j)) x) := by
    rw [bootstrapLaw_def]
    exact (Measure.isProbabilityMeasure_map_iff hR).2 inferInstance
  refine le_trans ?_ (measureReal_singleton_div_two_le_kolmogorovDist _ _ (x := 0) hG)
  gcongr
  rw [← bootstrapKernel_iSup_eq x huniq, bootstrapLaw_def,
    map_measureReal_apply_of_aemeasurable hR (measurableSet_singleton 0)]
  refine measureReal_mono fun y hy ↦ ?_
  simp only [Set.mem_ofPred_eq] at hy
  simp [hy]

/-- At a sample with distinct values, for every `n ≥ 1`, every normalization `b` and every law `G`
whose distribution function is continuous at `0`, the bootstrap law of `b (X₍ₙ₎ - X*₍ₙ₎)` is at
Kolmogorov distance at least `(1 - e⁻¹)/2` from `G`. -/
theorem le_kolmogorovDist_bootstrapLaw_max_of_injective {n : ℕ} (hn : n ≠ 0) (x : Fin n → ℝ)
    (hx : Function.Injective x) (b : ℝ) (G : Measure ℝ) (hG : ContinuousAt (cdf G) 0) :
    (1 - Real.exp (-1)) / 2 ≤
      kolmogorovDist (bootstrapLaw n n (fun x y ↦ b * ((⨆ j, x j) - ⨆ j, y j)) x) G := by
  have : NeZero n := ⟨hn⟩
  refine le_trans ?_ (le_kolmogorovDist_bootstrapLaw_max x
    (existsUnique_eq_iSup_of_injective hx) b G hG)
  linarith [Real.one_sub_div_pow_le_exp_neg (n := n) (t := 1)
    (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)]

end TauCeti
