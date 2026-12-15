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

/-!
# The bootstrap of the sample maximum

A resample of size `m ≥ 1` has the same maximum as the sample exactly when it includes a
maximizing index. For a unique maximum this happens with probability `1 - (1 - 1/n)ᵐ`
(`TauCeti.bootstrapKernel_iSup_eq`). Ties can only increase this probability.

For `m = n` the bound tends to `1 - e⁻¹` (see `TauCeti.Analysis.SpecificLimits.OneSubOneDivPow`).
The bootstrap law of `b (X₍ₙ₎ - X*₍ₙ₎)` therefore has an atom of mass at least `1 - (1 - 1/n)ⁿ`
at zero. By the jump bound its Kolmogorov distance from every law whose distribution function
is continuous at zero is at least `(1 - (1 - 1/n)ⁿ)/2 ≥ (1 - e⁻¹)/2`.

## Main results

* `TauCeti.bootstrapKernel_iSup_eq` gives the exact atom for a unique maximum.
* `TauCeti.le_bootstrapKernel_iSup` bounds the atom even in the presence of ties.
* `TauCeti.le_kolmogorovDist_bootstrapLaw_max` gives the finite-sample inconsistency bound.
* `TauCeti.le_kolmogorovDist_bootstrapLaw_max_uniform` gives the bound uniform in `n`.

## References

* J. Shao, D. Tu, *The Jackknife and Bootstrap*, Springer, 1995, (3.79) and Example 3.9, p. 123.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Problem 23.3,
  p. 340.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace TauCeti

/-- The probability of retaining the sample maximum is one minus the probability that
every draw comes from the indices at which the maximum is missed. -/
theorem bootstrapKernel_iSup_eq_one_sub_pow {n m : ℕ} [NeZero n] [NeZero m] (x : Fin n → ℝ) :
    (bootstrapKernel n m x).real {y | ⨆ j, y j = ⨆ j, x j} =
      1 - (((Finset.univ.filter fun i ↦ x i ≠ ⨆ j, x j).card : ℝ) / n) ^ m := by
  set s := Finset.univ.filter fun i ↦ x i ≠ ⨆ j, x j
  set A : Finset (Fin m → Fin n) := Fintype.piFinset fun _ ↦ s
  have hpre : (fun k : Fin m → Fin n ↦ x ∘ k) ⁻¹' {y | ⨆ j, y j = ⨆ j, x j} = (↑A)ᶜ := by
    ext k
    simp [iSup_comp_eq_iSup_iff, A, s]
  have hS : MeasurableSet {y : Fin m → ℝ | ⨆ j, y j = ⨆ j, x j} :=
    (measurableSet_singleton _).preimage (Measurable.iSup fun j ↦ measurable_pi_apply j)
  rw [bootstrapKernel_eq_map_uniformOn, map_measureReal_apply (measurable_of_finite _) hS,
    hpre, measureReal_compl A.measurableSet, probReal_univ, Finset.uniformOn_univ_real_finset A]
  simp [A, div_pow]

/-- **The bootstrap atom of the maximum** (Shao–Tu, (3.79)). For a unique maximum, the
resample maximum equals it with probability one minus the probability of missing its index. -/
theorem bootstrapKernel_iSup_eq {n m : ℕ} [NeZero m] (x : Fin n → ℝ)
    (huniq : ∃! i, x i = ⨆ j, x j) :
    (bootstrapKernel n m x).real {y | ⨆ j, y j = ⨆ j, x j} = 1 - (1 - 1 / (n : ℝ)) ^ m := by
  obtain ⟨i, hi0, hi⟩ := huniq
  have : NeZero n := ⟨i.pos.ne'⟩
  have hiff (j : Fin n) : x j = ⨆ l, x l ↔ j = i := ⟨hi j, fun h ↦ h ▸ hi0⟩
  have hs : (Finset.univ.filter fun j ↦ x j ≠ ⨆ l, x l) = Finset.univ.erase i := by
    ext j
    simp [Ne, hiff]
  rw [bootstrapKernel_iSup_eq_one_sub_pow, hs,
    one_sub_div (show (n : ℝ) ≠ 0 from Nat.cast_ne_zero.2 i.pos.ne')]
  simp [Finset.card_erase_of_mem, Nat.cast_sub i.pos]

/-- Drawing any fixed maximizing index suffices to attain the sample maximum, even with ties. -/
theorem le_bootstrapKernel_iSup {n m : ℕ} [NeZero n] [NeZero m] (x : Fin n → ℝ) :
    1 - (1 - 1 / (n : ℝ)) ^ m ≤ (bootstrapKernel n m x).real {y | ⨆ j, y j = ⨆ j, x j} := by
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := x)
  have hs : (Finset.univ.filter fun j ↦ x j ≠ ⨆ l, x l) ⊆ Finset.univ.erase i := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_filter.mp hj).2 (h ▸ hi), Finset.mem_univ _⟩
  rw [bootstrapKernel_iSup_eq_one_sub_pow,
    one_sub_div (show (n : ℝ) ≠ 0 from Nat.cast_ne_zero.2 i.pos.ne')]
  have hc : ((Finset.univ.erase i).card : ℝ) = n - 1 := by
    simp [Finset.card_erase_of_mem, Nat.cast_sub i.pos]
  rw [← hc]
  gcongr

/-- **Inconsistency of the bootstrap of the maximum** (Shao–Tu, Example 3.9). For any
nonempty sample and normalization `b`, the bootstrap law of `b (X₍ₙ₎ - X*₍ₙ₎)` is at distance
at least `(1 - (1 - 1/n)ⁿ)/2` from any law whose distribution function is continuous at zero. -/
theorem le_kolmogorovDist_bootstrapLaw_max {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    (b : ℝ) (G : Measure ℝ) (hG : ContinuousAt (cdf G) 0) :
    (1 - (1 - 1 / (n : ℝ)) ^ n) / 2 ≤
      kolmogorovDist (bootstrapLaw n n (fun x y ↦ b * ((⨆ j, x j) - ⨆ j, y j)) x) G := by
  have hR := aemeasurable_bootstrapKernel n n x fun y ↦ b * ((⨆ j, x j) - ⨆ j, y j)
  refine le_trans ?_ (measureReal_singleton_div_two_le_kolmogorovDist _ _ (x := 0) hG)
  gcongr
  refine (le_bootstrapKernel_iSup (m := n) x).trans ?_
  rw [bootstrapLaw_def, map_measureReal_apply_of_aemeasurable hR (measurableSet_singleton 0)]
  refine measureReal_mono fun y hy ↦ ?_
  simp only [Set.mem_ofPred_eq] at hy
  simp [hy]

/-- The distance bound `(1 - e⁻¹)/2` holds uniformly over all nonempty samples. -/
theorem le_kolmogorovDist_bootstrapLaw_max_uniform {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    (b : ℝ) (G : Measure ℝ) (hG : ContinuousAt (cdf G) 0) :
    (1 - Real.exp (-1)) / 2 ≤
      kolmogorovDist (bootstrapLaw n n (fun x y ↦ b * ((⨆ j, x j) - ⨆ j, y j)) x) G := by
  refine le_trans ?_ (le_kolmogorovDist_bootstrapLaw_max x b G hG)
  linarith [Real.one_sub_div_pow_le_exp_neg (n := n) (t := 1)
    (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n))]

end TauCeti
