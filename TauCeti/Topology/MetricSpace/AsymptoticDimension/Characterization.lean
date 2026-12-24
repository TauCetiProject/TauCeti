/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.AsymptoticDimension.Basic
public import TauCeti.Topology.MetricSpace.AsymptoticDimension.Cover

/-!
# Cover characterizations of asymptotic dimension

The colour definition of `Metric.AsdimLE` allows a separate diameter bound for each colour.
Taking a common bound gives the separated families of
`Metric.asdimLE_iff_exists_separated_cover`. This lets us use the quantitative cover
constructions in `Metric.asdimLE_iff_multiplicity` and `Metric.asdimLE_iff_lebesgue` to test
asymptotic dimension without choosing colours.

## References

* G. Bell, *Asymptotic dimension*, Office Hour 11 in Clay and Margalit (eds.),
  *Office Hours with a Geometric Group Theorist* (2017), Exercise 9 (a)–(c).
* G. Bell and A. Dranishnikov, *Asymptotic dimension* (2008), §3.
-/

public section

open Set
open scoped NNReal

namespace Metric

variable {X : Type*} [PseudoMetricSpace X] {n : ℕ}

/-- Asymptotic dimension at most `n` is equivalent to having a cover at every scale `r`
by `n + 1` families with a common diameter bound, with distinct members of each family
more than `r` apart. -/
theorem asdimLE_iff_exists_separated_cover :
    AsdimLE X n ↔ ∀ r : ℝ≥0, ∃ (D : ℝ≥0) (𝒰 : Fin (n + 1) → Set (Set X)),
      (⋃ i, ⋃₀ 𝒰 i) = univ ∧
      (∀ i, ∀ U ∈ 𝒰 i, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D) ∧
      ∀ i, (𝒰 i).Pairwise fun U V ↦ ∀ x ∈ U, ∀ y ∈ V, (r : ℝ) < dist x y := by
  rw [asdimLE_iff]
  refine forall_congr' fun r ↦ ⟨?_, ?_⟩
  · rintro ⟨s, hs, h⟩
    choose D 𝒰 hsub hdiam hsep using fun i ↦ hasDimZeroAtScale_iff.mp (h i)
    obtain ⟨C, hC⟩ := (finite_range D).bddAbove
    refine ⟨C, 𝒰, univ_subset_iff.mp (hs ▸ iUnion_mono hsub), ?_, hsep⟩
    exact fun i U hU x hx y hy ↦
      (hdiam i U hU x hx y hy).trans (NNReal.coe_le_coe.mpr (hC (mem_range_self i)))
  · rintro ⟨D, 𝒰, hcov, hdiam, hsep⟩
    exact ⟨fun i ↦ ⋃₀ 𝒰 i, hcov, fun i ↦
      hasDimZeroAtScale_iff.mpr ⟨D, 𝒰 i, Subset.rfl, hdiam i, hsep i⟩⟩

/-- A space has asymptotic dimension at most `n` iff at each scale `r` it has a uniformly
bounded cover in which every closed ball of radius `r` meets at most `n + 1` members. -/
theorem asdimLE_iff_multiplicity :
    AsdimLE X n ↔ ∀ r : ℝ≥0, ∃ (D : ℝ≥0) (𝒰 : Set (Set X)), ⋃₀ 𝒰 = univ ∧
      (∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D) ∧
      ∀ x : X, {U ∈ 𝒰 | (U ∩ closedBall x r).Nonempty}.encard ≤ n + 1 := by
  rw [asdimLE_iff_exists_separated_cover]
  constructor
  · intro h r
    obtain ⟨D, 𝒰, hcov, hdiam, hsep⟩ := h (r + r)
    refine ⟨D, ⋃ i, 𝒰 i, (sUnion_iUnion 𝒰).trans hcov, ?_, ?_⟩
    · intro U hU
      obtain ⟨i, hi⟩ := mem_iUnion.mp hU
      exact hdiam i U hi
    · simp only [NNReal.coe_add] at hsep
      simpa using encard_nonempty_inter_closedBall_le_of_pairwise_lt_dist (r := r) hsep
  · intro h r
    have h' := (exists_cover_encard_nonempty_inter_le_iff_exists_closedBall_subset_cover
      (X := X) (m := n + 1)).mp (by simpa using h)
    obtain ⟨D, 𝒰, hdiam, hm, hball⟩ := h' ((n + 1 : ℕ) * r)
    obtain ⟨𝒱, hcov, href, hsep⟩ :=
      exists_separated_refinement_of_closedBall_subset (r := r) hm (by simpa using hball)
    refine ⟨D, 𝒱, hcov, ?_, hsep⟩
    intro i V hV x hx y hy
    obtain ⟨U, hU, hsub⟩ := href i V hV
    exact hdiam U hU x (hsub hx) y (hsub hy)

/-- A space has asymptotic dimension at most `n` iff it has uniformly bounded covers of
point multiplicity at most `n + 1` with arbitrarily large Lebesgue numbers, measured
using closed balls. -/
theorem asdimLE_iff_lebesgue :
    AsdimLE X n ↔ ∀ L : ℝ≥0, ∃ (D : ℝ≥0) (𝒰 : Set (Set X)),
      (∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D) ∧
      (∀ x : X, {U ∈ 𝒰 | x ∈ U}.encard ≤ n + 1) ∧
      ∀ x : X, ∃ U ∈ 𝒰, closedBall x L ⊆ U := by
  rw [asdimLE_iff_multiplicity]
  simpa using exists_cover_encard_nonempty_inter_le_iff_exists_closedBall_subset_cover
    (X := X) (m := n + 1)

end Metric
