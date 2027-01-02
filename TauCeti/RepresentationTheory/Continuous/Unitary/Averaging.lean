/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Pettis.Basic
public import TauCeti.RepresentationTheory.Continuous.Invariants
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
public import TauCeti.RepresentationTheory.RelativeNorm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.MeasureTheory.Integral.Pettis.Reflexive
import TauCeti.RepresentationTheory.Continuous.Average

/-!
# Averages of unitary orbits

Continuous unitary orbits in a Hilbert space are Pettis integrable for finite measures,
without any separability assumption.

The orthogonal projection `e_G := π.invariants.starProjection` onto the invariants of a unitary
representation `π` of a group `G` is an average over orbits:

* over the cosets of a finite-index subgroup `H ≤ G`: `e_G x = [G : H]⁻¹ • relNorm π H x` for every
  `H`-fixed vector `x`, and hence `e_G v = [G : H]⁻¹ • relNorm π H (e_H v)` for every vector `v`.
  Applied to an open subgroup `K'` of a compact open subgroup `K`, this is
  `e_K = [K : K']⁻¹ ∑_{k ∈ K/K'} π(k) e_{K'}`;
* over a left-invariant probability measure `μ` on `G`: `e_G v = ∫ g, π g v ∂μ` for every vector
  `v` of a Hilbert space whose orbit map is `AEStronglyMeasurable`.

## Main results

* `ContRepresentation.IsUnitary.weaklyIntegrable_orbit`,
  `ContRepresentation.IsUnitary.pettisIntegrable_orbit`: a continuous unitary orbit is weakly
  integrable for a finite measure, and Pettis integrable when the space is complete.
* `ContRepresentation.IsUnitary.starProjection_invariants_eq_relNorm_of_mem_invariants_restrict`:
  on the vectors fixed by a finite-index subgroup, the orthogonal projection onto the invariants is
  the normalized relative norm.
* `ContRepresentation.IsUnitary.starProjection_invariants_eq_relNorm_starProjection`: the
  orthogonal projection onto the invariants factors through the one onto the vectors fixed by a
  finite-index subgroup, via the normalized relative norm.
* `ContRepresentation.IsUnitary.starProjection_invariants_eq_integral`: for a left-invariant
  probability measure and a vector of a Hilbert space with `AEStronglyMeasurable` orbit, the
  orthogonal projection onto the invariants is the Bochner average of the orbit.

## References

* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups*, draft of 1 May 1995, §2.1, the definition of `P_K`, p. 20.
-/

public section

open MeasureTheory TauCeti
open scoped InnerProductSpace

namespace ContRepresentation

namespace IsUnitary

section WeakIntegral

variable {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G] [TopologicalSpace G]
  [MeasurableSpace G] [OpensMeasurableSpace G] {μ : Measure G} [IsFiniteMeasure μ]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] {π : ContRepresentation 𝕜 G V} {ξ : V}

/-- Every continuous unitary orbit is weakly integrable for a finite measure. -/
theorem weaklyIntegrable_orbit (hπ : π.IsUnitary) (hc : Continuous fun g ↦ π g ξ) :
    WeaklyIntegrable 𝕜 (fun g ↦ π g ξ) μ := by
  refine .of_bound (fun f ↦ (f.continuous.comp hc).measurable.aestronglyMeasurable) ‖ξ‖ ?_
  exact .of_forall fun g ↦ (hπ.norm_map g ξ).le

/-- In a Hilbert space the weak integral of a continuous unitary orbit is represented
by a vector for every finite measure and all its restrictions. -/
theorem pettisIntegrable_orbit [CompleteSpace V] (hπ : π.IsUnitary)
    (hc : Continuous fun g ↦ π g ξ) : PettisIntegrable 𝕜 (fun g ↦ π g ξ) μ :=
  pettisIntegrable_of_surjective_inclusionInDoubleDual
    surjective_inclusionInDoubleDual_of_innerProductSpace (hπ.weaklyIntegrable_orbit hc)

end WeakIntegral

section RelativeNorm

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  {π : ContRepresentation 𝕜 G V}

/-- On a vector `x` fixed by a finite-index subgroup `H ≤ G`, the orthogonal projection onto the
invariants of a unitary representation of `G` is the normalized relative norm:
`e_G x = [G : H]⁻¹ • ∑_{q ∈ G ⧸ H} π q.out x`. -/
theorem starProjection_invariants_eq_relNorm_of_mem_invariants_restrict (hπ : π.IsUnitary)
    (H : Subgroup G) [Fintype (G ⧸ H)] [π.invariants.HasOrthogonalProjection] {x : V}
    (hx : x ∈ (π.restrict H.subtype).invariants) :
    π.invariants.starProjection x =
      (H.index : 𝕜)⁻¹ • Representation.relNorm π.toRepresentation H x := by
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hindex : (H.index : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (π.invariants.smul_mem _ (Representation.relNorm_apply_eq_self π.toRepresentation hx)) ?_
  refine (Submodule.mem_orthogonal _ _).2 fun w hw ↦ ?_
  have hw' : ⟪w, Representation.relNorm π.toRepresentation H x⟫_𝕜 = H.index • ⟪w, x⟫_𝕜 :=
    Representation.map_relNorm_of_forall_apply_eq π.toRepresentation (innerSL 𝕜 w).toLinearMap
      fun g ↦ hπ.inner_apply_of_mem_invariants hw g x
  rw [inner_sub_right, inner_smul_right, hw', nsmul_eq_mul, inv_mul_cancel_left₀ hindex, sub_self]

/-- For a unitary group representation and a finite-index subgroup `H ≤ G`, the orthogonal
projection onto `G`-invariants factors through the orthogonal projection onto `H`-invariants via
the normalized relative norm: `e_G v = [G : H]⁻¹ • ∑_{q ∈ G ⧸ H} π q.out (e_H v)`. -/
theorem starProjection_invariants_eq_relNorm_starProjection (hπ : π.IsUnitary)
    (H : Subgroup G) [Fintype (G ⧸ H)]
    [π.invariants.HasOrthogonalProjection]
    [(π.restrict H.subtype).invariants.HasOrthogonalProjection] (v : V) :
    π.invariants.starProjection v =
      (H.index : 𝕜)⁻¹ •
        Representation.relNorm π.toRepresentation H
          ((π.restrict H.subtype).invariants.starProjection v) := by
  rw [← hπ.starProjection_invariants_eq_relNorm_of_mem_invariants_restrict H
    (Submodule.starProjection_apply_mem _ v)]
  exact (DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le
    (invariants_le_invariants_restrict π H.subtype)) v).symm

end RelativeNorm

section Integral

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [MeasurableSpace G] [MeasurableMul G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V] [NormedSpace ℝ V]
  {π : ContRepresentation 𝕜 G V}

/-- For a unitary representation of a group `G` with a left-invariant probability measure `μ`,
the orthogonal projection of a vector `v` with `AEStronglyMeasurable` orbit onto `π.invariants`
is the Bochner orbit average `∫ g, π g v ∂μ`. -/
theorem starProjection_invariants_eq_integral (hπ : π.IsUnitary) (μ : Measure G)
    [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    {v : V} (hmeas : AEStronglyMeasurable (fun g ↦ π g v) μ) :
    π.invariants.starProjection v = ∫ g, π g v ∂μ := by
  have hint : Integrable (fun g ↦ π g v) μ :=
    .of_bound hmeas ‖v‖ (.of_forall fun g ↦ (hπ.norm_map g v).le)
  refine Submodule.eq_starProjection_of_mem_orthogonal (integral_apply_mem_invariants μ π v) ?_
  refine (Submodule.mem_orthogonal _ _).2 fun w hw ↦ ?_
  have hcomm : ⟪w, ∫ g, π g v ∂μ⟫_𝕜 = ∫ g, ⟪w, π g v⟫_𝕜 ∂μ :=
    ((innerSL 𝕜 w).integral_comp_comm hint).symm
  simp only [inner_sub_right, hcomm, hπ.inner_apply_of_mem_invariants hw, integral_const,
    probReal_univ, one_smul, sub_self]

end Integral

end IsUnitary

end ContRepresentation
