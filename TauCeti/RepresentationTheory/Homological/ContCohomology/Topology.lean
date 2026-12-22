/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Separation of the pointwise topology on first cohomology

For compact Hausdorff coefficients, the coboundaries form a closed subgroup of the pointwise
cochains: they are the image of the continuous map sending a coefficient to its coboundary.
Consequently the pointwise quotient topology on `H1` is Hausdorff. In particular, when `H1` is
finite it is discrete. This applies to the finite local cohomology groups used in restricted
products in arithmetic duality.

This does not assert discreteness for infinite `H1`. The explicitly discrete carrier
`DiscreteH1` remains the one used for comparison with canonical continuous cohomology.
-/

public section

namespace TauCeti.ContCohomology

/-- With compact Hausdorff coefficients, the coboundaries are closed in the pointwise topology
on the cochains. -/
theorem isClosed_B1 (G M : Type*) [AddCommGroup M] [DistribSMul G M]
    [TopologicalSpace M] [ContinuousSub M] [ContinuousConstSMul G M]
    [CompactSpace M] [T2Space M] : IsClosed (B1 G M : Set (G → M)) := by
  rw [← range_d0, AddMonoidHom.coe_range]
  have h : Continuous (d0 G M) := by
    apply continuous_pi
    intro g
    simp only [d0_apply]
    fun_prop
  exact (isCompact_range h).isClosed

/-- The pointwise quotient topology on first cohomology is `T₁` for compact Hausdorff
coefficients. As a topological additive group it is therefore also Hausdorff. -/
instance t1Space_H1 (G : Type*) [Monoid G] [TopologicalSpace G]
    (M : Type*) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M] [CompactSpace M] [T2Space M] :
    T1Space (H1 G M) := by
  have : IsClosed ((B1 G M).addSubgroupOf (Z1 G M) : Set (Z1 G M)) :=
    (isClosed_B1 G M).preimage continuous_subtypeVal
  exact QuotientAddGroup.t1Space_iff.mpr this

end TauCeti.ContCohomology
