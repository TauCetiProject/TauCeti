/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupAction.Convergence.GeometricallyFinite
public import TauCeti.Topology.Algebra.GroupAction.Parabolic
public import TauCeti.Topology.Compactification.OnePoint.Action
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# Properly discontinuous actions and the point at infinity

Let a group `G` act on a space `X`, and on its one-point compactification with the point `∞` fixed.
If `G` is infinite, `∞` is a parabolic point exactly when `G` acts properly discontinuously on `X`,
and it is a bounded parabolic point exactly when moreover the orbit space of `X` is compact. For
example, `∞` is a bounded parabolic point for the translations of `ℝ` by integers.

The whole group fixes `∞`. So the action on the compactification is not geometrically finite if the
action on `X` is properly discontinuous.

## Main declarations

* `TauCeti.isParabolicPoint_infty_iff`, `TauCeti.isBoundedParabolicPoint_infty_iff`: when the point
  at infinity is parabolic or bounded parabolic.
* `TauCeti.not_isGeometricallyFiniteAction_onePoint`: the extension of a properly
  discontinuous action on `X` to `OnePoint X` is not geometrically finite.

## References

* B. H. Bowditch, *Relatively hyperbolic groups*, Internat. J. Algebra Comput. 22 (2012), 1250016,
  §6.
-/

public section

open Function MulAction Set Topology
open scoped OnePoint

namespace TauCeti

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]

/-- The point at infinity is parabolic exactly when the group is infinite and acts properly
discontinuously on `X`. -/
theorem isParabolicPoint_infty_iff :
    IsParabolicPoint G (∞ : OnePoint X) ↔ Infinite G ∧ ProperlyDiscontinuousSMul G X := by
  have hstab : (stabilizer G (∞ : OnePoint X) : Set G) = univ := by
    rw [OnePoint.stabilizer_infty, Subgroup.coe_top]
  rw [isParabolicPoint_def, hstab, infinite_univ_iff]
  let e := OnePoint.homeomorphOfStabilizerInfty G X
  refine and_congr_right fun _ ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · exact (OnePoint.toOfStabilizerInfty G X).properlyDiscontinuousSMul
      (fun g h hgh ↦ congrArg Subtype.val hgh) (by simpa using e.continuous)
  · exact (OnePoint.ofOfStabilizerInfty G X).properlyDiscontinuousSMul Subtype.val_injective
      (by simpa using e.symm.continuous)

/-- The point at infinity is bounded parabolic exactly when the group is infinite and acts properly
discontinuously on `X`, with compact orbit space. -/
theorem isBoundedParabolicPoint_infty_iff :
    IsBoundedParabolicPoint G (∞ : OnePoint X) ↔
      Infinite G ∧ ProperlyDiscontinuousSMul G X ∧ CompactSpace (orbitRel.Quotient G X) := by
  rw [isBoundedParabolicPoint_def, isParabolicPoint_infty_iff, and_assoc]
  let e := OnePoint.homeomorphOfStabilizerInfty G X
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · exact (OnePoint.ofOfStabilizerInfty G X).compactSpace_orbitRelQuotient
      (by simpa using e.symm.continuous) (by simpa using e.symm.surjective)
  · exact (OnePoint.toOfStabilizerInfty G X).compactSpace_orbitRelQuotient
      (by simpa using e.continuous) (by simpa using e.surjective)

/-- The action on `OnePoint X` that extends a properly discontinuous action on `X` is not
geometrically finite. -/
theorem not_isGeometricallyFiniteAction_onePoint [ProperlyDiscontinuousSMul G X] :
    ¬ IsGeometricallyFiniteAction G (OnePoint X) := fun h ↦
  h.stabilizer_ne_top (isParabolicPoint_infty_iff.2 ⟨h.infinite, ‹_›⟩)
    (OnePoint.stabilizer_infty G X)

end TauCeti
