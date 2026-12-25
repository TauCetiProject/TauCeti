/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupAction.Parabolic
public import TauCeti.Topology.Compactification.OnePoint.Action
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# Properly discontinuous actions and the point at infinity

Let a group `G` act on a space `X`, and on its one-point compactification with the point `∞` fixed.
If `G` is infinite, `∞` is a parabolic point exactly when `G` acts properly discontinuously on `X`,
and it is a bounded parabolic point exactly when moreover the orbit space of `X` is compact. For
example, `∞` is a bounded parabolic point for the translations of `ℝ` by integers.

## Main declarations

* `TauCeti.isParabolicPoint_infty_iff`, `TauCeti.isBoundedParabolicPoint_infty_iff`: when the point
  at infinity is parabolic or bounded parabolic.

## References

* B. H. Bowditch, *Relatively hyperbolic groups*, Internat. J. Algebra Comput. 22 (2012), 1250016,
  §6.
-/

public section

open Function MulAction Set Topology
open scoped OnePoint

namespace TauCeti

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]

/-- The homeomorphism `OnePoint.homeomorphNeInfty`, with values in the invariant subset on which the
stabilizer of the point at infinity acts. -/
private noncomputable def homeomorphOfStabilizerInfty :
    X ≃ₜ SubMulAction.ofStabilizer G (∞ : OnePoint X) :=
  (OnePoint.homeomorphNeInfty X).trans <|
    (Homeomorph.refl _).subtype fun _ ↦ by simp [SubMulAction.mem_ofStabilizer_iff]

/-- The homeomorphism of `X` with the complement of the point at infinity, as an equivariant map. -/
private noncomputable def toOfStabilizerInfty :
    MulActionHom (fun g : G ↦ (⟨g, OnePoint.smul_infty g⟩ : stabilizer G (∞ : OnePoint X))) X
      (SubMulAction.ofStabilizer G (∞ : OnePoint X)) where
  toFun := homeomorphOfStabilizerInfty
  map_smul' g x := Subtype.ext <| by
    simp [homeomorphOfStabilizerInfty, Subgroup.smul_def]

/-- The inverse of `toOfStabilizerInfty`. -/
private noncomputable def ofOfStabilizerInfty :
    MulActionHom (Subtype.val : stabilizer G (∞ : OnePoint X) → G)
      (SubMulAction.ofStabilizer G (∞ : OnePoint X)) X :=
  toOfStabilizerInfty.inverse' homeomorphOfStabilizerInfty.symm (fun _ ↦ rfl)
    homeomorphOfStabilizerInfty.left_inv homeomorphOfStabilizerInfty.right_inv

/-- The point at infinity is parabolic exactly when the group is infinite and acts properly
discontinuously on `X`. -/
theorem isParabolicPoint_infty_iff :
    IsParabolicPoint G (∞ : OnePoint X) ↔ Infinite G ∧ ProperlyDiscontinuousSMul G X := by
  have hstab : (stabilizer G (∞ : OnePoint X) : Set G) = univ :=
    eq_univ_of_forall OnePoint.smul_infty
  rw [isParabolicPoint_def, hstab, infinite_univ_iff]
  refine and_congr_right fun _ ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · exact (toOfStabilizerInfty (G := G) (X := X)).properlyDiscontinuousSMul
      (fun g h hgh ↦ congrArg Subtype.val hgh) homeomorphOfStabilizerInfty.continuous
  · exact (ofOfStabilizerInfty (G := G) (X := X)).properlyDiscontinuousSMul Subtype.val_injective
      homeomorphOfStabilizerInfty.symm.continuous

/-- The point at infinity is bounded parabolic exactly when the group is infinite and acts properly
discontinuously on `X`, with compact orbit space. -/
theorem isBoundedParabolicPoint_infty_iff :
    IsBoundedParabolicPoint G (∞ : OnePoint X) ↔
      Infinite G ∧ ProperlyDiscontinuousSMul G X ∧ CompactSpace (orbitRel.Quotient G X) := by
  rw [isBoundedParabolicPoint_def, isParabolicPoint_infty_iff, and_assoc]
  let e : X ≃ₜ SubMulAction.ofStabilizer G (∞ : OnePoint X) := homeomorphOfStabilizerInfty
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun _ ↦ ofOfStabilizerInfty.compactSpace_orbitRelQuotient e.symm.continuous e.symm.surjective,
      fun _ ↦ toOfStabilizerInfty.compactSpace_orbitRelQuotient e.continuous e.surjective⟩

end TauCeti
