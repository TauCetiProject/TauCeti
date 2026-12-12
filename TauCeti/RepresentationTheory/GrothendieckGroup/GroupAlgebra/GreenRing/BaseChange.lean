/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.GreenRing
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.BaseChange
public import TauCeti.RepresentationTheory.RepresentationRing.BaseChange

/-!
# Scalar extension and the Green-ring comparison

For a finite monoid, the comparison from the Green ring to the exact Grothendieck ring of
the monoid algebra commutes with extending the coefficient field. Both routes send the split
class of `V` to the exact module class of its scalar extension. The result holds in every
characteristic, without assuming that the representation category is semisimple.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Springer GTM 42 (1977),
  Part III, §14.1 and §15.5.
-/

public section

namespace TauCeti

universe u

variable {k : Type u} (K : Type u) [Field k] [Field K] [Algebra k K]
  {G : Type u} [Monoid G] [Finite G]

/-- Passing from the Green ring to exact module classes commutes with scalar extension. -/
theorem repRingToGroupAlgebraK0_repRingBaseChange (x : repRing k G) :
    repRingToGroupAlgebraK0 K G (repRingBaseChange K x) =
      groupAlgebraBaseChangeK0 K (repRingToGroupAlgebraK0 k G x) := by
  have hmap : (baseChangeK0 (k := k) (G := G) K).toAddMonoidHom =
      ExactK0.map (baseChangeFDRep (k := k) (G := G) K)
        (isConflationExact_baseChangeFDRep (k := k) (G := G) K) := by
    apply ExactK0.map_unique
    intro V
    change baseChangeK0 (k := k) (G := G) K (ExactK0.of V) = _
    rw [baseChangeK0_of, baseChangeFDRep_obj]
  have hsplit : repRingBaseChange K x =
      SplitK0.map (baseChangeFDRep (k := k) (G := G) K) x := by
    have hsplitMap : (repRingBaseChange K).toAddMonoidHom =
        SplitK0.map (baseChangeFDRep (k := k) (G := G) K) := by
      apply SplitK0.hom_ext
      intro V
      change repRingBaseChange K (SplitK0.of V) = _
      rw [repRingBaseChange_of, SplitK0.map_of, baseChangeFDRep_obj]
    exact DFunLike.congr_fun hsplitMap x
  rw [repRingToGroupAlgebraK0_apply, repRingToGroupAlgebraK0_apply,
    groupAlgebraBaseChangeK0_fdRepK0RingEquiv]
  apply congrArg (fdRepK0RingEquiv K G)
  rw [hsplit]
  have hnat := DFunLike.congr_fun
    (ExactK0.map_comp_fromSplit (baseChangeFDRep (k := k) (G := G) K)
      (isConflationExact_baseChangeFDRep (k := k) (G := G) K)) x
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply] at hnat
  exact hnat.symm.trans (DFunLike.congr_fun hmap _).symm

end TauCeti
