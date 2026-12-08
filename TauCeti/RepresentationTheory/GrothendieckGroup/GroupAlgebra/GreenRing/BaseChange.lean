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
  have h : (repRingToGroupAlgebraK0 K G).comp (repRingBaseChange K) =
      (groupAlgebraBaseChangeK0 K).comp (repRingToGroupAlgebraK0 k G) := by
    apply SplitK0.ringHom_ext
    intro V
    simp only [RingHom.comp_apply, repRingBaseChange_of, repRingToGroupAlgebraK0_apply,
      ExactK0.fromSplit_of, groupAlgebraBaseChangeK0_fdRepK0RingEquiv, baseChangeK0_of]
  exact DFunLike.congr_fun h x

end TauCeti
