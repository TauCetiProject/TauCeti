/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homeomorph.Quotient
public import TauCeti.Data.Setoid.Basic

/-!
# Resolving the relation of a topological quotient

In a presentation of a small v-stack, the two projections of the relation give a map
`p : |R| → |X| × |X|`. The diamond atlas gives a surjection `q : |R̃| → |R|`
on points. We work with these maps on points, assuming surjectivity there.

`Function.Surjective.relationQuotientHomeomorph` compares the quotients for
`p ∘ q` and `p` over the same space `|X|`. The setoids use equivalence closure
so that the result applies even when the image is not already an equivalence
relation. For an equivalence relation, `Setoid.eqvGen_of_setoid` removes this
closure.
-/

public section

namespace Function

variable {X : Type*} {R D : Sort*}

namespace Surjective

variable {q : D → R} (hq : Surjective q) (p : R → X × X)

variable [TopologicalSpace X]

/-- The comparison of quotient spaces induced by the identity on the space of objects. -/
def relationQuotientHomeomorph :
    Quotient (relationSetoid (p ∘ q)) ≃ₜ Quotient (relationSetoid p) :=
  Homeomorph.Quotient.congrRight fun x y => by rw [hq.relationSetoid_comp p]

/-- The comparison commutes with the quotient projection. -/
@[simp] theorem relationQuotientHomeomorph_apply_mk (x : X) :
    hq.relationQuotientHomeomorph p (Quotient.mk _ x) = Quotient.mk _ x :=
  Homeomorph.Quotient.congrRight_mk _ x

/-- The inverse comparison also commutes with the quotient projection. -/
@[simp] theorem relationQuotientHomeomorph_symm_apply_mk (x : X) :
    (hq.relationQuotientHomeomorph p).symm (Quotient.mk _ x) = Quotient.mk _ x := by
  rw [← hq.relationQuotientHomeomorph_apply_mk p x, Homeomorph.symm_apply_apply]

end Surjective
end Function
