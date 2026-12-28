/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Defect.Basic
public import TauCeti.RepresentationTheory.GroupAlgebra.DefectGroup.Principal

/-!
# The defect of the principal block

In characteristic `p`, the defect groups of a central element of `R[G]` of nonzero augmentation are
the Sylow `p`-subgroups of `G` (`TauCeti.isDefectGroup_iff_sylow_of_augmentation_ne_zero`), so its
defect is the exponent `a` of `|G|_p = p ^ a`. This applies to the principal block idempotent of
`k[G]`.

## Main results

* `TauCeti.blockDefect_eq_of_augmentation_ne_zero`: a central element of nonzero augmentation has
  full defect.
* `TauCeti.blockDefect_principalBlockIdempotent`: the principal block has full defect.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Corollary 12.4.7, p. 242.
-/

public section

namespace TauCeti

open MonoidAlgebra

variable {G : Type*} [Group G] [Finite G] {p : ℕ}

/-- **Nonzero augmentation forces full defect.** In characteristic `p`, a central element of `R[G]`
with nonzero augmentation has defect `a`, where `|G|_p = p ^ a`. -/
theorem blockDefect_eq_of_augmentation_ne_zero {R : Type*} [CommSemiring R] [CharP R p]
    {e : MonoidAlgebra R G} (he : e ∈ Subalgebra.center R (MonoidAlgebra R G))
    (hε : augmentation R G e ≠ 0) : blockDefect p e = (Nat.card G).factorization p := by
  by_cases hp : p.Prime
  swap
  · rw [blockDefect_of_not_prime hp, Nat.factorization_eq_zero_of_not_prime _ hp]
  have := Fact.mk hp
  exact blockDefect_eq_of_forall_brauerProjection_ne_zero fun S ↦
    brauerProjection_ne_zero_of_augmentation_ne_zero S.isPGroup (center_le_conjInvariants _ he) hε

/-- **The principal block has full defect**: over a field of characteristic `p` its defect is the
exponent `a` of `|G|_p = p ^ a` (Webb, Corollary 12.4.7, p. 242). -/
@[simp]
theorem blockDefect_principalBlockIdempotent {k : Type*} [Field k] [CharP k p] :
    blockDefect p (principalBlockIdempotent k G : MonoidAlgebra k G) =
      (Nat.card G).factorization p :=
  blockDefect_eq_of_augmentation_ne_zero (principalBlockIdempotent k G).property
    (by rw [augmentation_principalBlockIdempotent]; exact one_ne_zero)

end TauCeti
