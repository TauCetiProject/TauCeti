/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The distinguished element of an Arthur parameter

For a homomorphism `ψ` on the product of the Langlands group and the Arthur factor,
`s_ψ = ψ(1, -1)` is the square of the image of the Weyl representative. It belongs to
the centre of the centralizer in the dual group. We allow any subgroup `H` of the
target in place of the dual group and isolate the exact condition on `H`. For a
parameter over the Weil group, the projection kills the Arthur factor, so this
condition holds for the kernel of the projection.

## References

* J. Arthur, *The Endoscopic Classification of Representations*, §1.2.
-/

public section

open scoped MatrixGroups

namespace MonoidHom

variable {L R G : Type*} [Monoid L] [CommRing R]

section Monoid

variable [Monoid G] (ψ : L × SL(2, R) →* G)

/-- The distinguished element of an Arthur parameter, obtained from the negative
identity in the second factor. -/
def arthurElement : G := ψ (1, -1)

/-- The distinguished element has order dividing two. -/
@[simp]
theorem arthurElement_sq : ψ.arthurElement ^ 2 = 1 := by
  rw [arthurElement, pow_two, ← map_mul, Prod.mk_mul_mk, neg_mul_neg, one_mul, one_mul]
  exact map_one ψ

/-- The Weyl representative reversing the two Arthur weights maps to a square root
of the distinguished element. -/
theorem map_modularGroup_S_sq :
    ψ (1, (ModularGroup.S : SL(2, R))) ^ 2 = ψ.arthurElement := by
  have h := congrArg (Matrix.SpecialLinearGroup.map (Int.castRingHom R)) ModularGroup.S_mul_S_eq
  rw [map_mul] at h
  rw [pow_two, ← map_mul, Prod.mk_mul_mk, one_mul, h, Matrix.SpecialLinearGroup.coe_int_neg]
  exact congrArg (fun x : SL(2, R) ↦ ψ (1, -x))
    (map_one (Matrix.SpecialLinearGroup.map (Int.castRingHom R)))

end Monoid

variable [Group G] (ψ : L × SL(2, R) →* G)

/-- The distinguished element commutes with the entire parameter image. -/
theorem arthurElement_mem_centralizer :
    ψ.arthurElement ∈ Subgroup.centralizer (Set.range ψ) := by
  rw [Subgroup.mem_centralizer_iff]
  rintro _ ⟨⟨x, s⟩, rfl⟩
  rw [arthurElement, ← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk,
    mul_neg, neg_mul, mul_one, one_mul, mul_one, one_mul]

/-- The distinguished element lies in the centre of the centralizer in `H` exactly
when it lies in `H`. The subtype map views this centre in the ambient target. -/
theorem arthurElement_mem_map_center_iff (H : Subgroup G) :
    let C := Subgroup.centralizer (Set.range ψ) ⊓ H
    ψ.arthurElement ∈ (Subgroup.center C).map C.subtype ↔ ψ.arthurElement ∈ H := by
  constructor
  · rintro ⟨z, _, hz⟩
    rw [← hz]
    exact z.property.2
  · intro h
    refine ⟨⟨_, ψ.arthurElement_mem_centralizer, h⟩, Subgroup.mem_center_iff.mpr ?_, rfl⟩
    intro z
    exact Subtype.ext ((Subgroup.mem_centralizer_iff.mp z.property.1) _ ⟨(1, -1), rfl⟩).symm

end MonoidHom
