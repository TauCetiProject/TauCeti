/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# The distinguished element of an Arthur parameter

For a homomorphism `ψ` on the product of the Langlands group and the Arthur factor,
`s_ψ = ψ(1, -1)` is the square of the image of the Weyl representative. It belongs to
the centre of the centralizer in the dual group. We allow any submonoid `H` of the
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

/-- Evaluation formula for the distinguished element. -/
theorem arthurElement_def : ψ.arthurElement = ψ (1, -1) := by rfl

/-- The distinguished element has order dividing two. -/
@[simp]
theorem arthurElement_sq : ψ.arthurElement ^ 2 = 1 := by
  let f := ψ.comp (MonoidHom.inr L SL(2, R))
  change f (-1) ^ 2 = 1
  rw [← map_pow, neg_one_sq, map_one]

/-- The Weyl representative reversing the two Arthur weights maps to a square root
of the distinguished element. -/
theorem map_modularGroup_S_sq :
    ψ (1, (ModularGroup.S : SL(2, R))) ^ 2 = ψ.arthurElement := by
  have h := congrArg (Matrix.SpecialLinearGroup.map (Int.castRingHom R)) ModularGroup.S_mul_S_eq
  rw [map_mul, Matrix.SpecialLinearGroup.map_neg_one] at h
  let f := ψ.comp (MonoidHom.inr L SL(2, R))
  change f (ModularGroup.S : SL(2, R)) ^ 2 = f (-1)
  rw [pow_two, ← map_mul, h]

/-- The distinguished element commutes with the entire parameter image. -/
@[simp]
theorem arthurElement_mem_centralizer :
    ψ.arthurElement ∈ Submonoid.centralizer (Set.range ψ) := by
  rw [Submonoid.mem_centralizer_iff]
  rintro _ ⟨⟨x, s⟩, rfl⟩
  have h : Commute (x, s) (1, -1) :=
    Commute.prod (Commute.one_right x) (Commute.neg_one_right s)
  exact (h.map ψ).eq

/-- The distinguished element lies in the centre of the centralizer in `H` exactly
when it lies in `H`. The subtype map views this centre in the ambient target. -/
@[simp]
theorem arthurElement_mem_map_center_iff (H : Submonoid G) :
    let C := Submonoid.centralizer (Set.range ψ) ⊓ H
    ψ.arthurElement ∈ (Submonoid.center C).map C.subtype ↔ ψ.arthurElement ∈ H := by
  constructor
  · rintro ⟨z, _, hz⟩
    rw [← hz]
    exact z.property.2
  · intro h
    refine ⟨⟨_, ψ.arthurElement_mem_centralizer, h⟩, Submonoid.mem_center_iff.mpr ?_, rfl⟩
    intro z
    have hψ : ψ.arthurElement ∈ Set.range ψ := ⟨(1, -1), rfl⟩
    exact Subtype.ext (Set.subset_centralizer_centralizer hψ z z.property.1)

end Monoid

/-- Subgroup form of the centre criterion, in particular for the kernel of the
projection to the Weil group. -/
@[simp]
theorem arthurElement_mem_map_subgroup_center_iff [Group G] (ψ : L × SL(2, R) →* G)
    (H : Subgroup G) :
    let C := Subgroup.centralizer (Set.range ψ) ⊓ H
    ψ.arthurElement ∈ (Subgroup.center C).map C.subtype ↔ ψ.arthurElement ∈ H :=
  ψ.arthurElement_mem_map_center_iff H.toSubmonoid

end MonoidHom
