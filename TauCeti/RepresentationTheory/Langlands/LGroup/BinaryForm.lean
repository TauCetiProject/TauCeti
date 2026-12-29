/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Coordinate
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.Basic
public import TauCeti.RepresentationTheory.Langlands.LGroup.Algebraic
import TauCeti.Algebra.AlgebraicGroup.Representation.Coordinate.Points
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.Character

/-!
# Binary forms as homomorphisms to the L-group of `GLₙ`

The representation of `SL₂` on the binary forms of degree `d` is a homomorphism `SL₂ → GL_{d+1}` of
affine groups, so it defines an algebraic homomorphism from `SL₂(k)` to the L-group of `GL_{d+1}`.
If `k` is a field of characteristic zero this is the irreducible representation of dimension
`d + 1`.

## Main definitions

* `TauCeti.Langlands.LGroup.binaryFormsHom`: the homomorphism from `SL₂(k)` to the L-group.

## Main results

* `TauCeti.Langlands.LGroup.pointsMulEquiv_left_binaryFormsHom_diag2nUnit`: the value at
  `diag(u, u⁻¹)` is the diagonal matrix with entries `u ^ (d - 2 * i)`.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace TauCeti.Langlands.LGroup

universe u v

attribute [local instance] SpecialLinear.polynomialComodule

variable {k : Type u} [CommRing k] {W : Type v} [Group W] {d : ℕ}
  {σ : W →* Aut (GeneralLinear.coordinateHopfAlgebra k (d + 1))}

variable (σ) in
/-- The homomorphism from `SL₂(k)` to the L-group of `GL_{d+1}` given by the binary forms of degree
`d`. -/
def binaryFormsHom : SL(2, k) →* LGroup σ k :=
  algebraicHom σ (CommHopfAlgCat.ofHom
    (Comodule.coordinateBialgHom (SpecialLinear.binaryFormsMonomialBasis k d)))

/-- The value at `s` of the homomorphism given by the binary forms, in terms of the coordinate map of
the representation. -/
theorem binaryFormsHom_apply (s : SL(2, k)) : binaryFormsHom σ s =
    inl (BialgHom.mapDomain
      (Comodule.coordinateBialgHom (SpecialLinear.binaryFormsMonomialBasis k d))
      ((SpecialLinear.pointsMulEquiv (R := k) (A := k) 2).symm s)) :=
  algebraicHom_apply _ s

/-- The homomorphism given by the binary forms is algebraic. -/
@[simp]
theorem isAlgebraic_binaryFormsHom : IsAlgebraic (binaryFormsHom (d := d) σ) :=
  isAlgebraic_algebraicHom _

/-- The `W`-coordinate of the homomorphism given by the binary forms is trivial. -/
@[simp]
theorem right_binaryFormsHom (s : SL(2, k)) : (binaryFormsHom (d := d) σ s).right = 1 :=
  isAlgebraic_binaryFormsHom.right_apply s

/-- The value at `diag(u, u⁻¹)` of the representation on binary forms is diagonal, with entries
`u ^ (d - 2 * i)`. -/
@[simp]
theorem pointsMulEquiv_left_binaryFormsHom_diag2nUnit (u : kˣ) :
    GeneralLinear.pointsMulEquiv (d + 1) (binaryFormsHom σ (diag2nUnit zero_ne_one u)).left =
      Matrix.GeneralLinearGroup.diagonal fun i : Fin (d + 1) ↦ u ^ (d - 2 * i : ℤ) := by
  rw [binaryFormsHom, algebraicHom_diag2nUnit, left_inl, CommHopfAlgCat.hom_ofHom]
  exact Comodule.pointsMulEquiv_mapDomain_coordinateBialgHom_pointsHom _ _
    (SpecialLinear.binaryFormsMonomialBasis_mem_cocharacterWeightSpace k d) u

end TauCeti.Langlands.LGroup
