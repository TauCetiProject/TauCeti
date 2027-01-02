/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Commutator
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality

/-!
# The first homology of general linear groups

For a field `F` with more than two elements and `n` nonempty, the determinant is an abelianization
of `GLₙ(F)`, so it identifies `H₁(GLₙ(F), ℤ)` with `Fˣ`. The field with two elements is excluded, as
`GL₂(𝔽₂)` is the symmetric group on three letters, with abelianization of order two.

## Main definitions

* `TauCeti.generalLinearGroupH1Equiv`: `H₁(GLₙ(F), ℤ) ≃ Fˣ`, with its values in
  `TauCeti.generalLinearGroupH1Equiv_H1π_single`.

## Main results

* `TauCeti.generalLinearGroupH1Equiv_map`: naturality in the field.

## References

* C. A. Weibel, *The K-book: an introduction to algebraic K-theory*, Graduate Studies in
  Mathematics 145, AMS, 2013, Section III.1.
-/

public section

noncomputable section

open groupHomology (H1 H1π cycles₁IsoOfIsTrivial map)
open scoped MatrixGroups

namespace TauCeti

variable (n F : Type) [Fintype n] [DecidableEq n] [Nonempty n] [Field F] [Nontrivial Fˣ]

/-- **The first homology of the general linear group**: for a field `F` with more than two elements
and `n` nonempty, the determinant identifies `H₁(GLₙ(F), ℤ)` with `Fˣ`. -/
def generalLinearGroupH1Equiv : H1 (Rep.trivial ℤ (GL n F) ℤ) ≃+ Additive Fˣ :=
  (Matrix.GeneralLinearGroup.isAbelianization_det_of_nontrivial (ι := n) (K := F)).h1AddEquiv

variable {n F}

/-- The identification `H₁(GLₙ(F), ℤ) ≃ Fˣ` sends the class of the cycle `m [g]` to `det g ^ m`. -/
@[simp]
theorem generalLinearGroupH1Equiv_H1π_single (g : GL n F) (m : ℤ) :
    generalLinearGroupH1Equiv n F
      (H1π _ ((cycles₁IsoOfIsTrivial (Rep.trivial ℤ (GL n F) ℤ)).inv (Finsupp.single g m))) =
        Additive.ofMul (Matrix.GeneralLinearGroup.det g ^ m) :=
  Matrix.GeneralLinearGroup.isAbelianization_det_of_nontrivial.h1AddEquiv_H1π_single g m

/-- The inverse of the identification `H₁(GLₙ(F), ℤ) ≃ Fˣ` sends `det g` to the class of the cycle
`[g]`. -/
@[simp]
theorem generalLinearGroupH1Equiv_symm_det (g : GL n F) :
    (generalLinearGroupH1Equiv n F).symm (Additive.ofMul (Matrix.GeneralLinearGroup.det g)) =
      H1π _ ((cycles₁IsoOfIsTrivial (Rep.trivial ℤ (GL n F) ℤ)).inv (Finsupp.single g 1)) :=
  Matrix.GeneralLinearGroup.isAbelianization_det_of_nontrivial.h1AddEquiv_symm_ofMul g

/-- **Naturality in the field.** For a homomorphism `f : F →+* K`, the map
`H₁(GLₙ(F), ℤ) → H₁(GLₙ(K), ℤ)` is the map `Fˣ → Kˣ` induced by `f`. -/
@[simp]
theorem generalLinearGroupH1Equiv_map {K : Type} [Field K] [Nontrivial Kˣ] (f : F →+* K)
    (y : H1 (Rep.trivial ℤ (GL n F) ℤ)) :
    generalLinearGroupH1Equiv n K (map (Matrix.GeneralLinearGroup.map f)
      (Rep.isIntertwiningMap_trivial (R := ℤ) ℤ _).toRes 1 y) =
        (Units.map (f : F →* K)).toAdditive (generalLinearGroupH1Equiv n F y) := by
  have hF := Matrix.GeneralLinearGroup.isAbelianization_det_of_nontrivial (ι := n) (K := F)
  have hK := Matrix.GeneralLinearGroup.isAbelianization_det_of_nontrivial (ι := n) (K := K)
  refine (hF.h1AddEquiv_map hK (Matrix.GeneralLinearGroup.map f) y).trans ?_
  have h : hF.map hK (Matrix.GeneralLinearGroup.map f) = Units.map (f : F →* K) :=
    hF.hom_ext (MonoidHom.ext fun g ↦
      (hF.map_apply_apply hK _ g).trans (Matrix.GeneralLinearGroup.map_det f g))
  rw [h, generalLinearGroupH1Equiv]

end TauCeti
