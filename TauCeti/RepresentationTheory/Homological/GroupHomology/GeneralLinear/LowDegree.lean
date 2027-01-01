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
  `TauCeti.generalLinearGroupH1Equiv_mkH1OfIsTrivial`.

## References

* C. A. Weibel, *The K-book: an introduction to algebraic K-theory*, Graduate Studies in
  Mathematics 145, AMS, 2013, Section III.1.
-/

public section

noncomputable section

open groupHomology (H1 mkH1OfIsTrivial)
open scoped MatrixGroups

namespace TauCeti

variable (n F : Type) [Fintype n] [DecidableEq n] [Nonempty n] [Field F] [Nontrivial Fˣ]

/-- **The first homology of the general linear group**: for a field `F` with more than two elements
and `n` nonempty, the determinant identifies `H₁(GLₙ(F), ℤ)` with `Fˣ`. -/
def generalLinearGroupH1Equiv : H1 (Rep.trivial ℤ (GL n F) ℤ) ≃+ Additive Fˣ :=
  (Matrix.GeneralLinearGroup.isAbelianization_det_of_nontrivial (ι := n) (K := F)).h1AddEquiv

variable {n F}

/-- The identification `H₁(GLₙ(F), ℤ) ≃ Fˣ` sends the class of `g`, with coefficient `m`, to
`det g ^ m`. -/
@[simp]
theorem generalLinearGroupH1Equiv_mkH1OfIsTrivial (g : GL n F) (m : ℤ) :
    generalLinearGroupH1Equiv n F (mkH1OfIsTrivial (Rep.trivial ℤ (GL n F) ℤ)
      (Additive.ofMul (Group.Abelianization.of g)) m) =
        Additive.ofMul (Matrix.GeneralLinearGroup.det g ^ m) :=
  Matrix.GeneralLinearGroup.isAbelianization_det_of_nontrivial.h1AddEquiv_mkH1OfIsTrivial g m

end TauCeti
