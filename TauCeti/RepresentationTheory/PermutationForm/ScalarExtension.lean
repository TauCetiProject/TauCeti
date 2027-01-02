/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.ScalarExtension
public import TauCeti.RepresentationTheory.PermutationForm

/-!
# The permutation representation, its form and a change of coefficients

The extension of coefficients `R[X] → S[X]` along an algebra `R → S` commutes with the permutation
action of a monoid on `X`, and the permutation form on `R[X]`, for which the standard basis is
orthonormal, is carried to the permutation form on `S[X]`.

## Main results

* `TauCeti.monoidAlgebraScalarMap_ofMulAction`: extending coefficients commutes with the
  permutation action.
* `TauCeti.permutationForm_monoidAlgebraScalarMap`: the permutation form of two vectors with
  extended coefficients is the image of the permutation form of the original vectors.
-/

public section

namespace TauCeti

/-- Extending coefficients along `R → S` commutes with the permutation action of a monoid on `X`. -/
@[simp]
theorem monoidAlgebraScalarMap_ofMulAction {R : Type*} (S : Type*) [CommSemiring R]
    [CommSemiring S] [Algebra R S] {G X : Type*} [Monoid G] [MulAction G X] (g : G)
    (v : MonoidAlgebra R X) :
    monoidAlgebraScalarMap R S X (Representation.ofMulAction R G X g v) =
      Representation.ofMulAction S G X g (monoidAlgebraScalarMap R S X v) := by
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add v₁ v₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single x a => simp

/-- The permutation form commutes with a change of coefficients. -/
@[simp]
theorem permutationForm_monoidAlgebraScalarMap {R : Type*} (S : Type*) [CommSemiring R]
    [CommSemiring S] [Algebra R S] {X : Type*} (v w : MonoidAlgebra R X) :
    permutationForm S X (monoidAlgebraScalarMap R S X v) (monoidAlgebraScalarMap R S X w) =
      algebraMap R S (permutationForm R X v w) := by
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add v₁ v₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | single x a =>
    rw [monoidAlgebraScalarMap_single, permutationForm_single_left, permutationForm_single_left,
      coeff_monoidAlgebraScalarMap, map_mul]

end TauCeti
