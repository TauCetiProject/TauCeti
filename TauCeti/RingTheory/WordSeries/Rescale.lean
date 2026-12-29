/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.FreeAlgebra.Rescale
public import TauCeti.RingTheory.WordSeries.Polynomial
import Mathlib.LinearAlgebra.Matrix.Unique
import TauCeti.RingTheory.WordSeries.WeightMatrix

/-!
# Rescaling the letters of a word series

For scalars `a i` in a commutative semiring `R`, replacing each letter `x_i` by `a i • x_i`
multiplies the coefficient of a word by the product of the scalars of its letters, with repetition.
This is the `R`-algebra homomorphism `TauCeti.WordSeries.rescale a`. It is defined over every
alphabet, since no sum over words occurs.

It is the counterpart for word series of `MvPowerSeries.rescale`, and it extends the rescaling
`FreeAlgebra.diagScale` of noncommutative polynomials.

## Main definitions

* `TauCeti.WordSeries.rescale a`: the series obtained by replacing each letter `x_i` by `a i • x_i`.

## Main results

* `TauCeti.WordSeries.coeff_rescale`: the coefficients of a rescaled series.
* `TauCeti.WordSeries.rescale_rescale`: rescaling twice multiplies the scalars.
* `TauCeti.WordSeries.rescale_ofFreeAlgebra`: on polynomials it is `FreeAlgebra.diagScale`.

## References

* The lemmas follow those of Mathlib's `MvPowerSeries.rescale`.
* The homomorphism generalizes `exists_ringHom_coeff_eq_mul_X_pow` in
  `EnumerativeCombinatorics/NoncommutativeSeries/DiagonalSpecialization.lean` of the Axiom
  formalization of Stanley's *Enumerative Combinatorics*,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, by Colin Defant (Apache-2.0). There one letter is
  multiplied by the variable of a field of rational functions.
-/

public section

noncomputable section

namespace TauCeti.WordSeries

variable {ι R : Type*} [CommSemiring R] (a b : ι → R)

/-- Replacing each letter `x_i` of a word series by `a i • x_i`, as an `R`-algebra homomorphism. The
coefficient of a word is multiplied by the product of the scalars of its letters. -/
def rescale : WordSeries ι R →ₐ[R] WordSeries ι R :=
  -- This is the weighting by the family of `1 × 1` matrices with entries `∏ a i`.
  (Matrix.uniqueAlgEquiv (m := Unit)).toAlgHom.comp <| weightMatrix <|
    (Matrix.uniqueRingEquiv (m := Unit) (A := R)).symm.toMonoidHom.comp (FreeMonoid.lift a)

/-- The coefficient of a word in a rescaled series is the original coefficient times the product of
the scalars of its letters, where each occurrence of the letter `x_i` contributes a factor `a i`. -/
@[simp] theorem coeff_rescale (f : WordSeries ι R) (w : FreeMonoid ι) :
    coeff w (rescale a f) = (w.toList.map a).prod * coeff w f := by
  simp [rescale, FreeMonoid.lift_apply]

@[simp] theorem constantCoeff_rescale (f : WordSeries ι R) :
    constantCoeff (rescale a f) = constantCoeff f := by
  simp [constantCoeff_apply]

@[simp] theorem rescale_monomial (w : FreeMonoid ι) (r : R) :
    rescale a (monomial w r) = monomial w ((w.toList.map a).prod * r) := by
  simp [rescale, FreeMonoid.lift_apply]

@[simp] theorem rescale_C (r : R) : rescale a (C r) = C r := by
  simpa only [algebraMap_eq_C] using (rescale a).commutes r

@[simp] theorem rescale_X (i : ι) : rescale a (X i) = a i • X i := by
  simp [rescale]

@[simp] theorem rescale_one : rescale (1 : ι → R) = AlgHom.id R _ := by
  ext f w
  simp [Pi.one_def]

/-- Replacing every letter by `0` leaves the constant coefficient. -/
@[simp] theorem rescale_zero_apply (f : WordSeries ι R) : rescale 0 f = C (constantCoeff f) := by
  ext w
  induction w using FreeMonoid.inductionOn' <;> simp [constantCoeff_apply]

/-- Rescaling by `a` and then by `b` is rescaling by the products of the scalars. -/
@[simp] theorem rescale_rescale (f : WordSeries ι R) :
    rescale b (rescale a f) = rescale (a * b) f := by
  ext w
  simp [Pi.mul_def, List.prod_map_mul, mul_assoc, mul_left_comm]

/-- On noncommutative polynomials, rescaling the letters is `FreeAlgebra.diagScale`. -/
theorem rescale_ofFreeAlgebra (p : FreeAlgebra R ι) :
    rescale a (ofFreeAlgebra R ι p) = ofFreeAlgebra R ι (FreeAlgebra.diagScale a p) := by
  have h : (rescale a).comp (ofFreeAlgebra R ι) =
      (ofFreeAlgebra R ι).comp (FreeAlgebra.diagScale a) := by
    ext1
    funext i
    simp
  exact DFunLike.congr_fun h p

/-- Applying a homomorphism to the coefficients of a rescaled series rescales by the images of the
scalars. -/
@[simp] theorem map_rescale {S : Type*} [CommSemiring S] (φ : R →+* S) (f : WordSeries ι R) :
    map φ (rescale a f) = rescale (φ ∘ a) (map φ f) := by
  ext w
  simp [map_list_prod]

end TauCeti.WordSeries
