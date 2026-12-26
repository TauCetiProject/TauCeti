/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import Mathlib.RingTheory.IsTensorProduct
import TauCeti.RingTheory.TensorProduct.MvPolynomial

/-!
# Extension of coefficients of homogeneous polynomials

Changing coefficients gives a graded ring homomorphism for the total degree grading.
As an algebra homomorphism it realizes scalar extension, allowing the same map to be
used on projective spectra and their closed subschemes.
-/

public section

namespace TauCeti.MvPolynomial

open _root_.MvPolynomial

section CoefficientMap

attribute [local instance] _root_.MvPolynomial.gradedAlgebra

variable (σ K L : Type*) [CommSemiring K] [CommSemiring L] [Algebra K L]

/-- Extending polynomial coefficients preserves the total degree grading. -/
noncomputable def gradedCoeffMap :
    homogeneousSubmodule σ K →+*ᵍ homogeneousSubmodule σ L where
  toRingHom := map (algebraMap K L)
  map_mem h := (IsHomogeneous.map h (algebraMap K L))

@[simp]
theorem _root_.MvPolynomial.gradedCoeffMap_apply (p : MvPolynomial σ K) :
    gradedCoeffMap σ K L p = map (algebraMap K L) p := (rfl)

/-- The underlying ring homomorphism of the graded map is coefficientwise extension. -/
@[simp]
theorem toRingHom_gradedCoeffMap :
    (gradedCoeffMap σ K L).toRingHom = map (algebraMap K L) := (rfl)

/-- The graded coefficient map respects the ground ring. -/
theorem gradedCoeffMap_commutes (r : K) :
    gradedCoeffMap σ K L (algebraMap K _ r) = algebraMap K (MvPolynomial σ L) r :=
  map_C (algebraMap K L) r

/-- The graded coefficient extension, viewed as an algebra homomorphism, realizes base change. -/
theorem isBaseChange_gradedCoeffMap :
    IsBaseChange L ({
      toRingHom := (gradedCoeffMap σ K L).toRingHom
      commutes' := gradedCoeffMap_commutes σ K L } :
        MvPolynomial σ K →ₐ[K] MvPolynomial σ L).toLinearMap := by
  have h : mapAlgHom (Algebra.ofId K L) =
      ({
        toRingHom := (gradedCoeffMap σ K L).toRingHom
        commutes' := gradedCoeffMap_commutes σ K L } :
          MvPolynomial σ K →ₐ[K] MvPolynomial σ L) := by
    apply AlgHom.ext
    intro p
    simp only [mapAlgHom_apply, Algebra.toRingHom_ofId, AlgHom.coe_mk,
      toRingHom_gradedCoeffMap]
  rw [← h]
  exact _root_.MvPolynomial.isBaseChange_mapAlgHom σ K L

end CoefficientMap

end TauCeti.MvPolynomial
