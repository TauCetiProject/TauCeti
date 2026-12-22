/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FittingIdeal.Basic
public import TauCeti.RingTheory.Ideal.Cotangent.Basic
import TauCeti.Algebra.Algebra.Hom
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.Ideal.Cotangent.ExtendScalars
import TauCeti.RingTheory.FittingIdeal.Semilinear

/-!
# Fitting ideals of cotangent modules

For an ideal `I` of a commutative ring `T`, the cotangent module `I ⧸ I²` is the base change
`(T ⧸ I) ⊗[T] I` of `I` along the quotient map (`Ideal.isBaseChange_toCotangent`). Since Fitting
ideals commute with base change, when `I` is finitely generated the Fitting ideals of `I ⧸ I²` over
`T ⧸ I` are the images of the Fitting ideals of `I` over `T` (`Ideal.fittingIdeal_cotangent`).

For the kernel of a section `s : A →ₐ[R] R` of an `R`-algebra, the quotient `A ⧸ ker s` is `R`,
and the Fitting ideals of `ker s ⧸ (ker s)²` over `R` are the images under `s` of those of `ker s`
over `A` (`AlgHom.fittingIdeal_cotangent_ker_eq_map_fittingIdeal_ker`). Since the zeroth Fitting
ideal of `ker s` annihilates `ker s`, the zeroth Fitting ideal of `ker s ⧸ (ker s)²` therefore
lies in `s (Ann_A (ker s))`, the congruence ideal of `s`. This bounds the length of a congruence
module by that of a cotangent space
(`AlgHom.length_quotient_congruenceIdeal_le_length_cotangent_ker`).

## Main results

* `Ideal.fittingIdeal_cotangent`: `Fitt_k^{T ⧸ I}(I ⧸ I²)` is the image of `Fitt_k^T(I)`.
* `AlgHom.fittingIdeal_cotangent_ker_eq_map_fittingIdeal_ker`: for a section `s`,
  `Fitt_k^R(ker s ⧸ (ker s)²)` is `s (Fitt_k^A(ker s))`.

## References

* [Stacks Project, Tag 07Z6](https://stacks.math.columbia.edu/tag/07Z6), for Fitting ideals and
  their compatibility with base change.
-/

public section

open TauCeti

namespace Ideal

variable {T : Type*} [CommRing T] (I : Ideal T)

/-- **Fitting ideals of the cotangent module.** For a finitely generated ideal `I`, the Fitting
ideals of `I ⧸ I²` over `T ⧸ I` are the images of the Fitting ideals of `I` over `T`. -/
@[simp]
theorem fittingIdeal_cotangent [Module.Finite T I] (k : ℕ) :
    fittingIdeal (T ⧸ I) I.Cotangent k = (fittingIdeal T I k).map (Ideal.Quotient.mk I) :=
  I.isBaseChange_toCotangent.fittingIdeal_eq_map k

end Ideal

namespace AlgHom

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (s : A →ₐ[R] R)

/-- The isomorphism `A ⧸ ker s ≃ R` induced by a section `s`, as a ring isomorphism. -/
private noncomputable abbrev quotientKerRingEquiv : (A ⧸ RingHom.ker (s : A →+* R)) ≃+* R :=
  (Ideal.quotientKerAlgEquivOfSurjective s.augmentation_surjective).toRingEquiv

private theorem quotientKerRingEquiv_mk (a : A) :
    s.quotientKerRingEquiv (Ideal.Quotient.mk _ a) = s a :=
  Ideal.quotientKerAlgEquivOfSurjective_mk s.augmentation_surjective a

/-- The cotangent module of the kernel of a section `s`, viewed first over `A ⧸ ker s` and then
over `R`, related by the identity map, semilinear over `A ⧸ ker s ≃ R`. -/
private noncomputable def cotangentKerSemilinearEquiv :
    letI := RingHomInvPair.of_ringEquiv s.quotientKerRingEquiv
    letI := RingHomInvPair.of_ringEquiv_symm s.quotientKerRingEquiv
    (RingHom.ker (s : A →+* R)).Cotangent
      ≃ₛₗ[(s.quotientKerRingEquiv : (A ⧸ RingHom.ker (s : A →+* R)) →+* R)]
      (RingHom.ker (s : A →+* R)).Cotangent :=
  letI := RingHomInvPair.of_ringEquiv s.quotientKerRingEquiv
  letI := RingHomInvPair.of_ringEquiv_symm s.quotientKerRingEquiv
  { LinearEquiv.refl ℤ (RingHom.ker (s : A →+* R)).Cotangent with
    map_smul' q x := by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [RingHom.coe_coe, quotientKerRingEquiv_mk, ← s.smul_cotangent_ker,
        ← Ideal.Quotient.algebraMap_eq]
      exact algebraMap_smul (A ⧸ RingHom.ker (s : A →+* R)) a x }

/-- **Fitting ideals of the cotangent module at a section.** For a section `s : A →ₐ[R] R` with
finitely generated kernel, the Fitting ideals of `ker s ⧸ (ker s)²` over `R` are the images under
`s` of the Fitting ideals of `ker s` over `A`. -/
theorem fittingIdeal_cotangent_ker_eq_map_fittingIdeal_ker
    [Module.Finite A (RingHom.ker (s : A →+* R))] (k : ℕ) :
    fittingIdeal R (RingHom.ker (s : A →+* R)).Cotangent k =
      (fittingIdeal A (RingHom.ker (s : A →+* R)) k).map (s : A →+* R) := by
  let := RingHomInvPair.of_ringEquiv s.quotientKerRingEquiv
  let := RingHomInvPair.of_ringEquiv_symm s.quotientKerRingEquiv
  rw [fittingIdeal_eq_map_of_semilinearEquiv s.cotangentKerSemilinearEquiv,
    Ideal.fittingIdeal_cotangent, Ideal.map_map]
  exact congrArg (Ideal.map · _) (RingHom.ext (quotientKerRingEquiv_mk s))

end AlgHom
