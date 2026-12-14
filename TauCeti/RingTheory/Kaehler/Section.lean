/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.Conormal

/-!
# The conormal module of a section

For a section of an affine scheme over `R`, given by an algebra homomorphism
`s : A →ₐ[R] R`, the conormal module of its image identifies with the pullback of
`Ω[A⁄R]` along the section. In particular the conormal of a group scheme at its
identity is the fibre of its relative differentials there.

Finite presentation of relative differentials therefore implies finite presentation of
the conormal module, without a noetherian hypothesis on the base. For a formally unramified
algebra, such as an étale one, the conormal module at every section vanishes.
-/

public section

open scoped TensorProduct

namespace AlgHom

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
variable (s : A →ₐ[R] R)

/-- Pulling back relative differentials along a section identifies them with the conormal
module of the section. The tensor product uses the action of `A` on `R` through `s`. -/
noncomputable def kerCotangentEquivTensorKaehler :
    letI := s.toAlgebra
    (RingHom.ker (s : A →+* R)).Cotangent ≃ₗ[R] R ⊗[A] Ω[A⁄R] := by
  letI := s.toAlgebra
  haveI : IsScalarTower R A R := .of_algebraMap_eq' s.comp_algebraMap.symm
  let e := LinearEquiv.ofBijective (KaehlerDifferential.kerCotangentToTensor R A R)
    (KaehlerDifferential.kerCotangentToTensor_bijective_of_formallyEtale
      (fun r ↦ ⟨algebraMap R A r, s.commutes r⟩))
  exact e.restrictScalars R

/-- The class of an element of the section ideal maps to its relative differential at the
section. -/
@[simp]
theorem kerCotangentEquivTensorKaehler_toCotangent
    (x : RingHom.ker (s : A →+* R)) :
    letI := s.toAlgebra
    s.kerCotangentEquivTensorKaehler ((RingHom.ker (s : A →+* R)).toCotangent x) =
      1 ⊗ₜ[A] KaehlerDifferential.D R A (x : A) := by
  let := s.toAlgebra
  exact KaehlerDifferential.kerCotangentToTensor_toCotangent R A R x

/-- Finiteness of relative differentials implies finiteness of the conormal at every section. -/
instance instFiniteKerCotangent [Module.Finite A Ω[A⁄R]] :
    Module.Finite R (RingHom.ker (s : A →+* R)).Cotangent := by
  let := s.toAlgebra
  exact .equiv s.kerCotangentEquivTensorKaehler.symm

/-- Finite presentation of relative differentials implies finite presentation of the
conormal at every section. In particular this applies to finitely presented algebras. -/
instance instFinitePresentationKerCotangent [Module.FinitePresentation A Ω[A⁄R]] :
    Module.FinitePresentation R (RingHom.ker (s : A →+* R)).Cotangent := by
  let := s.toAlgebra
  exact .of_equiv s.kerCotangentEquivTensorKaehler.symm

/-- The conormal module at a section of a formally unramified algebra is zero: it is the
pullback of the relative differentials, which vanish. -/
instance instSubsingletonKerCotangent [Algebra.FormallyUnramified R A] :
    Subsingleton (RingHom.ker (s : A →+* R)).Cotangent := by
  let := s.toAlgebra
  exact s.kerCotangentEquivTensorKaehler.toEquiv.subsingleton

end AlgHom
