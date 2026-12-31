/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import TauCeti.RingTheory.Ideal.Cotangent.Basic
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

The conormal module of a section does not change along a formally étale algebra over `A`, such as a
localization, and at a section of a standard smooth algebra its rank is the relative dimension of a
submersive presentation.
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

/-- The inverse comparison sends `1 ⊗ d a` to the first-order displacement of `a`. -/
@[simp]
theorem kerCotangentEquivTensorKaehler_symm_one_tmul_D (a : A) :
    letI := s.toAlgebra
    s.kerCotangentEquivTensorKaehler.symm (1 ⊗ₜ[A] KaehlerDifferential.D R A a) =
      s.kerCotangentMap a := by
  let := s.toAlgebra
  rw [kerCotangentMap_apply]
  apply s.kerCotangentEquivTensorKaehler.injective
  rw [LinearEquiv.apply_symm_apply, kerCotangentEquivTensorKaehler_toCotangent]
  simp [coe_augmentationProjection]

/-- The inverse comparison sends `r ⊗ d a` to `r` times the displacement of `a`. -/
@[simp]
theorem kerCotangentEquivTensorKaehler_symm_tmul_D (r : R) (a : A) :
    letI := s.toAlgebra
    s.kerCotangentEquivTensorKaehler.symm (r ⊗ₜ[A] KaehlerDifferential.D R A a) =
      r • s.kerCotangentMap a := by
  let := s.toAlgebra
  have h : r • (1 ⊗ₜ[A] KaehlerDifferential.D R A a) =
      r ⊗ₜ[A] KaehlerDifferential.D R A a := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [← h, map_smul, kerCotangentEquivTensorKaehler_symm_one_tmul_D]

/-- Projectivity of the pulled-back differentials implies projectivity of the conormal. -/
theorem projective_kerCotangent_of_projective_tensor
    (h : letI := s.toAlgebra; Module.Projective R (R ⊗[A] Ω[A⁄R])) :
    Module.Projective R (RingHom.ker (s : A →+* R)).Cotangent := by
  let := s.toAlgebra
  let := h
  exact Module.Projective.of_equiv s.kerCotangentEquivTensorKaehler.symm

/-- Projectivity of relative differentials implies projectivity of the conormal at every
section. -/
instance instProjectiveKerCotangent [Module.Projective A Ω[A⁄R]] :
    Module.Projective R (RingHom.ker (s : A →+* R)).Cotangent := by
  let := s.toAlgebra
  exact s.projective_kerCotangent_of_projective_tensor inferInstance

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

section Etale

variable {S : Type*} [CommRing S] [Algebra R S] [Algebra A S] [IsScalarTower R A S]
  [Algebra.FormallyEtale A S] (x : S →ₐ[R] R)

/-- The conormal module of a section does not change along a formally étale algebra, such as a
localization: if `x` is a section of `S` and `A → S` is formally étale, then the conormal module
of the section of `A` that `x` induces is that of `x`. -/
noncomputable def kerCotangentEquivOfFormallyEtale :
    (RingHom.ker (x.comp (IsScalarTower.toAlgHom R A S) : A →+* R)).Cotangent ≃ₗ[R]
      (RingHom.ker (x : S →+* R)).Cotangent :=
  letI := x.toAlgebra
  letI := (x.comp (IsScalarTower.toAlgHom R A S)).toAlgebra
  haveI : IsScalarTower R S R := .of_algebraMap_eq' x.comp_algebraMap.symm
  haveI : IsScalarTower R A R :=
    .of_algebraMap_eq' (x.comp (IsScalarTower.toAlgHom R A S)).comp_algebraMap.symm
  haveI : IsScalarTower A S R := .of_algebraMap_eq' rfl
  (x.comp (IsScalarTower.toAlgHom R A S)).kerCotangentEquivTensorKaehler.trans <|
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange A S R R Ω[A⁄R]).symm.trans
      (TensorProduct.AlgebraTensorModule.congr (.refl R R)
        (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A S))).trans
      x.kerCotangentEquivTensorKaehler.symm

/-- The comparison sends the class of an element of `A` to the class of its image in `S`. -/
@[simp]
theorem kerCotangentEquivOfFormallyEtale_toCotangent
    (a : RingHom.ker (x.comp (IsScalarTower.toAlgHom R A S) : A →+* R)) :
    x.kerCotangentEquivOfFormallyEtale ((RingHom.ker _).toCotangent a) =
      (RingHom.ker (x : S →+* R)).toCotangent ⟨algebraMap A S a, a.property⟩ := by
  let := x.toAlgebra
  let := (x.comp (IsScalarTower.toAlgHom R A S)).toAlgebra
  have : IsScalarTower R S R := .of_algebraMap_eq' x.comp_algebraMap.symm
  have : IsScalarTower R A R :=
    .of_algebraMap_eq' (x.comp (IsScalarTower.toAlgHom R A S)).comp_algebraMap.symm
  have : IsScalarTower A S R := .of_algebraMap_eq' rfl
  rw [← x.kerCotangentEquivTensorKaehler.injective.eq_iff,
    kerCotangentEquivTensorKaehler_toCotangent]
  simp only [kerCotangentEquivOfFormallyEtale, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, kerCotangentEquivTensorKaehler_toCotangent]
  rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul]
  simp

end Etale

/-- At a section of a standard smooth algebra, the conormal module has rank the number of variables
of a submersive presentation outside `Set.range P.map`. -/
theorem finrank_kerCotangent_of_submersivePresentation [Nontrivial R] {ι σ : Type*}
    [_root_.Finite σ] (P : Algebra.SubmersivePresentation R A ι σ) :
    Module.finrank R (RingHom.ker (s : A →+* R)).Cotangent = Nat.card ↥(Set.range P.map)ᶜ := by
  let := s.toAlgebra
  rw [s.kerCotangentEquivTensorKaehler.finrank_eq,
    Module.finrank_eq_nat_card_basis (P.basisKaehler.baseChange R)]

end AlgHom
