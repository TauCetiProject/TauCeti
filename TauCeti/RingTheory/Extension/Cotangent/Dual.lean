/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Dual
public import TauCeti.RingTheory.Extension.Cotangent.Coefficients

/-!
# The first cohomology of the dual of the naive cotangent complex

Let `P → S` be a presentation of an `R`-algebra `S` with kernel `I`, and let `d` be the differential
`I/I² → S ⊗[P] Ω[P⁄R]` of its naive cotangent complex. This file studies the cokernel of the dual
map `(S ⊗[P] Ω[P⁄R])^∨ → (I/I²)^∨`, the first cohomology of the dual complex. It is contravariant in
the presentation, and it is the same for all formally smooth presentations of `S`.

For an `S`-module `N`, evaluation of linear forms on `I/I²` gives a map from the kernel of `N ⊗ d`
(`Algebra.Extension.coeffH1Cotangent`) to the linear maps from this cokernel to `N`. If `I/I²` is
finite projective and `S ⊗[P] Ω[P⁄R]` is projective, this map is bijective. So the cokernel
represents the functor `N ↦ ker (N ⊗ d)`.

## Main definitions

* `Algebra.Extension.H1DualCotangentComplex`: the cokernel of the dual map of `d`.
* `Algebra.Extension.H1DualCotangentComplex.map`: its functoriality in the presentation.
* `Algebra.Extension.H1DualCotangentComplex.equivOfFormallySmooth`: the comparison of two formally
  smooth presentations.
* `Algebra.Extension.coeffH1Cotangent.toHom`: the map from `ker (N ⊗ d)` to the linear maps
  from the cokernel to `N`.

## Main results

* `Algebra.Extension.coeffH1Cotangent.toHom_bijective`: the universal property.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition VIII.2.6](https://arxiv.org/abs/2102.13459)
* D. Arinkin, D. Gaitsgory, *Singular support of coherent sheaves and the geometric Langlands
  conjecture*, Selecta Math. 21 (2015), Section 2.3

The comparison of formally smooth presentations follows Mathlib's
`Algebra.Extension.H1Cotangent.equivOfFormallySmooth`, by Andrew Yang.
-/

public section

noncomputable section

open Module TensorProduct

namespace Algebra.Extension

universe w w' w''

attribute [local instance] SMulCommClass.of_commMonoid

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T]

/-- The first cohomology of the dual of the naive cotangent complex `I/I² → S ⊗[P] Ω[P⁄R]` of a
presentation `P → S`: the cokernel of the dual map. -/
abbrev H1DualCotangentComplex (P : Extension.{w} R S) : Type _ :=
  Dual S P.Cotangent ⧸ LinearMap.range P.cotangentComplex.dualMap

namespace H1DualCotangentComplex

section Map

variable {P : Extension.{w} R S} {P' : Extension.{w'} R S}

/-- The map induced by a homomorphism of presentations of the same algebra. It is contravariant. -/
protected def map (f : P.Hom P') : P'.H1DualCotangentComplex →ₗ[S] P.H1DualCotangentComplex :=
  Submodule.mapQ _ _ (Cotangent.map f).dualMap <| by
    rintro _ ⟨ψ, rfl⟩
    refine ⟨ψ ∘ₗ CotangentSpace.map f, LinearMap.ext fun x ↦ ?_⟩
    simp [CotangentSpace.map_cotangentComplex]

@[simp]
theorem map_mk (f : P.Hom P') (φ : Dual S P'.Cotangent) :
    H1DualCotangentComplex.map f (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk (φ ∘ₗ Cotangent.map f) :=
  (rfl)

/-- Two homomorphisms of presentations induce the same map. -/
theorem map_eq (f g : P.Hom P') :
    H1DualCotangentComplex.map f = H1DualCotangentComplex.map g := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun φ ↦ ?_)
  refine (Submodule.Quotient.eq _).mpr ⟨φ ∘ₗ f.sub g, ?_⟩
  ext x
  simpa using congr(φ ($(Cotangent.map_sub_map f g) x)).symm

@[simp]
theorem map_id (P : Extension.{w} R S) : H1DualCotangentComplex.map (.id P) = LinearMap.id := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun φ ↦ ?_)
  simp

/-- The map induced by a composite homomorphism of presentations is the composite. -/
theorem map_comp {P'' : Extension.{w''} R S} (f : P.Hom P') (g : P'.Hom P'') :
    H1DualCotangentComplex.map (g.comp f) =
      H1DualCotangentComplex.map f ∘ₗ H1DualCotangentComplex.map g := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun φ ↦ ?_)
  simp [Cotangent.map_comp, LinearMap.comp_assoc]

/-- The presentations `P → S` and `P/I² → S` have the same first cohomology. -/
theorem map_toInfinitesimal_bijective (P : Extension.{w} R S) :
    Function.Bijective (H1DualCotangentComplex.map P.toInfinitesimal) := by
  let e₁ := LinearEquiv.ofBijective _ (Cotangent.map_toInfinitesimal_bijective P)
  let e₂ := LinearEquiv.ofBijective _ (CotangentSpace.map_toInfinitesimal_bijective P)
  have h : P.infinitesimal.cotangentComplex ∘ₗ e₁.toLinearMap =
      e₂.toLinearMap ∘ₗ P.cotangentComplex :=
    LinearMap.ext fun x ↦ (CotangentSpace.map_cotangentComplex P.toInfinitesimal x).symm
  have hd : e₁.dualMap.toLinearMap ∘ₗ P.infinitesimal.cotangentComplex.dualMap =
      P.cotangentComplex.dualMap ∘ₗ e₂.dualMap.toLinearMap := by
    ext ψ x
    simpa using congr(ψ ($h x))
  let e := Submodule.Quotient.equiv (LinearMap.range P.infinitesimal.cotangentComplex.dualMap)
    (LinearMap.range P.cotangentComplex.dualMap) e₁.dualMap <| by
      rw [← LinearMap.range_comp, hd, LinearMap.range_comp_of_range_eq_top _ e₂.dualMap.range]
  have he : H1DualCotangentComplex.map P.toInfinitesimal = e.toLinearMap := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun φ ↦ ?_)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, map_mk, LinearEquiv.coe_toLinearMap, e,
      Submodule.Quotient.equiv_apply, Submodule.mapQ_apply]
    exact congrArg _ (LinearMap.ext fun x ↦ by simp [e₁])
  exact he ▸ e.bijective

variable (P P') [FormallySmooth R P.Ring] [FormallySmooth R P'.Ring]

/-- Any two formally smooth presentations of `S` have the same first cohomology. -/
def equivOfFormallySmooth : P.H1DualCotangentComplex ≃ₗ[S] P'.H1DualCotangentComplex :=
  .symm (.ofBijective _ (map_toInfinitesimal_bijective P)) ≪≫ₗ
    .ofLinearMap (H1DualCotangentComplex.map (P'.homInfinitesimal P))
      (H1DualCotangentComplex.map (P.homInfinitesimal P'))
      (by rw [← map_comp, map_eq _ (.id _), map_id])
      (by rw [← map_comp, map_eq _ (.id _), map_id]) ≪≫ₗ
    .ofBijective _ (map_toInfinitesimal_bijective P')

@[simp]
theorem equivOfFormallySmooth_symm :
    (equivOfFormallySmooth P P').symm = equivOfFormallySmooth P' P :=
  (rfl)

variable {P P'}

/-- The isomorphism `equivOfFormallySmooth` is induced by any homomorphism of presentations. -/
theorem equivOfFormallySmooth_apply (f : P'.Hom P) (x : P.H1DualCotangentComplex) :
    equivOfFormallySmooth P P' x = H1DualCotangentComplex.map f x := by
  obtain ⟨y, rfl⟩ := (map_toInfinitesimal_bijective P).surjective x
  rw [equivOfFormallySmooth, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.ofBijective_symm_apply_apply]
  -- The middle equivalence is by definition the map induced by `P'.homInfinitesimal P`.
  change H1DualCotangentComplex.map P'.toInfinitesimal
    (H1DualCotangentComplex.map (P'.homInfinitesimal P) y) = _
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← map_comp, ← map_comp, map_eq]

end Map

end H1DualCotangentComplex

namespace coeffH1Cotangent

variable (T) (N : Type*) [AddCommGroup N] [Module S N] [Module T N] [IsScalarTower S T N]
  (P : Extension.{w} R S)

/-- The pairing of the kernel of `N ⊗ d` with the cokernel of the dual map of `d`. It sends `x` to
the linear map whose value at the class of `φ : I/I² → S` is the image of `x` under
`N ⊗ I/I² → N ⊗ S ≅ N`. -/
def toHom : P.coeffH1Cotangent T N →ₗ[T] P.H1DualCotangentComplex →ₗ[S] N where
  toFun x := Submodule.liftQ _
    { toFun φ := _root_.TensorProduct.rid S N (φ.lTensor N x)
      map_add' := by simp [LinearMap.lTensor_add]
      map_smul' := by simp [LinearMap.lTensor_smul] } <| by
    rintro _ ⟨ψ, rfl⟩
    have h := LinearMap.lTensor_comp_apply N ψ P.cotangentComplex x
    rw [mem_coeffH1Cotangent.mp x.property, map_zero] at h
    simpa [LinearMap.dualMap_apply'] using h
  map_add' x y := by
    ext
    simp
  map_smul' t x := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun φ ↦ ?_)
    -- As functions, `rid S N` and `φ.lTensor N` are the `T`-linear maps of `AlgebraTensorModule`.
    exact ((AlgebraTensorModule.rid S T N).toLinearMap ∘ₗ
      AlgebraTensorModule.lTensor T N φ).map_smul t x.val

variable {T N P}

@[simp]
theorem toHom_apply_mk (x : P.coeffH1Cotangent T N) (φ : Dual S P.Cotangent) :
    toHom T N P x (Submodule.Quotient.mk φ) = _root_.TensorProduct.rid S N (φ.lTensor N x) :=
  (rfl)

/-- The map `toHom` is natural in the coefficients. -/
theorem toHom_mapCoeff {N' : Type*} [AddCommGroup N'] [Module S N'] [Module T N']
    [IsScalarTower S T N'] (g : N →ₗ[T] N') (x : P.coeffH1Cotangent T N) :
    toHom T N' P (coeffH1Cotangent.mapCoeff P g x) = g.restrictScalars S ∘ₗ toHom T N P x := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun φ ↦ ?_)
  have h : (_root_.TensorProduct.rid S N').toLinearMap ∘ₗ φ.lTensor N' ∘ₗ
      (g.restrictScalars S).rTensor P.Cotangent =
        g.restrictScalars S ∘ₗ (_root_.TensorProduct.rid S N).toLinearMap ∘ₗ φ.lTensor N := by
    ext
    simp
  simpa only [LinearMap.comp_apply, Submodule.mkQ_apply, toHom_apply_mk,
    LinearEquiv.coe_toLinearMap, coeffH1Cotangent.coe_mapCoeff] using LinearMap.congr_fun h x.val

/-- The map `toHom` is natural in the presentation. -/
theorem toHom_map {P' : Extension.{w'} R S} (f : P.Hom P') (x : P.coeffH1Cotangent T N) :
    toHom T N P' (coeffH1Cotangent.map T N f x) =
      toHom T N P x ∘ₗ H1DualCotangentComplex.map f := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun φ ↦ ?_)
  simp [LinearMap.lTensor_comp_apply]

variable (T N P) in
/-- **The universal property.** If `I/I²` is finite projective and `S ⊗[P] Ω[P⁄R]` is projective,
then the elements of the kernel of `N ⊗ d` are the linear maps to `N` from the cokernel of the dual
map of `d`. -/
theorem toHom_bijective [Module.Finite S P.Cotangent] [Projective S P.Cotangent]
    [Projective S P.CotangentSpace] : Function.Bijective (toHom T N P) := by
  let e := (_root_.TensorProduct.comm S N P.Cotangent).ofSubmodules
    ((P.coeffH1Cotangent T N).restrictScalars S)
    (LinearMap.ker (P.cotangentComplex.rTensor N)) <| by
      ext x
      obtain ⟨x, rfl⟩ := (_root_.TensorProduct.comm S N P.Cotangent).surjective x
      simp [LinearMap.rTensor_comm]
  have he (x : P.coeffH1Cotangent T N) :
      (e x : P.Cotangent ⊗[S] N) = _root_.TensorProduct.comm S N P.Cotangent x.val :=
    LinearEquiv.ofSubmodules_apply ..
  have h (x) :
      toHom T N P x = TauCeti.kerRTensorEquivHomDualCokernel N P.cotangentComplex (e x) := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun φ ↦ ?_)
    have h : (_root_.TensorProduct.rid S N).toLinearMap ∘ₗ φ.lTensor N =
        LinearMap.applyₗ φ ∘ₗ (TauCeti.tensorEquivDualHom S P.Cotangent N).toLinearMap ∘ₗ
          (_root_.TensorProduct.comm S N P.Cotangent).toLinearMap := by
      ext
      simp
    simpa only [LinearMap.comp_apply, Submodule.mkQ_apply, toHom_apply_mk,
      LinearEquiv.coe_toLinearMap, LinearMap.applyₗ_apply_apply, he,
      TauCeti.kerRTensorEquivHomDualCokernel_apply_mk] using LinearMap.congr_fun h x.val
  exact (funext h : ⇑(toHom T N P) = _) ▸
    ((TauCeti.kerRTensorEquivHomDualCokernel N P.cotangentComplex).bijective.comp e.bijective)

end coeffH1Cotangent

end Algebra.Extension
