/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Dual
public import TauCeti.RingTheory.Extension.Cotangent.Coefficients
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.RingTheory.Extension.Cotangent.Basic
import TauCeti.RingTheory.Extension.Smooth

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

variable {R' : Type*} [CommRing R'] [Algebra R R'] [Algebra R' S] [IsScalarTower R R' S]
  {P : Extension.{w} R S} {P' : Extension.{w'} R' S}

/-- The map induced by a homomorphism of presentations of the same algebra, possibly over a map
`R → R'` of base rings. It is contravariant. -/
protected def map (f : P.Hom P') : P'.H1DualCotangentComplex →ₗ[S] P.H1DualCotangentComplex :=
  Submodule.mapQ _ _ (Cotangent.map f).dualMap <| LinearMap.range_le_comap_range_of_comp_eq <| by
    simpa only [LinearMap.restrictScalars_self] using dualMap_map_comp_dualMap_cotangentComplex f

@[simp]
theorem map_mk (f : P.Hom P') (φ : Dual S P'.Cotangent) :
    H1DualCotangentComplex.map f (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk (φ ∘ₗ Cotangent.map f) :=
  (rfl)

/-- Two homomorphisms of presentations induce the same map. -/
theorem map_eq (f g : P.Hom P') :
    H1DualCotangentComplex.map f = H1DualCotangentComplex.map g := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun φ ↦ ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply, map_mk, map_mk]
  refine (Submodule.Quotient.eq _).mpr ⟨φ ∘ₗ f.sub g, LinearMap.ext fun x ↦ ?_⟩
  simpa using congr(φ ($(Cotangent.map_sub_map f g) x)).symm

@[simp]
theorem map_id (P : Extension.{w} R S) : H1DualCotangentComplex.map (.id P) = LinearMap.id := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun φ ↦ ?_)
  simp

/-- The map induced by a composite homomorphism of presentations is the composite. -/
theorem map_comp {R'' : Type*} [CommRing R''] [Algebra R R''] [Algebra R' R''] [Algebra R'' S]
    [IsScalarTower R' R'' S] [IsScalarTower R R' R''] {P'' : Extension.{w''} R'' S} (f : P.Hom P')
    (g : P'.Hom P'') :
    haveI : IsScalarTower R R'' S := .to₁₃₄ R R' R'' S
    H1DualCotangentComplex.map (g.comp f) =
      H1DualCotangentComplex.map f ∘ₗ H1DualCotangentComplex.map g := by
  have : IsScalarTower R R'' S := .to₁₃₄ R R' R'' S
  refine Submodule.linearMap_qext _ (LinearMap.ext fun φ ↦ ?_)
  simp [Cotangent.map_comp, LinearMap.comp_assoc]

/-- The value of the map induced by a composite homomorphism of presentations. -/
@[simp]
theorem map_comp_apply {R'' : Type*} [CommRing R''] [Algebra R R''] [Algebra R' R'']
    [Algebra R'' S] [IsScalarTower R' R'' S] [IsScalarTower R R' R'']
    {P'' : Extension.{w''} R'' S} (f : P.Hom P') (g : P'.Hom P'')
    (x : P''.H1DualCotangentComplex) :
    haveI : IsScalarTower R R'' S := .to₁₃₄ R R' R'' S
    H1DualCotangentComplex.map (g.comp f) x =
      H1DualCotangentComplex.map f (H1DualCotangentComplex.map g x) := by
  rw [map_comp, LinearMap.comp_apply]

/-- The presentations `P → S` and `P/I² → S` have the same first cohomology. -/
theorem map_toInfinitesimal_bijective (P : Extension.{w} R S) :
    Function.Bijective (H1DualCotangentComplex.map P.toInfinitesimal) := by
  let e₁ := LinearEquiv.ofBijective _ (Cotangent.map_toInfinitesimal_bijective P)
  let e₂ := LinearEquiv.ofBijective _ (CotangentSpace.map_toInfinitesimal_bijective P)
  have hd : e₁.dualMap.toLinearMap ∘ₗ P.infinitesimal.cotangentComplex.dualMap =
      P.cotangentComplex.dualMap ∘ₗ e₂.dualMap.toLinearMap := by
    have h := dualMap_map_comp_dualMap_cotangentComplex P.toInfinitesimal
    refine LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ ?_
    simpa [e₁, e₂] using congr($h φ x)
  let e := LinearMap.cokerEquivOfComp e₂.dualMap e₁.dualMap hd
  have he : H1DualCotangentComplex.map P.toInfinitesimal = e.toLinearMap := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun φ ↦ ?_)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, map_mk, LinearEquiv.coe_toLinearMap, e,
      LinearMap.cokerEquivOfComp_mk]
    exact congrArg _ (LinearMap.ext fun x ↦ by simp [e₁])
  exact he ▸ e.bijective

variable (P : Extension.{w} R S) (P' : Extension.{w'} R S) [FormallySmooth R P.Ring]
  [FormallySmooth R P'.Ring]

/-- Any two formally smooth presentations of `S` have the same first cohomology. -/
def equivOfFormallySmooth : P.H1DualCotangentComplex ≃ₗ[S] P'.H1DualCotangentComplex :=
  .symm (.ofBijective _ (map_toInfinitesimal_bijective P)) ≪≫ₗ
    .ofLinearMap (H1DualCotangentComplex.map (P'.homInfinitesimal P))
      (H1DualCotangentComplex.map (P.homInfinitesimal P'))
      (by rw [← map_comp, map_eq _ (.id _), map_id])
      (by rw [← map_comp, map_eq _ (.id _), map_id]) ≪≫ₗ
    .ofBijective _ (map_toInfinitesimal_bijective P')

theorem equivOfFormallySmooth_symm :
    (equivOfFormallySmooth P P').symm = equivOfFormallySmooth P' P :=
  (rfl)

variable {P P'}

/-- The isomorphism `equivOfFormallySmooth` is compatible with the maps induced by homomorphisms
from a third presentation. -/
theorem map_equivOfFormallySmooth {R₀ : Type*} [CommRing R₀] [Algebra R₀ R] [Algebra R₀ S]
    [IsScalarTower R₀ R S] {Q : Extension.{w''} R₀ S} (f : Q.Hom P) (g : Q.Hom P')
    (x : P.H1DualCotangentComplex) :
    H1DualCotangentComplex.map g (equivOfFormallySmooth P P' x) =
      H1DualCotangentComplex.map f x := by
  obtain ⟨y, rfl⟩ := (map_toInfinitesimal_bijective P).surjective x
  rw [equivOfFormallySmooth, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.ofBijective_symm_apply_apply, LinearEquiv.ofBijective_apply,
    LinearEquiv.coe_ofLinearMap, ← map_comp_apply, ← map_comp_apply, ← map_comp_apply, map_eq]

/-- The isomorphism `equivOfFormallySmooth` is induced by any homomorphism of presentations. -/
theorem equivOfFormallySmooth_apply (f : P'.Hom P) (x : P.H1DualCotangentComplex) :
    equivOfFormallySmooth P P' x = H1DualCotangentComplex.map f x := by
  simpa using map_equivOfFormallySmooth f (.id P') x

end Map

end H1DualCotangentComplex

namespace coeffH1Cotangent

variable (T) (N : Type*) [AddCommGroup N] [Module S N] [Module T N] [IsScalarTower S T N]
  (P : Extension.{w} R S)

/-- The pairing of the kernel of `N ⊗ d` with the cokernel of the dual map of `d`. It sends `x` to
the linear map whose value at the class of `φ : I/I² → S` is the contraction of `x` with `φ`, the
image of `x` under `N ⊗ I/I² → N ⊗ S ≅ N`. -/
def toHom : P.coeffH1Cotangent T N →ₗ[T] P.H1DualCotangentComplex →ₗ[S] N where
  toFun x := Submodule.liftQ _ (LinearMap.tensorComponent.flip x.val) <| by
    rintro _ ⟨ψ, rfl⟩
    have h := LinearMap.tensorComponent_lTensor ψ P.cotangentComplex x.val
    rw [mem_coeffH1Cotangent.mp x.property, map_zero] at h
    rw [LinearMap.mem_ker, LinearMap.flip_apply, LinearMap.dualMap_apply']
    exact h.symm
  map_add' x y := by
    ext
    simp
  map_smul' t x := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun φ ↦ ?_)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.smul_apply,
      Submodule.liftQ_apply, LinearMap.flip_apply, LinearMap.tensorComponent_def]
    -- As functions, `rid S N` and `φ.lTensor N` are the `T`-linear maps of `AlgebraTensorModule`.
    exact ((AlgebraTensorModule.rid S T N).toLinearMap ∘ₗ
      AlgebraTensorModule.lTensor T N φ).map_smul t x.val

variable {T N P}

@[simp]
theorem toHom_apply_mk (x : P.coeffH1Cotangent T N) (φ : Dual S P.Cotangent) :
    toHom T N P x (Submodule.Quotient.mk φ) = LinearMap.tensorComponent φ x.val :=
  (rfl)

/-- The pairing `toHom` does not depend on the ring acting on the coefficients. -/
@[simp]
theorem toHom_changeScalars (T' : Type*) [CommRing T'] [Algebra S T'] [Module T' N]
    [IsScalarTower S T' N] (x : P.coeffH1Cotangent T N) :
    toHom T' N P (changeScalars T' x) = toHom T N P x := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun φ ↦ ?_)
  simp

/-- The map `toHom` is natural in the coefficients. -/
@[simp]
theorem toHom_mapCoeff {N' : Type*} [AddCommGroup N'] [Module S N'] [Module T N']
    [IsScalarTower S T N'] (g : N →ₗ[T] N') (x : P.coeffH1Cotangent T N) :
    toHom T N' P (coeffH1Cotangent.mapCoeff P g x) = g.restrictScalars S ∘ₗ toHom T N P x := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun φ ↦ ?_)
  simp

/-- The map `toHom` is natural in the presentation. -/
@[simp]
theorem toHom_map {R' : Type*} [CommRing R'] [Algebra R R'] [Algebra R' S] [IsScalarTower R R' S]
    {P' : Extension.{w'} R' S} (f : P.Hom P') (x : P.coeffH1Cotangent T N) :
    toHom T N P' (coeffH1Cotangent.map T N f x) =
      toHom T N P x ∘ₗ H1DualCotangentComplex.map f := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun φ ↦ ?_)
  simp

/-- The map `toHom` is compatible with the comparison isomorphisms of two formally smooth
presentations. -/
@[simp]
theorem toHom_equivOfFormallySmooth {P' : Extension.{w'} R S} [FormallySmooth R P.Ring]
    [FormallySmooth R P'.Ring] (x : P.coeffH1Cotangent T N) :
    toHom T N P' (equivOfFormallySmooth T N P P' x) =
      toHom T N P x ∘ₗ (H1DualCotangentComplex.equivOfFormallySmooth P' P).toLinearMap := by
  obtain ⟨y, rfl⟩ := (equivOfFormallySmooth T N (Generators.self R S).toExtension P).surjective x
  refine LinearMap.ext fun φ ↦ ?_
  rw [equivOfFormallySmooth_apply P.defaultHom, equivOfFormallySmooth_map _ P'.defaultHom,
    toHom_map, toHom_map, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap,
    H1DualCotangentComplex.map_equivOfFormallySmooth P'.defaultHom P.defaultHom]

variable (T N P) in
/-- **The universal property.** If `I/I²` is finite projective and `S ⊗[P] Ω[P⁄R]` is projective,
then the elements of the kernel of `N ⊗ d` are the linear maps to `N` from the cokernel of the dual
map of `d`. -/
theorem toHom_bijective [Module.Finite S P.Cotangent] [Projective S P.Cotangent]
    [Projective S P.CotangentSpace] : Function.Bijective (toHom T N P) := by
  let e := equivKerLTensor T N P ≪≫ₗ LinearMap.kerEquivOfComp
    (g := P.cotangentComplex.rTensor N) (_root_.TensorProduct.comm S N P.Cotangent)
    (_root_.TensorProduct.comm S N P.CotangentSpace)
    (LinearMap.rTensor_comp_comm P.cotangentComplex).symm
  have he (x : P.coeffH1Cotangent T N) :
      (e x : P.Cotangent ⊗[S] N) = _root_.TensorProduct.comm S N P.Cotangent x.val := by
    simp [e]
  have h (x) :
      toHom T N P x = TauCeti.kerRTensorEquivHomDualCokernel N P.cotangentComplex (e x) := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun φ ↦ ?_)
    simp [he]
  exact (funext h : ⇑(toHom T N P) = _) ▸
    ((TauCeti.kerRTensorEquivHomDualCokernel N P.cotangentComplex).bijective.comp e.bijective)

end coeffH1Cotangent

end Algebra.Extension
