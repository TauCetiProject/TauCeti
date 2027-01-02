/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.LocalProperties.Exactness
import Mathlib.RingTheory.RingHom.LocallyStandardSmooth
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.LinearAlgebra.LinearMap.RegularRestriction
import TauCeti.LinearAlgebra.LinearMap.RestrictScalars
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.RingTheory.Extension.Basic
import TauCeti.RingTheory.Extension.Cotangent.Basic
import TauCeti.RingTheory.Extension.Cotangent.FlatLift
import TauCeti.RingTheory.Extension.Cotangent.Smooth
import TauCeti.RingTheory.Smooth.Lifting
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# The first homology of the naive cotangent complex with coefficients

Let `P → S` be a presentation of an `R`-algebra `S` with kernel `I`, and let `N` be an `S`-module.
This file studies the kernel of `N ⊗[S] I/I² → N ⊗[S] (S ⊗[P] Ω[P⁄R])`, the first homology of the
naive cotangent complex of the presentation with coefficients in `N`. For `N = S` this is Mathlib's
`Algebra.Extension.H1Cotangent` (`Algebra.Extension.coeffH1Cotangent.equivH1Cotangent`). In general
it is not `N ⊗[S] H1Cotangent`.

A homomorphism of presentations, possibly over a map `S → S'`, induces a map of these modules if `N`
is an `S'`-module. The map does not depend on the homomorphism. Two results compute it:

* The homology is the same for all formally smooth presentations of `S`.
* If `S'` is smooth over `S` and both presentations are formally smooth, the map is bijective. So
  for an `S'`-module `N`, the homology of `S` with coefficients in `N` is that of `S'`.

For the second result, suppose first that `S'` is standard smooth over `S`. Then the presentation
`P → S` lifts to a presentation `E → S'` with `E` standard smooth over `P` and with kernel `I E`
(`Algebra.Extension.exists_hom_isStandardSmooth`). The conormal module of `E` is the base change of
`I/I²`, and `S' ⊗ (S ⊗[P] Ω[P⁄R])` is a direct summand of `S' ⊗[E] Ω[E⁄R]`. The general case follows
by localization on `Spec S'`.

## Implementation notes

The coefficients `N` are a module over an `S`-algebra `T`, and the homology is a `T`-submodule of
`N ⊗[S] I/I²`. The underlying set does not depend on `T`
(`Algebra.Extension.coeffH1Cotangent.changeScalars`).

## Main definitions

* `Algebra.Extension.coeffH1Cotangent`: the first homology with coefficients.
* `Algebra.Extension.coeffH1Cotangent.equivKerLTensor`: over `S`, it is the kernel of the
  differential tensored with `N`.
* `Algebra.Extension.coeffH1Cotangent.map`, `Algebra.Extension.coeffH1Cotangent.mapCoeff`: its
  functoriality in the presentation and in the coefficients.
* `Algebra.Extension.coeffH1Cotangent.equivOfFormallySmooth`: the comparison of two formally smooth
  presentations.
* `Algebra.Extension.coeffH1Cotangent.equivH1Cotangent`: the comparison with Mathlib's
  `Algebra.Extension.H1Cotangent`.

## Main results

* `Algebra.Extension.coeffH1Cotangent.map_eq`: the map induced by a homomorphism of presentations
  does not depend on the homomorphism.
* `Algebra.Extension.coeffH1Cotangent.map_bijective_of_smooth`: invariance under smooth maps.
* `Algebra.Extension.finrank_tensor_cotangent_add_finrank_tensor_cotangentSpace`: at a field-valued
  point, the fibres of `I/I²` and `S ⊗[P] Ω[P⁄R]` have the same difference of dimensions for
  formally smooth presentations of `S` and of an étale `S`-algebra.

## References

* The Stacks Project, [Tag 00S0](https://stacks.math.columbia.edu/tag/00S0) (the naive cotangent
  complex) and [Tag 00TL](https://stacks.math.columbia.edu/tag/00TL) (lifting smooth algebras).

The comparison of formally smooth presentations follows Mathlib's
`Algebra.Extension.H1Cotangent.equivOfFormallySmooth`, by Andrew Yang.
-/

public section

noncomputable section

open TensorProduct KaehlerDifferential

namespace Algebra.Extension

universe w w' w''

attribute [local instance] SMulCommClass.of_commMonoid

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T]

section Def

variable (P : Extension.{w} R S) (T) (N : Type*) [AddCommGroup N] [Module S N] [Module T N]
  [IsScalarTower S T N]

/-- The first homology of the naive cotangent complex `I/I² → S ⊗[P] Ω[P⁄R]` of a presentation
`P → S`, with coefficients in `N`: the kernel of `N ⊗ I/I² → N ⊗ (S ⊗[P] Ω[P⁄R])`. -/
def coeffH1Cotangent : Submodule T (N ⊗[S] P.Cotangent) :=
  LinearMap.ker (AlgebraTensorModule.lTensor T N P.cotangentComplex)

variable {P T N}

@[simp]
theorem mem_coeffH1Cotangent {x : N ⊗[S] P.Cotangent} :
    x ∈ P.coeffH1Cotangent T N ↔ P.cotangentComplex.lTensor N x = 0 :=
  Iff.rfl

theorem coeffH1Cotangent_eq_ker :
    P.coeffH1Cotangent T N = LinearMap.ker (AlgebraTensorModule.lTensor T N P.cotangentComplex) :=
  (rfl)

end Def

namespace coeffH1Cotangent

section EquivKer

variable (T) (N : Type*) [AddCommGroup N] [Module S N] [Module T N] [IsScalarTower S T N]
  (P : Extension.{w} R S)

/-- Over `S`, the first homology with coefficients in `N` is the kernel of the `S`-linear map
`N ⊗ I/I² → N ⊗ (S ⊗[P] Ω[P⁄R])`. -/
def equivKerLTensor :
    P.coeffH1Cotangent T N ≃ₗ[S] LinearMap.ker (P.cotangentComplex.lTensor N) :=
  -- The two kernels agree by `AlgebraTensorModule.restrictScalars_lTensor`, which is `rfl`.
  (AlgebraTensorModule.lTensor T N P.cotangentComplex).kerRestrictScalarsEquiv S

@[simp]
theorem coe_equivKerLTensor (x : P.coeffH1Cotangent T N) :
    (equivKerLTensor T N P x : N ⊗[S] P.Cotangent) = x :=
  LinearMap.coe_kerRestrictScalarsEquiv_apply ..

@[simp]
theorem coe_equivKerLTensor_symm (x : LinearMap.ker (P.cotangentComplex.lTensor N)) :
    ((equivKerLTensor T N P).symm x : N ⊗[S] P.Cotangent) = x :=
  LinearMap.coe_kerRestrictScalarsEquiv_symm_apply ..

end EquivKer

section ChangeScalars

variable {P : Extension.{w} R S} {N : Type*} [AddCommGroup N] [Module S N] [Module T N]
  [IsScalarTower S T N] (T' : Type*) [CommRing T'] [Algebra S T'] [Module T' N]
  [IsScalarTower S T' N]

/-- The first homology with coefficients in `N` does not depend on the ring acting on `N`. -/
def changeScalars : P.coeffH1Cotangent T N ≃ₗ[S] P.coeffH1Cotangent T' N :=
  equivKerLTensor T N P ≪≫ₗ (equivKerLTensor T' N P).symm

@[simp]
theorem coe_changeScalars (x : P.coeffH1Cotangent T N) :
    (changeScalars T' x : N ⊗[S] P.Cotangent) = x :=
  (coe_equivKerLTensor_symm ..).trans (coe_equivKerLTensor ..)

@[simp]
theorem changeScalars_symm :
    (changeScalars T' : P.coeffH1Cotangent T N ≃ₗ[S] P.coeffH1Cotangent T' N).symm =
      changeScalars T :=
  (rfl)

@[simp]
theorem changeScalars_changeScalars (x : P.coeffH1Cotangent T N) :
    changeScalars T (changeScalars T' x) = x :=
  (changeScalars T').symm_apply_apply x

end ChangeScalars

section MapCoeff

variable (P : Extension.{w} R S) {N N' : Type*} [AddCommGroup N] [Module S N] [Module T N]
  [IsScalarTower S T N] [AddCommGroup N'] [Module S N'] [Module T N'] [IsScalarTower S T N']

/-- The map of first homology induced by a map of coefficients. -/
def mapCoeff (g : N →ₗ[T] N') : P.coeffH1Cotangent T N →ₗ[T] P.coeffH1Cotangent T N' :=
  (AlgebraTensorModule.rTensor S P.Cotangent g).restrict fun x hx ↦ by
    rw [mem_coeffH1Cotangent] at hx ⊢
    -- As functions, the maps of `AlgebraTensorModule` are `rTensor` and `lTensor`.
    exact (LinearMap.lTensor_rTensor_comm (g.restrictScalars S) P.cotangentComplex x).trans
      (by rw [hx, map_zero])

@[simp]
theorem coe_mapCoeff (g : N →ₗ[T] N') (x : P.coeffH1Cotangent T N) :
    (mapCoeff P g x : N' ⊗[S] P.Cotangent) = (g.restrictScalars S).rTensor P.Cotangent x :=
  (rfl)

@[simp]
theorem mapCoeff_id : mapCoeff P (.id : N →ₗ[T] N) = .id := by
  ext x
  simp

/-- The map induced by a composite map of coefficients is the composite. -/
theorem mapCoeff_comp {N'' : Type*} [AddCommGroup N''] [Module S N''] [Module T N'']
    [IsScalarTower S T N''] (g' : N' →ₗ[T] N'') (g : N →ₗ[T] N') :
    mapCoeff P (g' ∘ₗ g) = mapCoeff P g' ∘ₗ mapCoeff P g := by
  ext x
  simp [LinearMap.rTensor_comp_apply]

/-- The first homology commutes with localization of the coefficients. -/
instance isLocalizedModule_mapCoeff (M : Submonoid T) (g : N →ₗ[T] N') [IsLocalizedModule M g] :
    IsLocalizedModule M (mapCoeff P g) := by
  let g₁ := AlgebraTensorModule.rTensor S P.Cotangent g
  let g₂ := AlgebraTensorModule.rTensor S P.CotangentSpace g
  let d := AlgebraTensorModule.lTensor T N P.cotangentComplex
  let Tₘ := Localization M
  let : Module Tₘ N' := IsLocalizedModule.module M g
  have : IsScalarTower T Tₘ N' := IsLocalizedModule.isScalarTower_module M g
  have : IsScalarTower S Tₘ N' := .to₁₃₄ S T Tₘ N'
  have := LinearMap.toKerLocalized_isLocalizedModule Tₘ M g₁ g₂ d
  -- By definition, `P.coeffH1Cotangent T N'` is the kernel of the differential tensored with `N'`.
  let e : LinearMap.ker (IsLocalizedModule.map M g₁ g₂ d) ≃ₗ[T] P.coeffH1Cotangent T N' :=
    .ofEq _ _ congr(LinearMap.ker $(IsLocalizedModule.map_lTensor ..))
  -- Both maps are by definition the restriction of `g₁` to the kernel of `d`.
  have h : mapCoeff P g = e.toLinearMap ∘ₗ LinearMap.toKerIsLocalized M g₁ g₂ d :=
    LinearMap.ext fun x ↦ Subtype.ext rfl
  rw [h]
  exact .of_linearEquiv M (LinearMap.toKerIsLocalized M g₁ g₂ d) e

end MapCoeff

section Map

variable {R' S' : Type*} [CommRing R'] [CommRing S'] [Algebra R' S'] [Algebra R R']
  [Algebra S S'] [Algebra R S'] [IsScalarTower R R' S'] [Algebra S' T]
  {P : Extension.{w} R S} {P' : Extension.{w'} R' S'}
  (T) (N : Type*) [AddCommGroup N] [Module S N] [Module S' N] [Module T N]
  [IsScalarTower S T N] [IsScalarTower S' T N] [IsScalarTower S S' N]

/-- The map of first homology induced by a homomorphism of presentations. The coefficients are a
module over the algebra `S'` presented by the target. -/
protected def map (f : P.Hom P') : P.coeffH1Cotangent T N →ₗ[T] P'.coeffH1Cotangent T N :=
  (mapOfCompatibleSMul S' S T N P'.Cotangent ∘ₗ
    AlgebraTensorModule.lTensor T N (Cotangent.map f)).restrict fun x hx ↦ by
    rw [mem_coeffH1Cotangent] at hx ⊢
    -- As functions, the maps of `AlgebraTensorModule` and over `T` are those over `S` and `S'`.
    exact (lTensor_cotangentComplex_map N f x).trans (by rw [hx, map_zero, map_zero])

@[simp]
theorem coe_map (f : P.Hom P') (x : P.coeffH1Cotangent T N) :
    (coeffH1Cotangent.map T N f x : N ⊗[S'] P'.Cotangent) =
      mapOfCompatibleSMul S' S T N P'.Cotangent ((Cotangent.map f).lTensor N x) :=
  (rfl)

/-- The map induced by a homomorphism of presentations does not depend on the ring acting on the
coefficients. -/
@[simp]
theorem changeScalars_map (T₀ : Type*) [CommRing T₀] [Algebra S T₀] [Algebra S' T₀] [Module T₀ N]
    [IsScalarTower S T₀ N] [IsScalarTower S' T₀ N] (f : P.Hom P') (x : P.coeffH1Cotangent T N) :
    changeScalars T₀ (coeffH1Cotangent.map T N f x) =
      coeffH1Cotangent.map T₀ N f (changeScalars T₀ x) := by
  refine Subtype.ext ?_
  simp only [coe_changeScalars, coe_map]
  -- The function underlying `mapOfCompatibleSMul` does not depend on the ring of linearity.
  rfl

/-- Bijectivity of the map induced by a homomorphism of presentations does not depend on the ring
acting on the coefficients. -/
theorem map_bijective_of_map_bijective (T₀ : Type*) [CommRing T₀] [Algebra S T₀] [Algebra S' T₀]
    [Module T₀ N] [IsScalarTower S T₀ N] [IsScalarTower S' T₀ N] {f : P.Hom P'}
    (h : Function.Bijective (coeffH1Cotangent.map T₀ N f)) :
    Function.Bijective (coeffH1Cotangent.map T N f) := by
  have hf : changeScalars T₀ ∘ coeffH1Cotangent.map T N f =
      coeffH1Cotangent.map T₀ N f ∘ changeScalars T₀ := funext (changeScalars_map T N T₀ f)
  rw [← (changeScalars T₀).bijective.of_comp_iff', hf]
  exact h.comp (changeScalars T₀).bijective

/-- Two homomorphisms of presentations over the same map `S → S'` induce the same map. -/
theorem map_eq (f g : P.Hom P') :
    coeffH1Cotangent.map T N f = coeffH1Cotangent.map T N g := by
  have := f.isScalarTower
  ext x
  have h : (Cotangent.map f).lTensor N x.val - (Cotangent.map g).lTensor N x.val = 0 := by
    simpa [LinearMap.lTensor_sub, LinearMap.lTensor_comp_apply, mem_coeffH1Cotangent.mp x.property]
      using congr(($(Cotangent.map_sub_map f g)).lTensor N x.val)
  simp [sub_eq_zero.mp h]

/-- The map induced by a homomorphism of presentations is natural in the coefficients. -/
theorem map_mapCoeff {N' : Type*} [AddCommGroup N'] [Module S N'] [Module S' N'] [Module T N']
    [IsScalarTower S T N'] [IsScalarTower S' T N'] [IsScalarTower S S' N'] (f : P.Hom P')
    (g : N →ₗ[T] N') (x : P.coeffH1Cotangent T N) :
    coeffH1Cotangent.map T N' f (mapCoeff P g x) =
      mapCoeff P' g (coeffH1Cotangent.map T N f x) := by
  have h : mapOfCompatibleSMul S' S T N' P'.Cotangent ∘ₗ
      AlgebraTensorModule.lTensor T N' (Cotangent.map f) ∘ₗ
        AlgebraTensorModule.rTensor S P.Cotangent g =
      AlgebraTensorModule.rTensor S' P'.Cotangent g ∘ₗ
        mapOfCompatibleSMul S' S T N P'.Cotangent ∘ₗ
          AlgebraTensorModule.lTensor T N (Cotangent.map f) := by
    ext
    simp
  -- By definition, the maps of first homology are restrictions of the maps in `h`.
  exact Subtype.ext (LinearMap.congr_fun h x)

/-- The map of first homology induced by `f` is bijective if `f` identifies the conormal module of
the target with the base change of that of the source and is injective, after tensoring with `N`, in
degree zero. -/
theorem map_bijective_of_isBaseChange (f : P.Hom P') (h₁ : IsBaseChange S' (Cotangent.map f))
    (h₂ : Function.Injective (mapOfCompatibleSMul S' S T N P'.CotangentSpace ∘ₗ
      AlgebraTensorModule.lTensor T N (CotangentSpace.map f))) :
    Function.Bijective (coeffH1Cotangent.map T N f) := by
  have h : (h₁.cancelBaseChange T N).symm.toLinearMap =
      mapOfCompatibleSMul S' S T N P'.Cotangent ∘ₗ
        AlgebraTensorModule.lTensor T N (Cotangent.map f) := by
    ext
    simp
  have hb := (h₁.cancelBaseChange T N).symm.bijective
  rw [← LinearEquiv.coe_toLinearMap, h] at hb
  -- As functions, the maps of `AlgebraTensorModule` are those of `lTensor_cotangentComplex_map`.
  have hcomm : (mapOfCompatibleSMul S' S T N P'.CotangentSpace ∘ₗ
      AlgebraTensorModule.lTensor T N (CotangentSpace.map f)) ∘ₗ
        AlgebraTensorModule.lTensor T N P.cotangentComplex =
      AlgebraTensorModule.lTensor T N P'.cotangentComplex ∘ₗ
        mapOfCompatibleSMul S' S T N P'.Cotangent ∘ₗ
          AlgebraTensorModule.lTensor T N (Cotangent.map f) :=
    LinearMap.ext fun x ↦ (lTensor_cotangentComplex_map N f x).symm
  let e := LinearMap.kerEquivOfRegular hcomm hb.1 h₂ fun x _ ↦ hb.2 x
  have he : ⇑e = coeffH1Cotangent.map T N f :=
    funext fun x ↦ Subtype.ext <|
      (LinearMap.coe_kerEquivOfRegular_apply ..).trans (coe_map T N f x).symm
  exact he ▸ e.bijective

variable {R'' S'' : Type*} [CommRing R''] [CommRing S''] [Algebra R'' S''] [Algebra R R'']
  [Algebra S S''] [Algebra R S''] [IsScalarTower R R'' S''] [Algebra R' R''] [Algebra S' S'']
  [Algebra R' S''] [IsScalarTower R' R'' S''] [IsScalarTower R R' R''] [IsScalarTower S S' S'']
  [Algebra S'' T] {P'' : Extension.{w''} R'' S''} [Module S'' N] [IsScalarTower S'' T N]
  [IsScalarTower S' S'' N]

/-- The map induced by a composite homomorphism of presentations is the composite. -/
@[simp]
theorem map_comp_apply (f : P.Hom P') (g : P'.Hom P'') (x : P.coeffH1Cotangent T N) :
    haveI : IsScalarTower S S'' N := .to₁₃₄ S S' S'' N
    coeffH1Cotangent.map T N (g.comp f) x =
      coeffH1Cotangent.map T N g (coeffH1Cotangent.map T N f x) := by
  have : IsScalarTower S S'' N := .to₁₃₄ S S' S'' N
  have h : mapOfCompatibleSMul S'' S T N P''.Cotangent ∘ₗ
      AlgebraTensorModule.lTensor T N (Cotangent.map (g.comp f)) =
      (mapOfCompatibleSMul S'' S' T N P''.Cotangent ∘ₗ
        AlgebraTensorModule.lTensor T N (Cotangent.map g)) ∘ₗ
        mapOfCompatibleSMul S' S T N P'.Cotangent ∘ₗ
          AlgebraTensorModule.lTensor T N (Cotangent.map f) := by
    ext
    simp [Cotangent.map_comp]
  -- By definition, the maps of first homology are restrictions of the maps in `h`.
  exact Subtype.ext (LinearMap.congr_fun h x)

end Map

section FormallySmooth

variable (T) (N : Type*) [AddCommGroup N] [Module S N] [Module T N] [IsScalarTower S T N]

/-- For presentations of the same algebra, the induced map is the restriction of `N ⊗ I/I² → N ⊗
I'/I'²`. -/
@[simp high]
theorem coe_map_of_same {R' : Type*} [CommRing R'] [Algebra R R'] [Algebra R' S]
    [IsScalarTower R R' S] {P : Extension.{w} R S} {P' : Extension.{w'} R' S} (f : P.Hom P')
    (x : P.coeffH1Cotangent T N) :
    (coeffH1Cotangent.map T N f x : N ⊗[S] P'.Cotangent) = (Cotangent.map f).lTensor N x := by
  have h : mapOfCompatibleSMul S S T N P'.Cotangent = LinearMap.id := by
    ext
    simp
  rw [coe_map, h, LinearMap.id_apply]

@[simp]
theorem map_id (P : Extension.{w} R S) :
    coeffH1Cotangent.map T N (.id P) = LinearMap.id := by
  ext x
  simp

/-- The first homology with coefficients in `S` is Mathlib's `Algebra.Extension.H1Cotangent`. -/
def equivH1Cotangent (P : Extension.{w} R S) : P.coeffH1Cotangent S S ≃ₗ[S] P.H1Cotangent :=
  -- By definition, `P.H1Cotangent` is the kernel of `P.cotangentComplex`.
  equivKerLTensor S S P ≪≫ₗ LinearMap.kerEquivOfComp (g := P.cotangentComplex)
    (_root_.TensorProduct.lid S P.Cotangent) (_root_.TensorProduct.lid S P.CotangentSpace)
    (LinearMap.ext (LinearMap.lid_lTensor_apply P.cotangentComplex))

@[simp]
theorem val_equivH1Cotangent (P : Extension.{w} R S) (x : P.coeffH1Cotangent S S) :
    (equivH1Cotangent P x).val = _root_.TensorProduct.lid S P.Cotangent x :=
  (LinearMap.coe_kerEquivOfComp_apply ..).trans (congrArg _ (coe_equivKerLTensor S S P x))

/-- The isomorphism `equivH1Cotangent` is natural in the presentation. -/
theorem equivH1Cotangent_map {R' : Type*} [CommRing R'] [Algebra R R'] [Algebra R' S]
    [IsScalarTower R R' S] {P : Extension.{w} R S} {P' : Extension.{w'} R' S} (f : P.Hom P')
    (x : P.coeffH1Cotangent S S) :
    equivH1Cotangent P' (coeffH1Cotangent.map S S f x) =
      H1Cotangent.map f (equivH1Cotangent P x) := by
  refine h1Cotangentι_ext _ _ ?_
  rw [val_equivH1Cotangent, coe_map_of_same]
  exact (LinearMap.lid_lTensor_apply (Cotangent.map f) x.val).trans <|
    (congrArg (Cotangent.map f) (val_equivH1Cotangent P x).symm).trans
      (H1Cotangent.map_apply_coe f _).symm

end FormallySmooth

section FormallySmooth

variable (T) (N : Type*) [AddCommGroup N] [Module S N] [Module T N] [IsScalarTower S T N]

/-- The first homology of `P → S` is that of `P/I² → S`. -/
theorem map_toInfinitesimal_bijective (P : Extension.{w} R S) :
    Function.Bijective (coeffH1Cotangent.map T N P.toInfinitesimal) :=
  map_bijective_of_isBaseChange T N _
    -- The linear map underlying `LinearEquiv.ofBijective f` is by definition `f`.
    (.ofEquiv (.ofBijective _ (Cotangent.map_toInfinitesimal_bijective P)))
    (by
      let e := LinearEquiv.ofBijective _ (CotangentSpace.map_toInfinitesimal_bijective P)
      have h : mapOfCompatibleSMul S S T N P.infinitesimal.CotangentSpace ∘ₗ
          AlgebraTensorModule.lTensor T N (CotangentSpace.map P.toInfinitesimal) =
            (AlgebraTensorModule.congr (.refl T N) e).toLinearMap := by
        ext
        simp [e]
      exact h ▸ (AlgebraTensorModule.congr (.refl T N) e).injective)

variable (P₁ : Extension.{w} R S) (P₂ : Extension.{w'} R S)
  [FormallySmooth R P₁.Ring] [FormallySmooth R P₂.Ring]

/-- Any two formally smooth presentations of `S` have the same first homology with coefficients. -/
def equivOfFormallySmooth : P₁.coeffH1Cotangent T N ≃ₗ[T] P₂.coeffH1Cotangent T N :=
  .ofBijective _ (map_toInfinitesimal_bijective T N P₁) ≪≫ₗ
    .ofLinearMap (coeffH1Cotangent.map T N (P₁.homInfinitesimal P₂))
      (coeffH1Cotangent.map T N (P₂.homInfinitesimal P₁))
      (by ext1 x; rw [LinearMap.comp_apply, ← map_comp_apply, map_eq T N _ (.id _), map_id])
      (by ext1 x; rw [LinearMap.comp_apply, ← map_comp_apply, map_eq T N _ (.id _), map_id]) ≪≫ₗ
    .symm (.ofBijective _ (map_toInfinitesimal_bijective T N P₂))

theorem equivOfFormallySmooth_symm :
    (equivOfFormallySmooth T N P₁ P₂).symm = equivOfFormallySmooth T N P₂ P₁ :=
  (rfl)

variable {T N P₁ P₂}

/-- The isomorphism `equivOfFormallySmooth` is compatible with the maps induced by homomorphisms
from a third presentation, which may present an algebra over which `S` is an algebra. -/
theorem equivOfFormallySmooth_map {R₀ S₀ : Type*} [CommRing R₀] [CommRing S₀] [Algebra R₀ S₀]
    [Algebra R₀ R] [Algebra R₀ S] [IsScalarTower R₀ R S] [Algebra S₀ S] [Module S₀ N]
    [IsScalarTower S₀ S N] [Algebra S₀ T] [IsScalarTower S₀ T N] {P : Extension.{w''} R₀ S₀}
    (f : P.Hom P₁) (g : P.Hom P₂) (x : P.coeffH1Cotangent T N) :
    equivOfFormallySmooth T N P₁ P₂ (coeffH1Cotangent.map T N f x) =
      coeffH1Cotangent.map T N g x := by
  have h := map_eq T N ((P₁.homInfinitesimal P₂).comp (P₁.toInfinitesimal.comp f))
    (P₂.toInfinitesimal.comp g)
  apply (map_toInfinitesimal_bijective T N P₂).injective
  simpa [equivOfFormallySmooth] using congr($h x)

/-- The isomorphism `equivOfFormallySmooth` is induced by any homomorphism of presentations. -/
theorem equivOfFormallySmooth_apply (f : P₁.Hom P₂) (x : P₁.coeffH1Cotangent T N) :
    equivOfFormallySmooth T N P₁ P₂ x = coeffH1Cotangent.map T N f x := by
  simpa using equivOfFormallySmooth_map (.id P₁) f x

/-- The isomorphism `equivOfFormallySmooth` is compatible with the maps induced by homomorphisms to
a third presentation, which may present an `S`-algebra. -/
theorem map_equivOfFormallySmooth {R' S' : Type*} [CommRing R'] [CommRing S'] [Algebra R' S']
    [Algebra R R'] [Algebra S S'] [Algebra R S'] [IsScalarTower R R' S'] [Algebra S' T]
    [Module S' N] [IsScalarTower S' T N] [IsScalarTower S S' N] {Q : Extension.{w''} R' S'}
    (f : P₁.Hom Q) (g : P₂.Hom Q) (x : P₁.coeffH1Cotangent T N) :
    coeffH1Cotangent.map T N g (equivOfFormallySmooth T N P₁ P₂ x) =
      coeffH1Cotangent.map T N f x := by
  obtain ⟨y, rfl⟩ := (equivOfFormallySmooth T N (Generators.self R S).toExtension P₁).surjective x
  have h := map_eq T N (g.comp P₂.defaultHom) (f.comp P₁.defaultHom)
  simpa [equivOfFormallySmooth_apply P₁.defaultHom, equivOfFormallySmooth_map _ P₂.defaultHom]
    using congr($h y)

/-- The isomorphism `equivOfFormallySmooth` is natural in the coefficients. -/
theorem equivOfFormallySmooth_mapCoeff {N' : Type*} [AddCommGroup N'] [Module S N'] [Module T N']
    [IsScalarTower S T N'] (g : N →ₗ[T] N') (x : P₁.coeffH1Cotangent T N) :
    equivOfFormallySmooth T N' P₁ P₂ (mapCoeff P₁ g x) =
      mapCoeff P₂ g (equivOfFormallySmooth T N P₁ P₂ x) := by
  obtain ⟨y, rfl⟩ := (equivOfFormallySmooth T N (Generators.self R S).toExtension P₁).surjective x
  simp only [equivOfFormallySmooth_apply P₁.defaultHom, ← map_mapCoeff,
    equivOfFormallySmooth_map _ P₂.defaultHom]

/-- The isomorphism `equivOfFormallySmooth` does not depend on the ring acting on the
coefficients. -/
@[simp]
theorem changeScalars_equivOfFormallySmooth (T' : Type*) [CommRing T'] [Algebra S T']
    [Module T' N] [IsScalarTower S T' N] (x : P₁.coeffH1Cotangent T N) :
    changeScalars T' (equivOfFormallySmooth T N P₁ P₂ x) =
      equivOfFormallySmooth T' N P₁ P₂ (changeScalars T' x) := by
  obtain ⟨y, rfl⟩ := (equivOfFormallySmooth T N (Generators.self R S).toExtension P₁).surjective x
  simp only [equivOfFormallySmooth_apply P₁.defaultHom, equivOfFormallySmooth_map _ P₂.defaultHom,
    changeScalars_map]

/-- Under `equivH1Cotangent`, the isomorphism `equivOfFormallySmooth` with coefficients in `S`
corresponds to Mathlib's `Algebra.Extension.H1Cotangent.equivOfFormallySmooth`. -/
theorem equivH1Cotangent_equivOfFormallySmooth (x : P₁.coeffH1Cotangent S S) :
    equivH1Cotangent P₂ (equivOfFormallySmooth S S P₁ P₂ x) =
      H1Cotangent.equivOfFormallySmooth P₁ P₂ (equivH1Cotangent P₁ x) := by
  obtain ⟨y, rfl⟩ := (equivOfFormallySmooth S S (Generators.self R S).toExtension P₁).surjective x
  simp only [equivOfFormallySmooth_apply P₁.defaultHom, equivOfFormallySmooth_map _ P₂.defaultHom,
    equivH1Cotangent_map, H1Cotangent.equivOfFormallySmooth_map _ P₂.defaultHom]

variable (T N) in
/-- A homomorphism of formally smooth presentations of the same algebra induces a bijection of the
first homology with coefficients. -/
theorem map_bijective_of_formallySmooth (f : P₁.Hom P₂) :
    Function.Bijective (coeffH1Cotangent.map T N f) :=
  (funext (equivOfFormallySmooth_apply f) : ⇑(equivOfFormallySmooth T N P₁ P₂) = _) ▸
    (equivOfFormallySmooth T N P₁ P₂).bijective

end FormallySmooth

section Smooth

variable {T' : Type*} [CommRing T'] [Algebra R T'] [Algebra S T']

variable [Algebra T' T] (T) (N : Type*) [AddCommGroup N] [Module S N] [Module T' N] [Module T N]
  [IsScalarTower S T N] [IsScalarTower T' T N] [IsScalarTower S T' N]

/-- Let `f : P → E` be a homomorphism of presentations over `S → T'` such that `E` is formally
smooth over `P` and the conormal module of `E` is the base change of that of `P`. Then `P` and `E`
have the same first homology with coefficients in a `T'`-module. -/
theorem map_bijective_of_formallySmooth_of_isBaseChange {P : Extension.{w} R S}
    {E : Extension.{w'} R T'} (f : P.Hom E) (hf : f.toRingHom.FormallySmooth)
    (hbc : IsBaseChange T' (Cotangent.map f)) :
    Function.Bijective (coeffH1Cotangent.map T N f) := by
  refine map_bijective_of_isBaseChange T N f hbc ?_
  obtain ⟨ρ, hρ⟩ := CotangentSpace.exists_retraction_liftBaseChange f hf
  have h : AlgebraTensorModule.cancelBaseChange S T' T N P.CotangentSpace ∘ₗ
      AlgebraTensorModule.lTensor T N ρ ∘ₗ mapOfCompatibleSMul T' S T N E.CotangentSpace ∘ₗ
        AlgebraTensorModule.lTensor T N (CotangentSpace.map f) = LinearMap.id := by
    ext n x
    have hx : ρ (CotangentSpace.map f x) = 1 ⊗ₜ x := by
      simpa using LinearMap.congr_fun hρ (1 ⊗ₜ x)
    simp [hx]
  exact LinearMap.injective_of_comp_eq_id _
    ((AlgebraTensorModule.cancelBaseChange S T' T N _).toLinearMap ∘ₗ
      AlgebraTensorModule.lTensor T N ρ) (by rw [LinearMap.comp_assoc, h])

variable {N}

/-- The case of `map_bijective_of_smooth` for a standard smooth algebra. -/
private theorem map_bijective_of_isStandardSmooth [IsStandardSmooth S T'] {P : Extension.{w} R S}
    {Q : Extension.{w'} R T'} [FormallySmooth R P.Ring] [FormallySmooth R Q.Ring] (f : P.Hom Q) :
    Function.Bijective (coeffH1Cotangent.map T N f) := by
  have := f.isScalarTower
  obtain ⟨E, g, hg, hbc⟩ := P.exists_hom_isStandardSmooth_isBaseChange_cotangentMap (B := T')
  have := g.formallySmooth_ring hg.smooth.formallySmooth
  have h : (coeffH1Cotangent.map T N f : P.coeffH1Cotangent T N → Q.coeffH1Cotangent T N) =
      equivOfFormallySmooth T N E Q ∘ coeffH1Cotangent.map T N g :=
    funext fun x ↦ (equivOfFormallySmooth_map g f x).symm
  rw [h]
  exact (LinearEquiv.bijective _).comp
    (map_bijective_of_formallySmooth_of_isBaseChange T N g hg.smooth.formallySmooth hbc)

/-- **Smooth invariance.** Let `T'` be smooth over `S`, and let `f` be a homomorphism of formally
smooth presentations over `S → T'`. Then `f` induces a bijection of the first homology with
coefficients in any `T'`-module. -/
theorem map_bijective_of_smooth [Smooth S T'] {P : Extension.{w} R S}
    {Q : Extension.{w'} R T'} [FormallySmooth R P.Ring] [FormallySmooth R Q.Ring] (f : P.Hom Q) :
    Function.Bijective (coeffH1Cotangent.map T N f) := by
  refine map_bijective_of_map_bijective T N T' ?_
  obtain ⟨s, hs, hstd⟩ := Smooth.exists_span_eq_top_isStandardSmooth S T'
  let g (r : s) := TensorProduct.mk T' (Localization.Away r.val) N 1
  refine bijective_of_isLocalized_span s hs _ (fun r ↦ mapCoeff P (g r)) _
    (fun r ↦ mapCoeff Q (g r)) _ fun r ↦ ?_
  have : IsStandardSmooth S (Localization.Away r.val) := hstd r r.property
  have h : IsLocalizedModule.map (.powers r.val) (mapCoeff P (g r)) (mapCoeff Q (g r))
      (coeffH1Cotangent.map T' N f) = coeffH1Cotangent.map T' _ f := by
    refine IsLocalizedModule.linearMap_ext (.powers r.val) (mapCoeff P (g r))
      (mapCoeff Q (g r)) ?_
    rw [IsLocalizedModule.map_comp]
    exact LinearMap.ext fun x ↦ (map_mapCoeff T' N f (g r) x).symm
  rw [h]
  refine map_bijective_of_map_bijective T' _ (Localization.Away r.val) ?_
  have : IsStandardSmooth T' (Localization.Away r.val) := .localization_away r.val
  -- Over `T'[1/r]`, compare both sides with a standard smooth lift of `Q`.
  obtain ⟨E, q, hq, -⟩ := Q.exists_hom_isStandardSmooth (T := Localization.Away r.val)
  have := q.formallySmooth_ring hq.smooth.formallySmooth
  have h₁ := map_bijective_of_isStandardSmooth (Localization.Away r.val)
    (N := Localization.Away r.val ⊗[T'] N) (q.comp f)
  have h₂ := map_bijective_of_isStandardSmooth (Localization.Away r.val)
    (N := Localization.Away r.val ⊗[T'] N) q
  have h₃ : (coeffH1Cotangent.map (Localization.Away r.val) _ (q.comp f) : _ → _) =
      coeffH1Cotangent.map (Localization.Away r.val) (Localization.Away r.val ⊗[T'] N) q ∘
        coeffH1Cotangent.map (Localization.Away r.val) _ f :=
    funext (map_comp_apply _ _ f q)
  exact (h₂.of_comp_iff' _).mp (h₃ ▸ h₁)

end Smooth

end coeffH1Cotangent

section Finrank

open Module

variable (F : Type*) [Field F] [Algebra S F]

/-- **The Euler characteristic of the naive cotangent complex at a field-valued point.** At a point
`S → F`, the fibres of `I/I²` and `S ⊗[P] Ω[P⁄R]` have the same difference of dimensions as the
first homology with coefficients in `F` and the fibre of `Ω[S⁄R]`, if the fibres of `I/I²` and
`S ⊗[P] Ω[P⁄R]` are finite-dimensional. -/
theorem finrank_coeffH1Cotangent_add_finrank_tensor_cotangentSpace (P : Extension.{w} R S)
    [Module.Finite F (F ⊗[S] P.Cotangent)] [Module.Finite F (F ⊗[S] P.CotangentSpace)] :
    finrank F (P.coeffH1Cotangent F F) + finrank F (F ⊗[S] P.CotangentSpace) =
      finrank F (F ⊗[S] P.Cotangent) + finrank F (F ⊗[S] Ω[S⁄R]) := by
  let d := AlgebraTensorModule.lTensor F F P.cotangentComplex
  let p := AlgebraTensorModule.lTensor F F P.toKaehler
  have hp : Function.Surjective p := LinearMap.lTensor_surjective F P.toKaehler_surjective
  have hdp : LinearMap.ker p = LinearMap.range d := LinearMap.exact_iff.mp <|
    lTensor_exact F P.exact_cotangentComplex_toKaehler P.toKaehler_surjective
  have h₁ := d.finrank_range_add_finrank_ker
  have h₂ := p.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hp, finrank_top, hdp] at h₂
  have h₃ : P.coeffH1Cotangent F F = LinearMap.ker d := P.coeffH1Cotangent_eq_ker
  rw [h₃]
  lia

/-- **Fibres of conormal modules of two presentations.** Let `S'` be étale over `S`, for
instance `S` itself or a localization `S[1/g]`. At a field-valued point of `S'`, the difference of
the dimensions of the fibres of `I/I²` and `S ⊗[P] Ω[P⁄R]` is the same for a formally smooth
presentation `P₁` of `S` and a formally smooth presentation `P₂` of `S'`. It is sufficient that the
fibre of the differentials for `P₁` and that of the conormal module for `P₂` are finite-dimensional:
then all four fibres are. -/
theorem finrank_tensor_cotangent_add_finrank_tensor_cotangentSpace {S' : Type*} [CommRing S']
    [Algebra R S'] [Algebra S S'] [IsScalarTower R S S'] [Etale S S'] [Algebra S' F]
    [IsScalarTower S S' F] (P₁ : Extension.{w} R S) (P₂ : Extension.{w'} R S')
    [FormallySmooth R P₁.Ring] [FormallySmooth R P₂.Ring]
    [Module.Finite F (F ⊗[S] P₁.CotangentSpace)] [Module.Finite F (F ⊗[S'] P₂.Cotangent)] :
    finrank F (F ⊗[S] P₁.Cotangent) + finrank F (F ⊗[S'] P₂.CotangentSpace) =
      finrank F (F ⊗[S'] P₂.Cotangent) + finrank F (F ⊗[S] P₁.CotangentSpace) := by
  obtain ⟨Q, f, hf⟩ := P₁.exists_hom_smooth (T := S')
  have := f.formallySmooth_ring hf.formallySmooth
  let e : P₁.coeffH1Cotangent F F ≃ₗ[F] P₂.coeffH1Cotangent F F :=
    .ofBijective _ (coeffH1Cotangent.map_bijective_of_smooth F (N := F) f) ≪≫ₗ
      coeffH1Cotangent.equivOfFormallySmooth F F Q P₂
  let eΩ : F ⊗[S] Ω[S⁄R] ≃ₗ[F] F ⊗[S'] Ω[S'⁄R] :=
    (AlgebraTensorModule.cancelBaseChange S S' F F Ω[S⁄R]).symm ≪≫ₗ
      AlgebraTensorModule.congr (.refl F F) (tensorKaehlerEquivOfFormallyEtale R S S')
  -- The first homology and the fibres of the differentials of `S` and `S'` are finite-dimensional.
  -- So both conormal fibres are, and both fibres of `S ⊗[P] Ω[P⁄R]`.
  let d := AlgebraTensorModule.lTensor F F P₁.cotangentComplex
  have : Module.Finite F (LinearMap.ker d) :=
    .equiv (e.symm ≪≫ₗ .ofEq _ _ P₁.coeffH1Cotangent_eq_ker)
  have : Module.Finite F ((F ⊗[S] P₁.Cotangent) ⧸ LinearMap.ker d) :=
    .equiv d.quotKerEquivRange.symm
  have : Module.Finite F (F ⊗[S] P₁.Cotangent) := .of_submodule_quotient (LinearMap.ker d)
  have : Module.Finite F (F ⊗[S] Ω[S⁄R]) :=
    .of_surjective (AlgebraTensorModule.lTensor F F P₁.toKaehler)
      (LinearMap.lTensor_surjective F P₁.toKaehler_surjective)
  have : Module.Finite F (F ⊗[S'] Ω[S'⁄R]) := .equiv eΩ
  have : Module.Finite F (F ⊗[S'] P₂.CotangentSpace) :=
    .of_exact (f := AlgebraTensorModule.lTensor F F P₂.cotangentComplex)
      (g := AlgebraTensorModule.lTensor F F P₂.toKaehler)
      (lTensor_exact F P₂.exact_cotangentComplex_toKaehler P₂.toKaehler_surjective)
      (LinearMap.lTensor_surjective F P₂.toKaehler_surjective)
  have h₁ := P₁.finrank_coeffH1Cotangent_add_finrank_tensor_cotangentSpace F
  have h₂ := P₂.finrank_coeffH1Cotangent_add_finrank_tensor_cotangentSpace F
  rw [e.finrank_eq, eΩ.finrank_eq] at h₁
  lia

end Finrank

end Algebra.Extension
