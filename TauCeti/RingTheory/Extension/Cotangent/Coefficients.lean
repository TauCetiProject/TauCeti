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

end Def

namespace coeffH1Cotangent

section ChangeScalars

variable {P : Extension.{w} R S} {N : Type*} [AddCommGroup N] [Module S N] [Module T N]
  [IsScalarTower S T N] (T' : Type*) [CommRing T'] [Algebra S T'] [Module T' N]
  [IsScalarTower S T' N]

/-- The first homology with coefficients in `N` does not depend on the ring acting on `N`. -/
def changeScalars (x : P.coeffH1Cotangent T N) : P.coeffH1Cotangent T' N :=
  ⟨x, mem_coeffH1Cotangent.mpr (mem_coeffH1Cotangent.mp x.property)⟩

@[simp]
theorem coe_changeScalars (x : P.coeffH1Cotangent T N) :
    (changeScalars T' x : N ⊗[S] P.Cotangent) = x :=
  (rfl)

theorem changeScalars_bijective :
    Function.Bijective (changeScalars T' : P.coeffH1Cotangent T N → P.coeffH1Cotangent T' N) :=
  Function.bijective_iff_has_inverse.mpr ⟨changeScalars T, fun _ ↦ Subtype.ext (by simp),
    fun _ ↦ Subtype.ext (by simp)⟩

end ChangeScalars

section MapCoeff

variable (P : Extension.{w} R S) {N N' : Type*} [AddCommGroup N] [Module S N] [Module T N]
  [IsScalarTower S T N] [AddCommGroup N'] [Module S N'] [Module T N'] [IsScalarTower S T N']

/-- The map of first homology induced by a map of coefficients. -/
def mapCoeff (g : N →ₗ[T] N') : P.coeffH1Cotangent T N →ₗ[T] P.coeffH1Cotangent T N' :=
  (AlgebraTensorModule.rTensor S P.Cotangent g).restrict fun x hx ↦ by
    rw [mem_coeffH1Cotangent] at hx ⊢
    -- As functions, the maps of `AlgebraTensorModule` are `rTensor` and `lTensor`.
    have h := (LinearMap.lTensor_comp_rTensor (f := g.restrictScalars S)
      (g := P.cotangentComplex)).trans (LinearMap.rTensor_comp_lTensor ..).symm
    exact (LinearMap.congr_fun h x).trans (by rw [LinearMap.comp_apply, hx, map_zero])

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
  let : Module Tₘ N' := (IsLocalizedModule.iso M g).symm.toAddEquiv.module Tₘ
  have : IsScalarTower T Tₘ N' := (IsLocalizedModule.iso M g).symm.isScalarTower Tₘ
  have : IsScalarTower S Tₘ N' := .of_algebraMap_smul fun r x ↦ by
    rw [IsScalarTower.algebraMap_apply S T Tₘ, algebraMap_smul, algebraMap_smul]
  have := LinearMap.toKerLocalized_isLocalizedModule Tₘ M g₁ g₂ d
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

omit [Algebra S' T] [Module T N] [IsScalarTower S T N] [IsScalarTower S' T N] in
/-- The map of naive cotangent complexes induced by a homomorphism, with coefficients. -/
private theorem lTensor_cotangentComplex_map (f : P.Hom P') (x : N ⊗[S] P.Cotangent) :
    P'.cotangentComplex.lTensor N
        (mapOfCompatibleSMul S' S S' N P'.Cotangent ((Cotangent.map f).lTensor N x)) =
      mapOfCompatibleSMul S' S S' N P'.CotangentSpace
        ((CotangentSpace.map f).lTensor N (P.cotangentComplex.lTensor N x)) := by
  induction x with
  | tmul n m => simp [CotangentSpace.map_cotangentComplex]
  | add x y hx hy => simp only [map_add, hx, hy]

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
theorem changeScalars_map (T₀ : Type*) [CommRing T₀] [Algebra S T₀] [Algebra S' T₀] [Module T₀ N]
    [IsScalarTower S T₀ N] [IsScalarTower S' T₀ N] (f : P.Hom P') (x : P.coeffH1Cotangent T N) :
    changeScalars T₀ (coeffH1Cotangent.map T N f x) =
      coeffH1Cotangent.map T₀ N f (changeScalars T₀ x) := by
  refine Subtype.ext ?_
  rw [coe_changeScalars, coe_map, coe_map, coe_changeScalars]
  -- The function underlying `mapOfCompatibleSMul` does not depend on the ring of linearity.
  rfl

/-- Bijectivity of the map induced by a homomorphism of presentations does not depend on the ring
acting on the coefficients. -/
theorem map_bijective_of_changeScalars (T₀ : Type*) [CommRing T₀] [Algebra S T₀] [Algebra S' T₀]
    [Module T₀ N] [IsScalarTower S T₀ N] [IsScalarTower S' T₀ N] {f : P.Hom P'}
    (h : Function.Bijective (coeffH1Cotangent.map T₀ N f)) :
    Function.Bijective (coeffH1Cotangent.map T N f) := by
  have hf : changeScalars T₀ ∘ coeffH1Cotangent.map T N f =
      coeffH1Cotangent.map T₀ N f ∘ changeScalars T₀ := funext (changeScalars_map T N T₀ f)
  rw [← (changeScalars_bijective T₀).of_comp_iff', hf]
  exact h.comp (changeScalars_bijective T₀)

/-- Two homomorphisms of presentations over the same map `S → S'` induce the same map. -/
theorem map_eq [IsScalarTower R S S'] (f g : P.Hom P') :
    coeffH1Cotangent.map T N f = coeffH1Cotangent.map T N g := by
  ext x
  rw [← sub_eq_zero, coe_map, coe_map, ← map_sub, ← LinearMap.sub_apply, ← LinearMap.lTensor_sub,
    Cotangent.map_sub_map, LinearMap.lTensor_comp, LinearMap.comp_apply,
    mem_coeffH1Cotangent.mp x.property, map_zero, map_zero]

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

variable {R'' S'' : Type*} [CommRing R''] [CommRing S''] [Algebra R'' S''] [Algebra R R'']
  [Algebra S S''] [Algebra R S''] [IsScalarTower R R'' S''] [Algebra R' R''] [Algebra S' S'']
  [Algebra R' S''] [IsScalarTower R' R'' S''] [IsScalarTower R R' R''] [IsScalarTower S S' S'']
  [Algebra S'' T] {P'' : Extension.{w''} R'' S''} [Module S'' N] [IsScalarTower S'' T N]
  [IsScalarTower S S'' N] [IsScalarTower S' S'' N]

/-- The map induced by a composite homomorphism of presentations is the composite. -/
theorem map_comp_apply (f : P.Hom P') (g : P'.Hom P'') (x : P.coeffH1Cotangent T N) :
    coeffH1Cotangent.map T N (g.comp f) x =
      coeffH1Cotangent.map T N g (coeffH1Cotangent.map T N f x) := by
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
theorem coe_map_of_same {P : Extension.{w} R S} {P' : Extension.{w'} R S} (f : P.Hom P')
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
  (_root_.TensorProduct.lid S P.Cotangent).ofSubmodules _ (LinearMap.ker P.cotangentComplex) <| by
    ext x
    rw [Submodule.mem_map_equiv, mem_coeffH1Cotangent, LinearMap.mem_ker,
      ← (_root_.TensorProduct.lid S P.CotangentSpace).map_eq_zero_iff]
    simp

@[simp]
theorem val_equivH1Cotangent (P : Extension.{w} R S) (x : P.coeffH1Cotangent S S) :
    (equivH1Cotangent P x).val = _root_.TensorProduct.lid S P.Cotangent x :=
  (rfl)

/-- The isomorphism `equivH1Cotangent` is natural in the presentation. -/
theorem equivH1Cotangent_map {P : Extension.{w} R S} {P' : Extension.{w'} R S} (f : P.Hom P')
    (x : P.coeffH1Cotangent S S) :
    equivH1Cotangent P' (coeffH1Cotangent.map S S f x) =
      H1Cotangent.map f (equivH1Cotangent P x) := by
  have h : (_root_.TensorProduct.lid S P'.Cotangent).toLinearMap ∘ₗ (Cotangent.map f).lTensor S =
      Cotangent.map f ∘ₗ (_root_.TensorProduct.lid S P.Cotangent).toLinearMap := by
    ext
    simp
  refine h1Cotangentι_ext _ _ ?_
  rw [val_equivH1Cotangent, coe_map_of_same]
  exact (LinearMap.congr_fun h x.val).trans <|
    (congrArg (Cotangent.map f) (val_equivH1Cotangent P x).symm).trans
      (H1Cotangent.map_apply_coe f _).symm

end FormallySmooth

section Bijective

variable {S' : Type*} [CommRing S'] [Algebra R S'] [Algebra S S'] [Algebra S' T]
  {P : Extension.{w} R S} {P' : Extension.{w'} R S'}
  (T) (N : Type*) [AddCommGroup N] [Module S N] [Module S' N] [Module T N]
  [IsScalarTower S T N] [IsScalarTower S' T N] [IsScalarTower S S' N]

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
  -- By definition, `coeffH1Cotangent.map` is the restriction of the map in `h`.
  refine ⟨fun x y hxy ↦ Subtype.ext (hb.1 congr($(hxy).val)), fun ⟨y, hy⟩ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hb.2 y
  refine ⟨⟨x, mem_coeffH1Cotangent.mpr (h₂ ?_)⟩, rfl⟩
  rw [map_zero]
  -- As functions, the maps in `h₂` are those of `lTensor_cotangentComplex_map`.
  exact (lTensor_cotangentComplex_map N f x).symm.trans (mem_coeffH1Cotangent.mp hy)

end Bijective

section FormallySmooth

variable (T) (N : Type*) [AddCommGroup N] [Module S N] [Module T N] [IsScalarTower S T N]

/-- The first homology of `P → S` is that of `P/I² → S`. -/
theorem map_toInfinitesimal_bijective (P : Extension.{w} R S) :
    Function.Bijective (coeffH1Cotangent.map T N P.toInfinitesimal) :=
  map_bijective_of_isBaseChange T N _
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

@[simp]
theorem equivOfFormallySmooth_symm :
    (equivOfFormallySmooth T N P₁ P₂).symm = equivOfFormallySmooth T N P₂ P₁ :=
  (rfl)

variable {T N P₁ P₂}

/-- The isomorphism `equivOfFormallySmooth` is compatible with the maps induced by homomorphisms
from a third presentation, which may present an algebra over which `S` is an algebra. -/
theorem equivOfFormallySmooth_map {S₀ : Type*} [CommRing S₀] [Algebra R S₀] [Algebra S₀ S]
    [IsScalarTower R S₀ S] [Module S₀ N] [IsScalarTower S₀ S N] [Algebra S₀ T]
    [IsScalarTower S₀ T N] {P : Extension.{w''} R S₀} (f : P.Hom P₁) (g : P.Hom P₂)
    (x : P.coeffH1Cotangent T N) :
    equivOfFormallySmooth T N P₁ P₂ (coeffH1Cotangent.map T N f x) =
      coeffH1Cotangent.map T N g x := by
  refine (LinearEquiv.symm_apply_eq _).mpr ?_
  -- The other two factors of `equivOfFormallySmooth` are by definition the maps induced by
  -- homomorphisms of presentations.
  change coeffH1Cotangent.map T N (P₁.homInfinitesimal P₂)
    (coeffH1Cotangent.map T N P₁.toInfinitesimal (coeffH1Cotangent.map T N f x)) =
      coeffH1Cotangent.map T N P₂.toInfinitesimal (coeffH1Cotangent.map T N g x)
  rw [← map_comp_apply, ← map_comp_apply, ← map_comp_apply, map_eq]

/-- The isomorphism `equivOfFormallySmooth` is induced by any homomorphism of presentations. -/
theorem equivOfFormallySmooth_apply (f : P₁.Hom P₂) (x : P₁.coeffH1Cotangent T N) :
    equivOfFormallySmooth T N P₁ P₂ x = coeffH1Cotangent.map T N f x := by
  simpa using equivOfFormallySmooth_map (.id P₁) f x

variable (T N) in
/-- A homomorphism of formally smooth presentations of the same algebra induces a bijection of the
first homology with coefficients. -/
theorem map_bijective_of_formallySmooth (f : P₁.Hom P₂) :
    Function.Bijective (coeffH1Cotangent.map T N f) :=
  (funext (equivOfFormallySmooth_apply f) : ⇑(equivOfFormallySmooth T N P₁ P₂) = _) ▸
    (equivOfFormallySmooth T N P₁ P₂).bijective

end FormallySmooth

section Smooth

variable {T' : Type*} [CommRing T'] [Algebra R T'] [Algebra S T'] [IsScalarTower R S T']

variable [Algebra T' T] (T) (N : Type*) [AddCommGroup N] [Module S N] [Module T' N] [Module T N]
  [IsScalarTower S T N] [IsScalarTower T' T N] [IsScalarTower S T' N]

/-- Let `f : P → E` be a homomorphism of presentations over `S → T'` such that `E` is smooth over
`P` and the kernel of `E` is extended from that of `P`. Then `P` and `E` have the same first
homology with coefficients in a `T'`-module. -/
theorem map_bijective_of_smooth_of_ker_eq_map {P : Extension.{w} R S} {E : Extension.{w} R T'}
    (f : P.Hom E) (hf : f.toRingHom.Smooth) (hker : E.ker = P.ker.map f.toRingHom) :
    Function.Bijective (coeffH1Cotangent.map T N f) := by
  let := f.toRingHom.toAlgebra
  have : Smooth P.Ring E.Ring := hf
  have halg : algebraMap P.Ring E.Ring = f.toRingHom := rfl
  apply map_bijective_of_isBaseChange
  · exact f.isBaseChange_cotangentMap_of_flat_of_ker_eq_map halg hker
  · obtain ⟨ρ, hρ⟩ := CotangentSpace.exists_retraction_liftBaseChange f hf.formallySmooth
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
  obtain ⟨E, g, hg, hker⟩ := P.exists_hom_isStandardSmooth (T := T')
  have := g.formallySmooth_ring hg.smooth.formallySmooth
  have h : (coeffH1Cotangent.map T N f : P.coeffH1Cotangent T N → Q.coeffH1Cotangent T N) =
      equivOfFormallySmooth T N E Q ∘ coeffH1Cotangent.map T N g :=
    funext fun x ↦ (equivOfFormallySmooth_map g f x).symm
  rw [h]
  exact (LinearEquiv.bijective _).comp (map_bijective_of_smooth_of_ker_eq_map T N g
    hg.smooth hker)

/-- **Smooth invariance.** Let `T'` be smooth over `S`, and let `f` be a homomorphism of formally
smooth presentations over `S → T'`. Then `f` induces a bijection of the first homology with
coefficients in any `T'`-module. -/
theorem map_bijective_of_smooth [Smooth S T'] {P : Extension.{w} R S}
    {Q : Extension.{w'} R T'} [FormallySmooth R P.Ring] [FormallySmooth R Q.Ring] (f : P.Hom Q) :
    Function.Bijective (coeffH1Cotangent.map T N f) := by
  refine map_bijective_of_changeScalars T N T' ?_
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
  refine map_bijective_of_changeScalars T' _ (Localization.Away r.val) ?_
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

end Algebra.Extension
