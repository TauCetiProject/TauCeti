/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Basic
public import TauCeti.RingTheory.Perfectoid.PadicTest.Basic
import TauCeti.AlgebraicGeometry.ValuativeCriterion.Pi

/-!
# Generic-fibre points of proper schemes on `p`-adic tests

For a `p`-adic test `c : PadicTest p R`, its ring `c.ProdRing = ∀ i, c.Cell i` is a product of
valuation domains in which `p ≠ 0`, and its generic ring `c.GenericRing` is the localization
`c.ProdRing[1/p]`. Applying the valuative criterion for products of valuation domains
(`AlgebraicGeometry.existsUnique_lift_isLocalization_pi`) shows that for any separated, universally
closed (in particular, proper) morphism of schemes `f : X ⟶ Y`, restriction along
`Spec c.GenericRing ⟶ Spec c.ProdRing` is a bijection on points of `X` over a fixed
`c.ProdRing`-point of `Y`.

Packaging the localization maps `c.ProdRing →ₐ[R] c.GenericRing` as a natural transformation
`TauCeti.PadicTest.algToGeneric : algFunctor ⟶ genericFunctor` yields a natural transformation
`TauCeti.PadicTest.toGenericPoints` from `c.ProdRing`-points to `c.GenericRing`-points of any
`S`-scheme `X` (along `φ : S →+* R`), which is a natural isomorphism whenever `X` is separated and
universally closed over `Spec S`.

## Main definitions and results

* `TauCeti.PadicTest.powers_p_le_nonZeroDivisors`: powers of `p` in `c.ProdRing` are
  non-zero-divisors.
* `TauCeti.PadicTest.algToGeneric` (`algToGeneric_app`, `algToGeneric_app_apply`): the natural
  transformation `algFunctor ⟶ genericFunctor` given by `algebraMap c.ProdRing c.GenericRing`.
* `TauCeti.PadicTest.existsUnique_lift_genericRing` and
  `TauCeti.PadicTest.bijective_generic_points`: for a separated, universally closed morphism
  `f : X ⟶ Y`, restriction from `c.ProdRing`-points to `c.GenericRing`-points over a fixed point of
  `Y` is bijective.
* `TauCeti.PadicTest.toGenericPoints` (`toGenericPoints_app_apply`) and
  `TauCeti.PadicTest.isIso_toGenericPoints`: the natural transformation of scheme-point functors
  on `p`-adic tests induced by `algToGeneric`, which is an isomorphism when `X` is separated and
  universally closed over `Spec S`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/Primitive/ComparisonTheorem.lean`
(`New.Variety.PadicTest.bijective_generic_points`, `New.Variety.toGenericPoints`).
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Opposite

namespace TauCeti.PadicTest

/-- Powers of `p` in `c.ProdRing` are non-zero-divisors, since `p ≠ 0` in every cell domain
`c.Cell i`. -/
theorem powers_p_le_nonZeroDivisors {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    (c : PadicTest p R) : Submonoid.powers (p : c.ProdRing) ≤ nonZeroDivisors c.ProdRing := by
  refine Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_left.mpr fun x hx ↦ funext fun i ↦ ?_)
  have hpi : (p : c.Cell i) ≠ 0 := IsCell.p_ne_zero (p := p) (V := c.Cell i)
  have hi : (p : c.Cell i) * x i = 0 := congrFun hx i
  exact (mul_eq_zero.mp hi).resolve_left hpi

/-- The natural transformation `algFunctor ⟶ genericFunctor` sending each `p`-adic test `c` to the
localization map `c.ProdRing →ₐ[R] c.GenericRing`. -/
noncomputable def algToGeneric (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] :
    algFunctor (p := p) (R := R) ⟶ genericFunctor (p := p) (R := R) where
  app c := CommAlgCat.ofHom (IsScalarTower.toAlgHom R c.ProdRing c.GenericRing)
  naturality _ _ f := CommAlgCat.hom_ext <| AlgHom.ext fun x ↦
    (genericRingMap_algebraMap (c := _) f x).symm

@[simp]
theorem algToGeneric_app (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] (c : PadicTest p R) :
    (algToGeneric p R).app c =
      CommAlgCat.ofHom (IsScalarTower.toAlgHom R c.ProdRing c.GenericRing) := by
  rfl

theorem algToGeneric_app_apply (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]
    (c : PadicTest p R) (x : c.ProdRing) :
    (algToGeneric p R).app c x = algebraMap c.ProdRing c.GenericRing x := by
  rfl

/-- For a separated, universally closed morphism `f : X ⟶ Y` (in particular, any proper morphism)
and a `c.ProdRing`-point `b` of `Y`, every `c.GenericRing`-point of `X` over the restriction of `b`
extends uniquely to a `c.ProdRing`-point of `X` over `b`. -/
theorem existsUnique_lift_genericRing {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    (c : PadicTest p R) {X Y : Scheme.{u}} (f : X ⟶ Y) [IsSeparated f] [UniversallyClosed f]
    (b : Spec (.of c.ProdRing) ⟶ Y) (z : Spec (.of c.GenericRing) ⟶ X)
    (hz : z ≫ f = Spec.map (CommRingCat.ofHom (algebraMap c.ProdRing c.GenericRing)) ≫ b) :
    ∃! x : Spec (.of c.ProdRing) ⟶ X,
      Spec.map (CommRingCat.ofHom (algebraMap c.ProdRing c.GenericRing)) ≫ x = z ∧ x ≫ f = b := by
  have (i : c.Index) : IsDomain (c.Cell i) := IsCell.toIsDomain (p := p)
  have (i : c.Index) : ValuationRing (c.Cell i) := IsCell.toValuationRing (p := p)
  exact existsUnique_lift_isLocalization_pi f (Submonoid.powers (p : c.ProdRing))
    (powers_p_le_nonZeroDivisors c) c.GenericRing b z hz

/-- For a separated, universally closed morphism `f : X ⟶ Y` (in particular, any proper morphism),
restriction along `Spec c.GenericRing ⟶ Spec c.ProdRing` is a bijection on `X`-points over a fixed
`c.ProdRing`-point `b` of `Y`. -/
theorem bijective_generic_points {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    (c : PadicTest p R) {X Y : Scheme.{u}} (f : X ⟶ Y) [IsSeparated f] [UniversallyClosed f]
    (b : Spec (.of c.ProdRing) ⟶ Y) :
    Function.Bijective fun x : { x : Spec (.of c.ProdRing) ⟶ X // x ≫ f = b } ↦
      (⟨Spec.map (CommRingCat.ofHom (algebraMap c.ProdRing c.GenericRing)) ≫ x.val,
        by rw [Category.assoc, x.property]⟩ : { z : Spec (.of c.GenericRing) ⟶ X //
          z ≫ f = Spec.map (CommRingCat.ofHom (algebraMap c.ProdRing c.GenericRing)) ≫ b }) := by
  have (i : c.Index) : IsDomain (c.Cell i) := IsCell.toIsDomain (p := p)
  have (i : c.Index) : ValuationRing (c.Cell i) := IsCell.toValuationRing (p := p)
  exact bijective_restrict_isLocalization_pi f (Submonoid.powers (p : c.ProdRing))
    (powers_p_le_nonZeroDivisors c) c.GenericRing b

/-- For an `S`-scheme `X` and a ring homomorphism `φ : S →+* R`, the natural transformation from
`c.ProdRing`-points of `X` to `c.GenericRing`-points of `X` induced by `algToGeneric`. -/
noncomputable def toGenericPoints {p : ℕ} [Fact p.Prime] {S R : Type u} [CommRing S] [CommRing R]
    (φ : S →+* R) (X : Over (Spec (CommRingCat.of S))) :
    algFunctor (p := p) (R := R) ⋙ CommAlgCat.restrictScalars.{u} φ ⋙
        CategoryTheory.opOp (CommAlgCat.{u} S) ⋙ (TauCeti.CommAlgCat.pointsFunctor S).obj X ⟶
      genericFunctor (p := p) (R := R) ⋙ CommAlgCat.restrictScalars.{u} φ ⋙
        CategoryTheory.opOp (CommAlgCat.{u} S) ⋙ (TauCeti.CommAlgCat.pointsFunctor S).obj X :=
  Functor.whiskerRight (algToGeneric p R)
    (CommAlgCat.restrictScalars.{u} φ ⋙ CategoryTheory.opOp (CommAlgCat.{u} S) ⋙
      (TauCeti.CommAlgCat.pointsFunctor S).obj X)

theorem toGenericPoints_app_apply {p : ℕ} [Fact p.Prime] {S R : Type u} [CommRing S] [CommRing R]
    (φ : S →+* R) (X : Over (Spec (CommRingCat.of S))) (c : PadicTest p R)
    (x : (algSpec (CommRingCat.of S)).obj
      (op (CommAlgCat.restrictScalarsObj φ (algFunctor.obj c))) ⟶ X) :
    (toGenericPoints (p := p) φ X).app c x =
      (algSpec (CommRingCat.of S)).map
        (CommAlgCat.restrictScalars.{u} φ |>.map ((algToGeneric p R).app c)).op ≫ x :=
  (rfl)

/-- For a separated, universally closed `S`-scheme `X` (in particular, any proper `S`-scheme) and
`φ : S →+* R`, the natural map `toGenericPoints φ X` from `c.ProdRing`-points to
`c.GenericRing`-points on `p`-adic tests is a natural isomorphism. -/
instance isIso_toGenericPoints {p : ℕ} [Fact p.Prime] {S R : Type u} [CommRing S] [CommRing R]
    (φ : S →+* R) (X : Over (Spec (CommRingCat.of S)))
    [IsSeparated X.hom] [UniversallyClosed X.hom] :
    IsIso (toGenericPoints (p := p) φ X) := by
  have (c : PadicTest p R) : IsIso ((toGenericPoints (p := p) φ X).app c) := by
    refine (isIso_iff_bijective _).mpr ((Function.bijective_iff_existsUnique _).mpr fun z ↦ ?_)
    let b : Spec (.of c.ProdRing) ⟶ Spec (.of S) :=
      Spec.map (CommRingCat.ofHom (c.structureMap.comp φ))
    have hz : z.left ≫ X.hom =
        Spec.map (CommRingCat.ofHom (algebraMap c.ProdRing c.GenericRing)) ≫ b := by
      refine z.w.trans ?_
      rw [← Spec.map_comp]
      rfl
    obtain ⟨x, ⟨hx_z, hx_f⟩, huniq⟩ := existsUnique_lift_genericRing c X.hom b z.left hz
    refine ⟨Over.homMk x hx_f, Over.OverMorphism.ext hx_z, fun y hy ↦ Over.OverMorphism.ext ?_⟩
    exact huniq y.left ⟨congrArg CommaMorphism.left hy, y.w⟩
  exact NatIso.isIso_of_isIso_app _

end TauCeti.PadicTest
