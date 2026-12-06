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
# Generic-ring points of proper schemes on `p`-adic tests

For a `p`-adic test `c : PadicTest p R`, its ring `c.ProdRing = ∀ i, c.Cell i` is a product of
valuation domains in which `p` is a non-zero-divisor, and its generic ring `c.GenericRing` is the
localization `c.ProdRing[1/p]`. Whiskering `TauCeti.PadicTest.algToGeneric` with the scheme-points
functor yields a natural transformation `TauCeti.PadicTest.toGenericRingPoints` from
`c.ProdRing`-points to `c.GenericRing`-points of any `S`-scheme `X` (along `φ : S →+* R`).

Applying the valuative criterion for products of valuation domains
(`AlgebraicGeometry.existsUnique_lift_isLocalization_pi`) shows that `toGenericRingPoints φ X` is a
natural isomorphism whenever `X` is separated and universally closed (in particular, proper) over
`Spec S`.

## Main definitions and results

* `TauCeti.PadicTest.toGenericRingPoints` (`toGenericRingPoints_app`,
  `toGenericRingPoints_app_apply_left`): the natural transformation of scheme-point functors on
  `p`-adic tests from `c.ProdRing`-points to `c.GenericRing`-points induced by `algToGeneric`.
* `TauCeti.PadicTest.algSpec_genericRing_hom`: the structure morphism of `Spec c.GenericRing` over
  `Spec S` factors through `Spec c.ProdRing`.
* `TauCeti.PadicTest.isIso_toGenericRingPoints`: `toGenericRingPoints φ X` is a natural isomorphism
  when `X` is separated and universally closed over `Spec S`.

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

/-- For an `S`-scheme `X` and a ring homomorphism `φ : S →+* R`, the natural transformation from
`c.ProdRing`-points of `X` to `c.GenericRing`-points of `X` induced by `algToGeneric`. -/
noncomputable def toGenericRingPoints {p : ℕ} [Fact p.Prime] {S R : Type u} [CommRing S]
    [CommRing R] (φ : S →+* R) (X : Over (Spec (CommRingCat.of S))) :
    algFunctor (p := p) (R := R) ⋙ CommAlgCat.restrictScalars.{u} φ ⋙
        CategoryTheory.opOp (CommAlgCat.{u} S) ⋙ (TauCeti.CommAlgCat.pointsFunctor S).obj X ⟶
      genericFunctor (p := p) (R := R) ⋙ CommAlgCat.restrictScalars.{u} φ ⋙
        CategoryTheory.opOp (CommAlgCat.{u} S) ⋙ (TauCeti.CommAlgCat.pointsFunctor S).obj X :=
  Functor.whiskerRight (algToGeneric (p := p) (R := R))
    (CommAlgCat.restrictScalars.{u} φ ⋙ CategoryTheory.opOp (CommAlgCat.{u} S) ⋙
      (TauCeti.CommAlgCat.pointsFunctor S).obj X)

@[simp]
theorem toGenericRingPoints_app {p : ℕ} [Fact p.Prime] {S R : Type u} [CommRing S] [CommRing R]
    (φ : S →+* R) (X : Over (Spec (CommRingCat.of S))) (c : PadicTest p R) :
    (toGenericRingPoints (p := p) φ X).app c =
      ((TauCeti.CommAlgCat.pointsFunctor S).obj X).map
        ((CommAlgCat.restrictScalars.{u} φ).map
          ((algToGeneric (p := p) (R := R)).app c)).op.op :=
  (rfl)

/-- On underlying scheme morphisms, `toGenericRingPoints φ X` precomposes a `c.ProdRing`-point of
`X` with `Spec.map (algebraMap c.ProdRing c.GenericRing)`. Not `@[simp]`: `simp` already unfolds the
left-hand side via `toGenericRingPoints_app`, `pointsFunctor_obj_map_apply`, and
`algSpec_map_left`. -/
theorem toGenericRingPoints_app_apply_left {p : ℕ} [Fact p.Prime] {S R : Type u} [CommRing S]
    [CommRing R] (φ : S →+* R) (X : Over (Spec (CommRingCat.of S))) (c : PadicTest p R)
    (y : (algSpec (CommRingCat.of S)).obj
      (op (CommAlgCat.restrictScalarsObj φ (algFunctor.obj c))) ⟶ X) :
    ((toGenericRingPoints (p := p) φ X).app c y).left =
      Spec.map (CommRingCat.ofHom (algebraMap c.ProdRing c.GenericRing)) ≫ y.left := by
  have hc : (algToGeneric (p := p) (R := R)).app c =
      CommAlgCat.ofHom (IsScalarTower.toAlgHom R c.ProdRing c.GenericRing) :=
    CommAlgCat.hom_ext <| AlgHom.ext (algToGeneric_app c)
  rw [toGenericRingPoints_app, TauCeti.CommAlgCat.pointsFunctor_obj_map_apply, Over.comp_left, hc,
    algSpec_map_left]
  -- `algSpec_map_left` leaves the ring map as `Under.Hom.right` of the restricted `CommAlgCat`
  -- morphism, which is definitionally `CommRingCat.ofHom (algebraMap c.ProdRing c.GenericRing)`.
  rfl

/-- The structure morphism of `Spec c.GenericRing` over `Spec S` (along `φ : S →+* R`) factors as
`Spec.map (algebraMap c.ProdRing c.GenericRing)` followed by `Spec.map (c.structureMap.comp φ)`. -/
theorem algSpec_genericRing_hom {p : ℕ} [Fact p.Prime] {S R : Type u} [CommRing S] [CommRing R]
    (φ : S →+* R) (c : PadicTest p R) :
    ((algSpec (CommRingCat.of S)).obj
      (op (CommAlgCat.restrictScalarsObj φ (CommAlgCat.of R c.GenericRing)))).hom =
      Spec.map (CommRingCat.ofHom (algebraMap c.ProdRing c.GenericRing)) ≫
        Spec.map (CommRingCat.ofHom (c.structureMap.comp φ)) := by
  rw [algSpec_obj_hom, ← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext <| RingHom.ext fun s ↦ ?_)
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  rw [CommAlgCat.algebraMap_restrictScalarsObj φ (CommAlgCat.of R c.GenericRing),
    IsScalarTower.algebraMap_apply R c.ProdRing c.GenericRing, algebraMap_prodRing]

/-- For a separated, universally closed `S`-scheme `X` (in particular, any proper `S`-scheme) and
`φ : S →+* R`, the natural map `toGenericRingPoints φ X` from `c.ProdRing`-points to
`c.GenericRing`-points on `p`-adic tests is a natural isomorphism. -/
instance isIso_toGenericRingPoints {p : ℕ} [Fact p.Prime] {S R : Type u} [CommRing S] [CommRing R]
    (φ : S →+* R) (X : Over (Spec (CommRingCat.of S)))
    [IsSeparated X.hom] [UniversallyClosed X.hom] :
    IsIso (toGenericRingPoints (p := p) φ X) := by
  have (c : PadicTest p R) : IsIso ((toGenericRingPoints (p := p) φ X).app c) := by
    refine (isIso_iff_bijective _).mpr ((Function.bijective_iff_existsUnique _).mpr fun z ↦ ?_)
    have (i : c.Index) : IsDomain (c.Cell i) := IsCell.toIsDomain (p := p)
    have (i : c.Index) : ValuationRing (c.Cell i) := IsCell.toValuationRing (p := p)
    -- Unfold the functor composition on `z` to expose `z : algSpec (restrictScalarsObj ...) ⟶ X`.
    dsimp only [Functor.comp_obj, opOp_obj, CommAlgCat.restrictScalars_obj, genericFunctor_obj,
      TauCeti.CommAlgCat.pointsFunctor] at z
    let b : Spec (.of c.ProdRing) ⟶ Spec (.of S) :=
      Spec.map (CommRingCat.ofHom (c.structureMap.comp φ))
    -- `z.left` has domain `(algSpec _).obj (op (restrictScalarsObj φ (.of R c.GenericRing)))`,
    -- which is definitionally `Spec (.of c.GenericRing)`.
    let z' : Spec (.of c.GenericRing) ⟶ X.left := z.left
    have hz : z' ≫ X.hom =
        Spec.map (CommRingCat.ofHom (algebraMap c.ProdRing c.GenericRing)) ≫ b :=
      z.w.trans (algSpec_genericRing_hom φ c)
    obtain ⟨x, ⟨hx_z, hx_f⟩, huniq⟩ : ∃! x : Spec (.of c.ProdRing) ⟶ X.left,
        Spec.map (CommRingCat.ofHom (algebraMap c.ProdRing c.GenericRing)) ≫ x = z' ∧
          x ≫ X.hom = b :=
      existsUnique_lift_isLocalization_pi X.hom (Submonoid.powers (p : c.ProdRing))
        (Submonoid.powers_le.mpr c.natCast_mem_nonZeroDivisors_prodRing)
        c.GenericRing b z' hz
    refine ⟨Over.homMk x hx_f,
      Over.OverMorphism.ext ((toGenericRingPoints_app_apply_left φ X c _).trans hx_z),
      fun y hy ↦ Over.OverMorphism.ext ?_⟩
    exact huniq y.left
      ⟨(toGenericRingPoints_app_apply_left φ X c y).symm.trans (congrArg CommaMorphism.left hy),
        y.w⟩
  exact NatIso.isIso_of_isIso_app _

end TauCeti.PadicTest
