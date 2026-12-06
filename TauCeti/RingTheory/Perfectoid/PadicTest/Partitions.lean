/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Partitions
public import TauCeti.RingTheory.Perfectoid.PadicTest.Quotient

import TauCeti.RingTheory.Localization.Prod
import TauCeti.RingTheory.Perfectoid.PreTilt.Pi

/-!
# Partitions and binary-product preservation on `p`-adic tests

Combines universal idempotent quotients of `p`-adic tests (`TauCeti.PadicTest.exists_quotient`)
with binary-product preservation of tilting (`PreTilt.bijective_prod_map`), Witt vectors
(`WittVector.bijective_prod_map`), and localization (`IsLocalization.Away.bijective_prod_map`) to
establish `CategoryTheory.HasPartitions` for the underlying ring functor, the tilt functor, and
the generic-ring functor `S ↦ S[1/p]` on `p`-adic tests.

## Main results

* `TauCeti.PadicTest.bijective_prod_tilt`: if maps of `p`-adic tests `π₁ : c ⟶ d₁`,
  `π₂ : c ⟶ d₂` identify `c.ProdRing` with `d₁.ProdRing × d₂.ProdRing`, then their tilts identify
  `c.TiltRing` with `d₁.TiltRing × d₂.TiltRing`.
* `TauCeti.PadicTest.bijective_prod_wittVector_tilt`: the corresponding binary-product
  identification for `WittVector p c.TiltRing`.
* `TauCeti.PadicTest.bijective_prod_genericRing`: the corresponding binary-product identification
  for `c.GenericRing = c.ProdRing[1/p]`.
* `TauCeti.PadicTest.hasPartitions_ringFunctor`: `PadicTest.ringFunctor` has partitions.
* `TauCeti.PadicTest.hasPartitions_tilt`: `PadicTest.tilt` has partitions along
  `PadicTest.ringFunctor`.
* `TauCeti.PadicTest.hasPartitions_genericFunctor`: `PadicTest.genericFunctor` has partitions along
  `PadicTest.ringFunctor`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
`src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` (`New.Variety.bijective_prod_tilt`,
`New.Variety.hasPartitions_periodAlg`) and `src/Lib/PadicComparison/HodgeTate/Map.lean`
(`New.Variety.hasPartitions_genericCoeff`).
-/

public section

universe u

open CategoryTheory

namespace TauCeti.PadicTest

/-- If maps of `p`-adic tests `π₁ : c.ProdRing →ₐ[R] d₁.ProdRing` and
`π₂ : c.ProdRing →ₐ[R] d₂.ProdRing` identify `c.ProdRing` with `d₁.ProdRing × d₂.ProdRing`, then
their tilts identify `c.TiltRing` with `d₁.TiltRing × d₂.TiltRing`. -/
theorem bijective_prod_tilt {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [Fact ¬IsUnit (p : R)] {c d₁ d₂ : PadicTest p R} (π₁ : c.ProdRing →ₐ[R] d₁.ProdRing)
    (π₂ : c.ProdRing →ₐ[R] d₂.ProdRing)
    (hπ : Function.Bijective fun x : c.ProdRing ↦ (π₁ x, π₂ x)) :
    Function.Bijective fun x : c.TiltRing ↦
      (tiltAlgHom (c := c) π₁ x, tiltAlgHom (c := c) π₂ x) := by
  have h1 : ∀ x, tiltAlgHom (c := c) π₁ x = PreTilt.map p π₁.toRingHom x :=
    RingHom.congr_fun (coe_tiltAlgHom (c := c) π₁)
  have h2 : ∀ x, tiltAlgHom (c := c) π₂ x = PreTilt.map p π₂.toRingHom x :=
    RingHom.congr_fun (coe_tiltAlgHom (c := c) π₂)
  simpa only [h1, h2] using PreTilt.bijective_prod_map π₁.toRingHom π₂.toRingHom hπ

/-- If maps of `p`-adic tests `π₁ : c.ProdRing →ₐ[R] d₁.ProdRing` and
`π₂ : c.ProdRing →ₐ[R] d₂.ProdRing` identify `c.ProdRing` with `d₁.ProdRing × d₂.ProdRing`, then
the induced maps on `WittVector p` of their tilts identify `WittVector p c.TiltRing` with
`WittVector p d₁.TiltRing × WittVector p d₂.TiltRing`. -/
theorem bijective_prod_wittVector_tilt {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [Fact ¬IsUnit (p : R)] {c d₁ d₂ : PadicTest p R} (π₁ : c.ProdRing →ₐ[R] d₁.ProdRing)
    (π₂ : c.ProdRing →ₐ[R] d₂.ProdRing)
    (hπ : Function.Bijective fun x : c.ProdRing ↦ (π₁ x, π₂ x)) :
    Function.Bijective fun x : WittVector p c.TiltRing ↦
      (WittVector.map (tiltAlgHom (c := c) π₁).toRingHom x,
        WittVector.map (tiltAlgHom (c := c) π₂).toRingHom x) :=
  WittVector.bijective_prod_map (tiltAlgHom (c := c) π₁).toRingHom
    (tiltAlgHom (c := c) π₂).toRingHom (bijective_prod_tilt π₁ π₂ hπ)

/-- The underlying ring functor of `p`-adic tests has partitions. -/
theorem hasPartitions_ringFunctor (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] :
    HasPartitions (ringFunctor (p := p) (R := R))
      (ringFunctor (p := p) (R := R) ⋙ forget₂ CommRingCat.{u} RingCat.{u} ⋙
        forget₂ RingCat.{u} AddCommGrpCat.{u}) where
  exists_quotient {c e} he h1 := c.exists_quotient e he h1
  bijective_prod _ _ hπ :=
    -- `forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat` preserves underlying maps
    -- definitionally, so `hπ` is already the required bijectivity on `AddCommGrpCat`.
    hπ

/-- Tilting on `p`-adic tests has partitions along `PadicTest.ringFunctor`. -/
theorem hasPartitions_tilt (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]
    [Fact ¬IsUnit (p : R)] :
    HasPartitions (ringFunctor (p := p) (R := R))
      (tilt (p := p) (R := R) ⋙
        forget₂ (CommAlgCat.{u} (PreTilt R p)) (AlgCat.{u} (PreTilt R p)) ⋙
        forget₂ (AlgCat.{u} (PreTilt R p)) (ModuleCat.{u} (PreTilt R p)) ⋙
        forget₂ (ModuleCat.{u} (PreTilt R p)) AddCommGrpCat.{u}) where
  exists_quotient := (hasPartitions_ringFunctor p R).exists_quotient
  bijective_prod π₁ π₂ hπ :=
    -- The `forget₂` chain from `CommAlgCat (PreTilt R p)` to `AddCommGrpCat` preserves the
    -- underlying map of `tilt.map π = CommAlgCat.ofHom (tiltAlgHom π)` definitionally.
    bijective_prod_tilt π₁ π₂ hπ

/-- If maps of `p`-adic tests `π₁ : c.ProdRing →ₐ[R] d₁.ProdRing` and
`π₂ : c.ProdRing →ₐ[R] d₂.ProdRing` identify `c.ProdRing` with `d₁.ProdRing × d₂.ProdRing`, then
the induced maps on generic rings identify `c.GenericRing` with
`d₁.GenericRing × d₂.GenericRing`. -/
theorem bijective_prod_genericRing {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    {c d₁ d₂ : PadicTest p R} (π₁ : c.ProdRing →ₐ[R] d₁.ProdRing)
    (π₂ : c.ProdRing →ₐ[R] d₂.ProdRing)
    (hπ : Function.Bijective fun x : c.ProdRing ↦ (π₁ x, π₂ x)) :
    Function.Bijective fun x : c.GenericRing ↦
      (genericRingMap (c := c) π₁ x, genericRingMap (c := c) π₂ x) := by
  have _ : IsLocalization.Away (π₁.toRingHom (p : c.ProdRing)) d₁.GenericRing := by
    rw [map_natCast]; infer_instance
  have _ : IsLocalization.Away (π₂.toRingHom (p : c.ProdRing)) d₂.GenericRing := by
    rw [map_natCast]; infer_instance
  have h1 : ∀ x : c.GenericRing, genericRingMap (c := c) π₁ x =
      IsLocalization.Away.map c.GenericRing d₁.GenericRing π₁.toRingHom (p : c.ProdRing) x :=
    RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers (p : c.ProdRing))
      (RingHom.ext fun a ↦ by
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          genericRingMap_algebraMap, IsLocalization.Away.map, IsLocalization.map_eq]))
  have h2 : ∀ x : c.GenericRing, genericRingMap (c := c) π₂ x =
      IsLocalization.Away.map c.GenericRing d₂.GenericRing π₂.toRingHom (p : c.ProdRing) x :=
    RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers (p : c.ProdRing))
      (RingHom.ext fun a ↦ by
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          genericRingMap_algebraMap, IsLocalization.Away.map, IsLocalization.map_eq]))
  simpa only [h1, h2] using
    IsLocalization.Away.bijective_prod_map (p : c.ProdRing) π₁.toRingHom π₂.toRingHom hπ

/-- The generic-ring functor `S ↦ S[1/p]` on `p`-adic tests has partitions along
`PadicTest.ringFunctor`. -/
theorem hasPartitions_genericFunctor (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] :
    HasPartitions (ringFunctor (p := p) (R := R))
      (genericFunctor (p := p) (R := R) ⋙
        forget₂ (CommAlgCat.{u} R) (AlgCat.{u} R) ⋙
        forget₂ (AlgCat.{u} R) (ModuleCat.{u} R) ⋙
        forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) where
  exists_quotient := (hasPartitions_ringFunctor p R).exists_quotient
  bijective_prod π₁ π₂ hπ :=
    -- The `forget₂` chain from `CommAlgCat R` to `AddCommGrpCat` preserves the underlying map of
    -- `genericFunctor.map π = CommAlgCat.ofHom (genericRingMap π)` definitionally.
    bijective_prod_genericRing π₁ π₂ hπ

end TauCeti.PadicTest
