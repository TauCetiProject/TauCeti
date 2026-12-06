/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.FunctorCocycle
public import TauCeti.RingTheory.Perfectoid.PadicTest.HodgeTatePair

import TauCeti.Algebra.Homology.Ext.YonedaPower

/-!
# Contraction powers on Hodge–Tate pairs: linearity and weight

For a prime `p` and a commutative ring `R`, the contraction 1-cocycle
`HodgeTatePair.contractionCocycle p R` on `HodgeTatePair.exteriorAlg p R` defines a degree-`1`
class `κ ∈ TotalExt (exteriorAlg p R) (exteriorAlg p R)`. Composing its `h`-th Yoneda power
`κ ^ h` with the degree-zero projection `exteriorProj : exteriorAlg p R ⟶ genericAddGrp p R`
gives the contraction power class
`contractionPow p R h ∈ TotalExt (exteriorAlg p R) (genericAddGrp p R)`.

This file defines `contractionPow` and proves that `contractionPow p R h`:
* is homogeneous of degree `h`;
* commutes with multiplication by any natural scalar family `a P : P.GenericRing` (in particular,
  is linear over any base ring mapping naturally into the generic rings `T = S[1/p]`);
* has weight `h` under the exterior-algebra endomorphism `scaleModule` induced by `m ↦ a P • m`.

## Main definitions

* `TauCeti.PadicTest.HodgeTatePair.contractionPow` (`contractionPow_def`): the `h`-th contraction
  power class `κ_h = κ ^ h ∘ exteriorProj` in `TotalExt (exteriorAlg p R) (genericAddGrp p R)`.

## Main results

* `TauCeti.PadicTest.HodgeTatePair.exists_contractionPow_eq_of`: `contractionPow p R h` lies in
  homogeneous degree `h`.
* `TauCeti.PadicTest.HodgeTatePair.commute_totalExtClass_exteriorScalarEnd`: scalar multiplication
  commutes with the contraction cocycle class.
* `TauCeti.PadicTest.HodgeTatePair.exteriorScalarEnd_comp_contractionPow`: natural scalar linearity
  of `contractionPow p R h`.
* `TauCeti.PadicTest.HodgeTatePair.scaleModule_comp_contractionPow`: `contractionPow p R h` has
  weight `h` under `scaleModule`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/HodgeTate/Map.lean` (`New.Variety.HodgeTatePair.contractionPow`,
`New.Variety.HodgeTatePair.act_comp_contractionPow`,
`New.Variety.HodgeTatePair.scaleModule_comp_contractionPow`,
`New.Variety.HodgeTatePair.exists_contractionPow_eq_directSum_of`).
-/

public section

universe w u

open CategoryTheory Abelian ExteriorAlgebra

namespace TauCeti.PadicTest.HodgeTatePair

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
  [HasExt.{w} (HodgeTatePair p R ⥤ AddCommGrpCat.{u})]

/-- The `h`-th contraction power class `κ_h ∈ TotalExt (exteriorAlg p R) (genericAddGrp p R)`,
defined as the `h`-th Yoneda power of the contraction cocycle class followed by the degree-zero
projection `exteriorProj p R`. -/
noncomputable def contractionPow (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]
    [HasExt.{w} (HodgeTatePair p R ⥤ AddCommGrpCat.{u})] (h : ℕ) :
    TotalExt.{w} (exteriorAlg p R) (genericAddGrp p R) :=
  TotalExt.comp (((contractionCocycle p R).totalExtClass : TotalExt.{w} _ _) ^ h)
    (TotalExt.mk₀ (exteriorProj p R))

/-- Defining equation of `contractionPow`. -/
theorem contractionPow_def (h : ℕ) :
    contractionPow.{w} p R h =
      TotalExt.comp (((contractionCocycle p R).totalExtClass : TotalExt.{w} _ _) ^ h)
        (TotalExt.mk₀ (exteriorProj p R)) := by
  simp [contractionPow]

/-- `contractionPow p R h` is homogeneous of degree `h`. -/
theorem exists_contractionPow_eq_of (h : ℕ) :
    ∃ e : Ext.{w} (exteriorAlg p R) (genericAddGrp p R) h,
      contractionPow.{w} p R h = DirectSum.of _ h e := by
  refine ⟨(GradedMonoid.GMonoid.gnpow h (contractionCocycle p R).extClass).comp
    (Ext.mk₀ (exteriorProj p R)) (by simp), ?_⟩
  rw [contractionPow_def, FunctorCocycle.totalExtClass_def, TotalExt.mk₀, DirectSum.ofPow,
    TotalExt.comp_of_of]

/-- Scalar multiplication `exteriorScalarEnd a ha` commutes with the contraction cocycle class
`(contractionCocycle p R).totalExtClass`. -/
theorem commute_totalExtClass_exteriorScalarEnd
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q) :
    Commute ((contractionCocycle p R).totalExtClass : TotalExt.{w} _ _)
      (TotalExt.mk₀ (exteriorScalarEnd a ha)) := by
  rw [Commute, SemiconjBy, TotalExt.mul_eq_comp, TotalExt.mul_eq_comp]
  exact (contractionCocycle p R).totalExtClass_naturality (contractionCocycle p R)
    (exteriorScalarEnd a ha) (exteriorScalarEnd a ha) fun {P Q} f ↦
      AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ by
        rw [AddCommGrpCat.hom_comp, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply,
          AddMonoidHom.comp_apply]
        have hsmul : ∀ y : ExteriorAlgebra P.GenericRing P.FreeModule,
            (contractionCocycle p R).component f ((exteriorScalarEnd a ha).app P y) =
              (exteriorScalarEnd a ha).app Q ((contractionCocycle p R).component f y) :=
          fun y ↦ by
            rw [exteriorScalarEnd_app_apply, contractionCocycle_component_apply,
              contractionCocycle_component_apply, exteriorScalarEnd_app_apply, map_smulₛₗ]
            exact congrArg (· • _) (ha f)
        exact hsmul x)

/-- **Natural scalar linearity of `contractionPow`.** Precomposing `contractionPow p R h` with
scalar multiplication `exteriorScalarEnd a ha` equals postcomposing with `genericScalarEnd a ha`. -/
theorem exteriorScalarEnd_comp_contractionPow
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q)
    (h : ℕ) :
    TotalExt.comp (TotalExt.mk₀ (exteriorScalarEnd a ha)) (contractionPow.{w} p R h) =
      TotalExt.comp (contractionPow.{w} p R h) (TotalExt.mk₀ (genericScalarEnd a ha)) := by
  have hcomm : TotalExt.comp ((contractionCocycle p R).totalExtClass : TotalExt.{w} _ _)
        (TotalExt.mk₀ (exteriorScalarEnd a ha)) =
      TotalExt.comp (TotalExt.mk₀ (exteriorScalarEnd a ha))
        ((contractionCocycle p R).totalExtClass : TotalExt.{w} _ _) := by
    simpa only [TotalExt.mul_eq_comp] using (commute_totalExtClass_exteriorScalarEnd a ha).eq
  rw [contractionPow_def, ← TotalExt.comp_assoc,
    ← TotalExt.pow_comp_eq_comp_pow hcomm h, TotalExt.comp_assoc, TotalExt.comp_assoc,
    TotalExt.mk₀_comp_mk₀, TotalExt.mk₀_comp_mk₀, exteriorScalarEnd_comp_exteriorProj]

/-- **Weight-`h` scaling of `contractionPow`.** Precomposing `contractionPow p R h` with the
module-scaling endomorphism `scaleModule a ha` (`m ↦ a P • m`) equals postcomposing with
multiplication by `a P ^ h`. -/
theorem scaleModule_comp_contractionPow
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q)
    (h : ℕ) :
    TotalExt.comp (TotalExt.mk₀ (scaleModule a ha)) (contractionPow.{w} p R h) =
      TotalExt.comp (contractionPow.{w} p R h)
        (TotalExt.mk₀ (genericScalarEnd (fun P ↦ a P ^ h) (fun f ↦ by rw [map_pow, ha f]))) := by
  have hscale : TotalExt.comp (TotalExt.mk₀ (scaleModule a ha))
        ((contractionCocycle p R).totalExtClass : TotalExt.{w} _ _) =
      TotalExt.comp (TotalExt.comp ((contractionCocycle p R).totalExtClass : TotalExt.{w} _ _)
        (TotalExt.mk₀ (scaleModule a ha))) (TotalExt.mk₀ (exteriorScalarEnd a ha)) := by
    rw [TotalExt.comp_assoc, TotalExt.mk₀_comp_mk₀]
    exact ((contractionCocycle p R).totalExtClass_naturality (contractionCocycle p R)
      (scaleModule a ha) (scaleModule a ha ≫ exteriorScalarEnd a ha) fun {P Q} f ↦
        AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ by
          rw [AddCommGrpCat.hom_comp, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply,
            AddMonoidHom.comp_apply, NatTrans.comp_app, AddCommGrpCat.hom_comp,
            AddMonoidHom.comp_apply]
          have hsc : ∀ y : ExteriorAlgebra P.GenericRing P.FreeModule,
              (contractionCocycle p R).component f ((scaleModule a ha).app P y) =
                (exteriorScalarEnd a ha).app Q
                  ((scaleModule a ha).app Q ((contractionCocycle p R).component f y)) :=
            fun y ↦ by
              rw [scaleModule_app_apply, contractionCocycle_component_apply,
                contractionCocycle_component_apply, scaleModule_app_apply,
                exteriorScalarEnd_app_apply, semilinearContraction_map_smul]
              exact congrArg (fun r ↦ r • ExteriorAlgebra.map (r • LinearMap.id) _) (ha f)
          exact hsc x)).symm
  have hsπ : TotalExt.comp (TotalExt.mk₀ (scaleModule a ha))
      (TotalExt.mk₀ (exteriorProj p R)) = TotalExt.mk₀ (exteriorProj p R) := by
    rw [TotalExt.mk₀_comp_mk₀, scaleModule_comp_exteriorProj]
  have hmπ : TotalExt.comp (TotalExt.mk₀ (exteriorScalarEnd a ha))
      (TotalExt.mk₀ (exteriorProj p R)) =
      TotalExt.comp (TotalExt.mk₀ (exteriorProj p R))
        (TotalExt.mk₀ (genericScalarEnd a ha)) := by
    rw [TotalExt.mk₀_comp_mk₀, TotalExt.mk₀_comp_mk₀, exteriorScalarEnd_comp_exteriorProj]
  rw [contractionPow_def,
    TotalExt.comp_pow_comp_eq_pow_comp_comp_pow hscale
      (commute_totalExtClass_exteriorScalarEnd a ha) hsπ hmπ h,
    TotalExt.mk₀_pow (End.of (genericScalarEnd a ha)) h, genericScalarEnd_pow]

end TauCeti.PadicTest.HodgeTatePair
