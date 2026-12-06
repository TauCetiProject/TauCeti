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

This file defines `genericAddGrp`, `exteriorProj`, natural scalar and module-scaling endomorphisms
associated to any natural family of scalars `a P : P.GenericRing`, and `contractionPow`, and proves
that `contractionPow p R h`:
* is homogeneous of degree `h`;
* commutes with multiplication by any natural scalar `a` (in particular, is linear over any base
  ring mapping naturally into the generic rings `T = S[1/p]`);
* has weight `h` under the exterior-algebra endomorphism `scaleModule` induced by `m ↦ a P • m`.

## Main definitions

* `TauCeti.PadicTest.HodgeTatePair.genericAddGrp` (`genericAddGrp_obj`, `genericAddGrp_map_apply`):
  the generic-ring functor `(S, M) ↦ T` into `AddCommGrpCat`.
* `TauCeti.PadicTest.HodgeTatePair.exteriorProj` (`exteriorProj_app_apply`,
  `exteriorProj_app_algebraMap`, `exteriorProj_app_ι`): the degree-zero projection
  `exteriorAlg p R ⟶ genericAddGrp p R`.
* `TauCeti.PadicTest.HodgeTatePair.genericScalarEnd` (`genericScalarEnd_app_apply`,
  `genericScalarEnd_pow`), `TauCeti.PadicTest.HodgeTatePair.exteriorScalarEnd`
  (`exteriorScalarEnd_app_apply`, `exteriorScalarEnd_comp_exteriorProj`),
  `TauCeti.PadicTest.HodgeTatePair.scaleModule` (`scaleModule_app_apply`,
  `scaleModule_comp_exteriorProj`): natural endomorphisms induced by a natural family of scalars
  `a P : P.GenericRing`.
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

/-- The generic-ring functor `(S, M) ↦ T = S[1/p]` from Hodge–Tate pairs to `AddCommGrpCat`.
Marked `@[expose]` so Lean's module system exposes `obj` in the signatures of
`genericAddGrp_map_apply` and `exteriorProj_app_apply`. -/
@[expose]
noncomputable def genericAddGrp (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] :
    HodgeTatePair p R ⥤ AddCommGrpCat.{u} where
  obj P := AddCommGrpCat.of P.GenericRing
  map {P _} f := AddCommGrpCat.ofHom (genericRingMap (c := P.test) f.testHom).toAddMonoidHom
  map_id P := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ by
    simp [id_testHom, genericRingMap_id])
  map_comp {P _ _} f g := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ by
    simp [comp_testHom, genericRingMap_comp])

@[simp]
theorem genericAddGrp_obj (P : HodgeTatePair p R) :
    (genericAddGrp p R).obj P = AddCommGrpCat.of P.GenericRing :=
  (rfl)

@[simp]
theorem genericAddGrp_map_apply {P Q : HodgeTatePair p R} (f : P ⟶ Q) (x : P.GenericRing) :
    (genericAddGrp p R).map f x = genericRingMap (c := P.test) f.testHom x :=
  (rfl)

/-- The degree-zero projection `⋀_T M ⟶ T` on Hodge–Tate pairs, sending `algebraMap r ↦ r` and
`ι m ↦ 0`. -/
noncomputable def exteriorProj (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] :
    exteriorAlg p R ⟶ genericAddGrp p R where
  app P := AddCommGrpCat.ofHom
    (RingHom.toAddMonoidHom
      (ExteriorAlgebra.lift P.GenericRing
        ⟨(0 : P.FreeModule →ₗ[P.GenericRing] P.GenericRing), fun _ ↦ by simp⟩).toRingHom)
  naturality {P Q} f := by
    let πP : ExteriorAlgebra P.GenericRing P.FreeModule →ₐ[P.GenericRing] P.GenericRing :=
      ExteriorAlgebra.lift P.GenericRing ⟨0, fun _ ↦ by simp⟩
    let πQ : ExteriorAlgebra Q.GenericRing Q.FreeModule →ₐ[Q.GenericRing] Q.GenericRing :=
      ExteriorAlgebra.lift Q.GenericRing ⟨0, fun _ ↦ by simp⟩
    have h_nat : ∀ x : ExteriorAlgebra P.GenericRing P.FreeModule,
        πQ (semilinearMap
          (LinearMap.snd Q.GenericRing Q.GenericRing Q.FreeModule ∘ₛₗ f.modHom) x) =
        genericRingMap (c := P.test) f.testHom (πP x) := fun x ↦ by
      induction x using ExteriorAlgebra.induction with
      | algebraMap r => simp [πP, πQ, semilinearMap_algebraMap]
      | ι m => simp [πP, πQ, semilinearMap_ι]
      | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
      | mul x y hx hy => rw [map_mul, map_mul, map_mul, map_mul, hx, hy]
    exact AddCommGrpCat.hom_ext (AddMonoidHom.ext h_nat)

@[simp]
theorem exteriorProj_app_apply (P : HodgeTatePair p R)
    (x : ExteriorAlgebra P.GenericRing P.FreeModule) :
    (exteriorProj p R).app P x =
      ExteriorAlgebra.lift P.GenericRing
        ⟨(0 : P.FreeModule →ₗ[P.GenericRing] P.GenericRing), fun _ ↦ by simp⟩ x :=
  (rfl)

/-- `exteriorProj p R` is the identity on degree-zero elements `algebraMap r`. -/
theorem exteriorProj_app_algebraMap (P : HodgeTatePair p R) (r : P.GenericRing) :
    (exteriorProj p R).app P
      (algebraMap P.GenericRing (ExteriorAlgebra P.GenericRing P.FreeModule) r) = r := by
  rw [exteriorProj_app_apply]
  exact AlgHom.commutes (ExteriorAlgebra.lift P.GenericRing
    ⟨(0 : P.FreeModule →ₗ[P.GenericRing] P.GenericRing), fun _ ↦ by simp⟩) r

/-- `exteriorProj p R` annihilates degree-one generators `ι m`. -/
theorem exteriorProj_app_ι (P : HodgeTatePair p R) (m : P.FreeModule) :
    (exteriorProj p R).app P (ι P.GenericRing m) = 0 := by
  rw [exteriorProj_app_apply, ExteriorAlgebra.lift_ι_apply]
  rfl

section Scaling

/-- Multiplication by a natural family of scalars `a P : P.GenericRing` on `genericAddGrp p R`. -/
noncomputable def genericScalarEnd
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q) :
    genericAddGrp p R ⟶ genericAddGrp p R where
  app P := AddCommGrpCat.ofHom (AddMonoidHom.mulLeft (a P))
  naturality {P Q} f := by
    have h_nat : ∀ x : P.GenericRing,
        a Q * genericRingMap (c := P.test) f.testHom x =
          genericRingMap (c := P.test) f.testHom (a P * x) := fun x ↦ by
      rw [map_mul, ha f]
    exact AddCommGrpCat.hom_ext (AddMonoidHom.ext h_nat)

@[simp]
theorem genericScalarEnd_app_apply
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q)
    (P : HodgeTatePair p R) (x : P.GenericRing) :
    (genericScalarEnd a ha).app P x = a P * x :=
  (rfl)

/-- The `n`-th endomorphism power of `genericScalarEnd a ha` is multiplication by `a P ^ n`. -/
theorem genericScalarEnd_pow
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q) (n : ℕ) :
    ((End.of (genericScalarEnd a ha)) ^ n).asHom =
      genericScalarEnd (fun P ↦ a P ^ n) (fun f ↦ by rw [map_pow, ha f]) := by
  induction n with
  | zero =>
    refine NatTrans.ext (funext fun P ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ ?_))
    have hx : ∀ y : P.GenericRing, y = a P ^ 0 * y := fun y ↦ by rw [pow_zero, one_mul]
    exact hx x
  | succ n ih =>
    rw [pow_succ, End.mul_asHom, ih]
    refine NatTrans.ext (funext fun P ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ ?_))
    have hx : ∀ y : P.GenericRing, a P ^ n * (a P * y) = a P ^ (n + 1) * y := fun y ↦ by
      rw [pow_succ, mul_assoc]
    exact hx x

/-- Scalar multiplication by a natural family of scalars `a P : P.GenericRing` on
`exteriorAlg p R`. -/
noncomputable def exteriorScalarEnd
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q) :
    exteriorAlg p R ⟶ exteriorAlg p R where
  app P := AddCommGrpCat.ofHom
    (AddMonoidHom.mk' (fun x : ExteriorAlgebra P.GenericRing P.FreeModule ↦ a P • x)
      (fun x y ↦ smul_add (a P) x y))
  naturality {P Q} f := by
    have h_nat : ∀ x : ExteriorAlgebra P.GenericRing P.FreeModule,
        a Q • semilinearMap
          (LinearMap.snd Q.GenericRing Q.GenericRing Q.FreeModule ∘ₛₗ f.modHom) x =
        semilinearMap
          (LinearMap.snd Q.GenericRing Q.GenericRing Q.FreeModule ∘ₛₗ f.modHom) (a P • x) :=
      fun x ↦ by
        rw [semilinearMap_smul]
        exact congrArg (· • _) (ha f).symm
    exact AddCommGrpCat.hom_ext (AddMonoidHom.ext h_nat)

@[simp]
theorem exteriorScalarEnd_app_apply
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q)
    (P : HodgeTatePair p R) (x : ExteriorAlgebra P.GenericRing P.FreeModule) :
    (exteriorScalarEnd a ha).app P x = a P • x :=
  (rfl)

/-- The endomorphism of `exteriorAlg p R` induced by scaling each free module by `a P`
(`m ↦ a P • m`). -/
noncomputable def scaleModule
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q) :
    exteriorAlg p R ⟶ exteriorAlg p R where
  app P := AddCommGrpCat.ofHom
    (RingHom.toAddMonoidHom
      (ExteriorAlgebra.map
        (a P • (LinearMap.id : P.FreeModule →ₗ[P.GenericRing] P.FreeModule))).toRingHom)
  naturality {P Q} f := by
    have h_nat : ∀ x : ExteriorAlgebra P.GenericRing P.FreeModule,
        ExteriorAlgebra.map (a Q • (LinearMap.id : Q.FreeModule →ₗ[Q.GenericRing] Q.FreeModule))
          (semilinearMap
            (LinearMap.snd Q.GenericRing Q.GenericRing Q.FreeModule ∘ₛₗ f.modHom) x) =
        semilinearMap
          (LinearMap.snd Q.GenericRing Q.GenericRing Q.FreeModule ∘ₛₗ f.modHom)
          (ExteriorAlgebra.map
            (a P • (LinearMap.id : P.FreeModule →ₗ[P.GenericRing] P.FreeModule)) x) := fun x ↦ by
      rw [semilinearMap_map_smul]
      exact congrArg (fun r ↦ ExteriorAlgebra.map (r • LinearMap.id) _) (ha f).symm
    exact AddCommGrpCat.hom_ext (AddMonoidHom.ext h_nat)

@[simp]
theorem scaleModule_app_apply
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q)
    (P : HodgeTatePair p R) (x : ExteriorAlgebra P.GenericRing P.FreeModule) :
    (scaleModule a ha).app P x =
      ExteriorAlgebra.map (a P • (LinearMap.id : P.FreeModule →ₗ[P.GenericRing] P.FreeModule)) x :=
  (rfl)

/-- `exteriorScalarEnd a ha` commutes with the degree-zero projection `exteriorProj`. -/
theorem exteriorScalarEnd_comp_exteriorProj
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q) :
    exteriorScalarEnd a ha ≫ exteriorProj p R = exteriorProj p R ≫ genericScalarEnd a ha := by
  refine NatTrans.ext (funext fun P ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ ?_))
  rw [NatTrans.comp_app, NatTrans.comp_app, AddCommGrpCat.hom_comp, AddCommGrpCat.hom_comp,
    AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
  have hx : ∀ y : ExteriorAlgebra P.GenericRing P.FreeModule,
      (exteriorProj p R).app P ((exteriorScalarEnd a ha).app P y) =
        (genericScalarEnd a ha).app P ((exteriorProj p R).app P y) := fun y ↦ by
    rw [exteriorScalarEnd_app_apply, exteriorProj_app_apply, exteriorProj_app_apply,
      genericScalarEnd_app_apply, map_smul, smul_eq_mul]
  exact hx x

/-- `scaleModule a ha` fixes the degree-zero projection `exteriorProj`. -/
theorem scaleModule_comp_exteriorProj
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q) :
    scaleModule a ha ≫ exteriorProj p R = exteriorProj p R := by
  refine NatTrans.ext (funext fun P ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ ?_))
  rw [NatTrans.comp_app, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]
  let πP : ExteriorAlgebra P.GenericRing P.FreeModule →ₐ[P.GenericRing] P.GenericRing :=
    ExteriorAlgebra.lift P.GenericRing ⟨0, fun _ ↦ by simp⟩
  have h : ∀ y : ExteriorAlgebra P.GenericRing P.FreeModule,
      πP (ExteriorAlgebra.map
        (a P • (LinearMap.id : P.FreeModule →ₗ[P.GenericRing] P.FreeModule)) y) = πP y := fun y ↦ by
    induction y using ExteriorAlgebra.induction with
    | algebraMap r => simp [πP]
    | ι m => simp [πP]
    | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
    | mul y₁ y₂ h₁ h₂ => rw [map_mul, map_mul, map_mul, h₁, h₂]
  exact h x

end Scaling

section ContractionPow

variable [HasExt.{w} (HodgeTatePair p R ⥤ AddCommGrpCat.{u})]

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
  have hnat := (contractionCocycle p R).extClass_naturality (contractionCocycle p R)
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
  rw [Commute, SemiconjBy, TotalExt.mul_eq_comp, TotalExt.mul_eq_comp,
    FunctorCocycle.totalExtClass_def, TotalExt.mk₀,
    TotalExt.comp_of_of (h := add_zero 1), TotalExt.comp_of_of (h := zero_add 1)]
  exact congrArg (DirectSum.of _ 1) hnat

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
    have hnat := (contractionCocycle p R).extClass_naturality (contractionCocycle p R)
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
          exact hsc x)
    rw [FunctorCocycle.totalExtClass_def, TotalExt.comp_assoc, TotalExt.mk₀_comp_mk₀,
      TotalExt.mk₀, TotalExt.mk₀,
      TotalExt.comp_of_of (h := zero_add 1), TotalExt.comp_of_of (h := add_zero 1)]
    exact congrArg (DirectSum.of _ 1) hnat.symm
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

end ContractionPow

end TauCeti.PadicTest.HodgeTatePair
