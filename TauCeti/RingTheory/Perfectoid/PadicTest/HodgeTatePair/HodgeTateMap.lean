/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.HodgePair
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Total.Weighted.Basic
public import TauCeti.RingTheory.Perfectoid.PadicTest.HodgeTatePair.ContractionPow

import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import TauCeti.Algebra.Homology.Ext.YonedaPower

/-!
# The Hodge–Tate map on Hodge–Tate pairs: linearity, naturality, degree, and scaling

Given a prime `p`, a commutative ring `R`, and a ring homomorphism
`ψ : k →+* Localization.Away (p : R)` (in the motivating `p`-adic Hodge theory setting,
`R = O_C` and `k ↪ ℚ̄_p ⊆ ℂ_p ≅ O_C[1/p]`), every `p`-adic test `S` over `R` has generic ring
`T = S[1/p]` naturally equipped with a `k`-algebra structure via `genericStructureMap`. Sending a
Hodge–Tate pair `(S, T ^ r)` to the Hodge pair `(T, T ^ ULift (Fin r))` over `k` defines a functor
`toHodgePair p R ψ : HodgeTatePair p R ⥤ CommAlgCat.HodgePair k` together with a natural
identification `toHodgePairExteriorHom` of exterior-algebra coefficients.

For any functor `B : HodgeTatePair p R ⥤ CommAlgCat k` equipped with a natural transformation
`toSqZero : B ⟶ toHodgePair p R ψ ⋙ CommAlgCat.HodgePair.sqZeroExt` (such as
`B_{S,M} = B_S ×_T (T ⊕ M) → T ⊕ M`) and any functor `N : CommAlgCat k ⥤ AddCommGrpCat`, the
*Hodge–Tate map* `hodgeTateMap` sends a degree-`q` Hodge cohomology class on `N` to the total
cohomology `TotalExt (B ⋙ N) (genericAddCommGrp p R)` by pulling back along `toSqZero` and
composing with the `h`-th contraction power `contractionPow p R h`.

This file establishes the four structural properties of the Hodge–Tate map:
* homogeneity of degree `q + h` (`hodgeTateMap_eq_of`);
* naturality in `N` (`mk₀_comp_hodgeTateMap`);
* `k`-linearity (`hodgeTateMap_smul`);
* weight-`h` scaling: the scaling `(a, m) ↦ (a, t • m)` of Hodge cohomology becomes multiplication
  by `t ^ h` (`hodgeTateMap_scale`).

## Main definitions

* `TauCeti.PadicTest.HodgeTatePair.genericStructureMap` (`genericStructureMap_algebraMap`,
  `genericRingMap_genericStructureMap`), `genericScalar` (`genericRingMap_genericScalar`):
  canonical ring homomorphism `Localization.Away (p : R) →+* c.GenericRing` and the induced
  natural scalar family on Hodge–Tate pairs.
* `TauCeti.PadicTest.HodgeTatePair.toHodgePair`: the functor
  `HodgeTatePair p R ⥤ CommAlgCat.HodgePair k` induced by `ψ : k →+* Localization.Away (p : R)`.
* `TauCeti.PadicTest.HodgeTatePair.hodgePairExteriorAddCommGrp`
  (`hodgePairExteriorAddCommGrp_map_apply`),
  `hodgePairExteriorScalarEnd` (`hodgePairExteriorScalarEnd_app_apply`), `hodgePairScaleEnd`:
  the exterior-algebra coefficient functor, `k`-scalar action, and module-scaling site
  endomorphism on `CommAlgCat.HodgePair k`.
* `TauCeti.PadicTest.HodgeTatePair.toHodgePairExteriorHom` (`toHodgePairExteriorHom_app_apply`,
  `toHodgePairExteriorHom_comp_exteriorScalarEnd`, `toHodgePairExteriorHom_comp_scaleModule`):
  the natural identification of exterior-algebra coefficients along `toHodgePair`, intertwining
  both scalar multiplication and module scaling.
* `TauCeti.PadicTest.HodgeTatePair.hodgeTateMap`: the Hodge–Tate map `λ_h`.

## Main results

* `TauCeti.PadicTest.HodgeTatePair.hodgeTateMap_apply`: `hodgeTateMap` is pull-back along
  `toSqZero` followed by Yoneda composition with `contractionPow p R h`.
* `TauCeti.PadicTest.HodgeTatePair.hodgeTateMap_eq_of`: `hodgeTateMap` lands in degree `q + h`.
* `TauCeti.PadicTest.HodgeTatePair.mk₀_comp_hodgeTateMap`: `hodgeTateMap` is natural in `N`.
* `TauCeti.PadicTest.HodgeTatePair.hodgeTateMap_smul`: `hodgeTateMap` is `k`-linear.
* `TauCeti.PadicTest.HodgeTatePair.hodgeTateMap_scale`: `hodgeTateMap` turns the scaling
  `(a, m) ↦ (a, t • m)` of Hodge cohomology into multiplication by `t ^ h`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/HodgeTate/Map.lean` (`New.Variety.HodgeTatePair.toHodgeTest`,
`New.Variety.hodgeTateMap`, `New.Variety.hodgeTateMap_map`, `New.Variety.hodgeTateMap_scale`).
-/

public section

universe t w u

open CategoryTheory Abelian ExteriorAlgebra

namespace TauCeti.PadicTest.HodgeTatePair

section StructureMap

variable {p : ℕ} [Fact p.Prime] {R k : Type u} [CommRing R] [CommRing k]

/-- The canonical ring homomorphism `R[1/p] →+* c.GenericRing` for a `p`-adic test `c`, induced by
the structure map `R →+* c.GenericRing` sending `p` to a unit. -/
noncomputable def genericStructureMap (c : PadicTest p R) :
    Localization.Away (p : R) →+* c.GenericRing :=
  IsLocalization.Away.lift (p : R) (g := algebraMap R c.GenericRing) <| by
    rw [map_natCast, ← map_natCast (algebraMap c.ProdRing c.GenericRing)]
    exact IsLocalization.Away.algebraMap_isUnit (p : c.ProdRing)

@[simp]
theorem genericStructureMap_algebraMap (c : PadicTest p R) (r : R) :
    genericStructureMap c (algebraMap R (Localization.Away (p : R)) r) =
      algebraMap R c.GenericRing r :=
  IsLocalization.Away.lift_eq (p : R) _ r

/-- Every morphism of `p`-adic tests commutes with `genericStructureMap`. -/
@[simp]
theorem genericRingMap_genericStructureMap {c d : PadicTest p R} (f : c ⟶ d)
    (x : Localization.Away (p : R)) :
    genericRingMap (c := c) f (genericStructureMap c x) = genericStructureMap d x := by
  have h : (genericRingMap (c := c) f).toRingHom.comp (genericStructureMap c) =
      genericStructureMap d := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : R))
    ext r
    simp [AlgHom.commutes]
  exact RingHom.congr_fun h x

/-- The natural scalar family on Hodge–Tate pairs induced by `t : k` along
`ψ : k →+* Localization.Away (p : R)`. -/
noncomputable def genericScalar (ψ : k →+* Localization.Away (p : R)) (t : k)
    (P : HodgeTatePair p R) : P.GenericRing :=
  genericStructureMap P.test (ψ t)

/-- `genericScalar ψ t` is preserved by every morphism of Hodge–Tate pairs. -/
theorem genericRingMap_genericScalar (ψ : k →+* Localization.Away (p : R)) (t : k)
    {P Q : HodgeTatePair p R} (f : P ⟶ Q) :
    genericRingMap (c := P.test) f.testHom (genericScalar ψ t P) = genericScalar ψ t Q :=
  genericRingMap_genericStructureMap f.testHom (ψ t)

end StructureMap

section ToHodgePair

variable (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] {k : Type u} [CommRing k]

/-- The functor `HodgeTatePair p R ⥤ CommAlgCat.HodgePair k` induced by
`ψ : k →+* Localization.Away (p : R)`, sending `(S, T ^ r)` to `(T, T ^ ULift (Fin r))` and
`(f, (φ₀, φ₁))` to `(f[1/p], φ₁)`. -/
@[expose]
noncomputable def toHodgePair (ψ : k →+* Localization.Away (p : R)) :
    HodgeTatePair p R ⥤ TauCeti.CommAlgCat.HodgePair.{u} k where
  obj P :=
    letI : Algebra k P.GenericRing := ((genericStructureMap P.test).comp ψ).toAlgebra
    { baseAlg := CommAlgCat.of k P.GenericRing
      Index := ULift.{u} (Fin P.rank)
      fintypeIndex := inferInstance
      linearOrderIndex := Equiv.linearOrder Equiv.ulift }
  map {P Q} f :=
    letI : Algebra k P.GenericRing := ((genericStructureMap P.test).comp ψ).toAlgebra
    letI : Algebra k Q.GenericRing := ((genericStructureMap Q.test).comp ψ).toAlgebra
    { alg := CommAlgCat.ofHom
        { (genericRingMap (c := P.test) f.testHom).toRingHom with
          commutes' := fun r ↦ genericRingMap_genericStructureMap f.testHom (ψ r) }
      mod :=
        (LinearEquiv.funCongrLeft Q.GenericRing Q.GenericRing
            (Equiv.ulift (α := Fin Q.rank))).toLinearMap ∘ₛₗ
          (LinearMap.snd Q.GenericRing Q.GenericRing Q.FreeModule ∘ₛₗ f.modHom) ∘ₛₗ
          (LinearEquiv.funCongrLeft P.GenericRing P.GenericRing
            (Equiv.ulift (α := Fin P.rank)).symm).toLinearMap }
  map_id P := by
    apply TauCeti.CommAlgCat.HodgePair.hom_ext
    · apply ConcreteCategory.hom_ext
      intro x
      exact congrArg (fun g : P.GenericRing →ₐ[R] P.GenericRing ↦ g x) (genericRingMap_id P.test)
    · intro i
      funext j
      rfl
  map_comp {P Q W} f g := by
    apply TauCeti.CommAlgCat.HodgePair.hom_ext
    · apply ConcreteCategory.hom_ext
      intro x
      exact congrArg (fun h : P.GenericRing →ₐ[R] W.GenericRing ↦ h x)
        (genericRingMap_comp (c := P.test) f.testHom g.testHom)
    · intro i
      funext j
      have h := comp_modHom_apply f g
        (LinearEquiv.funCongrLeft P.GenericRing P.GenericRing
          (Equiv.ulift (α := Fin P.rank)).symm (Pi.single i 1))
      have h2 := congrArg (fun q : W.GenericRing × W.FreeModule ↦ q.snd j.down) h
      exact h2

/-- The exterior-algebra coefficient functor on `CommAlgCat.HodgePair k`, valued in
`AddCommGrpCat`. -/
@[expose]
noncomputable def hodgePairExteriorAddCommGrp (k : Type u) [CommRing k] :
    TauCeti.CommAlgCat.HodgePair.{u} k ⥤ AddCommGrpCat.{u} :=
  TauCeti.CommAlgCat.HodgePair.exteriorAlg ⋙
    forget₂ (AlgCat.{u} k) (ModuleCat.{u} k) ⋙
    forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u}

@[simp]
theorem hodgePairExteriorAddCommGrp_map_apply (k : Type u) [CommRing k]
    {X Y : TauCeti.CommAlgCat.HodgePair.{u} k} (f : X ⟶ Y)
    (x : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) :
    (hodgePairExteriorAddCommGrp k).map f x = ExteriorAlgebra.semilinearMap f.mod x :=
  (rfl)

/-- Scalar multiplication by `t : k` as a natural endomorphism of
`hodgePairExteriorAddCommGrp k`. -/
noncomputable def hodgePairExteriorScalarEnd (k : Type u) [CommRing k] (t : k) :
    hodgePairExteriorAddCommGrp k ⟶ hodgePairExteriorAddCommGrp k where
  app X := AddCommGrpCat.ofHom
    (DistribMulAction.toAddMonoidEnd k (ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) t)
  naturality {X _Y} f := AddCommGrpCat.ext fun
      (x : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) ↦
    (map_smul (TauCeti.CommAlgCat.HodgePair.exteriorAlg.map f).hom t x).symm

@[simp]
theorem hodgePairExteriorScalarEnd_app_apply (k : Type u) [CommRing k] (t : k)
    (X : TauCeti.CommAlgCat.HodgePair.{u} k)
    (x : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) :
    (hodgePairExteriorScalarEnd k t).app X x = t • x :=
  (rfl)

/-- Module scaling `(A, M) ↦ (id_A, m ↦ t • m)` as an endomorphism of the identity functor on
`CommAlgCat.HodgePair k`. -/
@[expose]
noncomputable def hodgePairScaleEnd (k : Type u) [CommRing k] (t : k) :
    𝟭 (TauCeti.CommAlgCat.HodgePair.{u} k) ⟶ 𝟭 (TauCeti.CommAlgCat.HodgePair.{u} k) where
  app X :=
    { alg := 𝟙 X.baseAlg
      mod := algebraMap k X.baseAlg t •
        (LinearMap.id : (X.Index → X.baseAlg) →ₗ[X.baseAlg] (X.Index → X.baseAlg)) }
  naturality {X Y} f := by
    apply TauCeti.CommAlgCat.HodgePair.hom_ext
    · simp
    · intro i
      rw [TauCeti.CommAlgCat.HodgePair.comp_mod_apply, TauCeti.CommAlgCat.HodgePair.comp_mod_apply]
      exact (congrArg (fun r ↦ r • f.mod (Pi.single i 1))
        (AlgHom.commutes f.alg.hom t).symm).trans
        (f.mod.map_smulₛₗ (algebraMap k X.baseAlg t) (Pi.single i 1)).symm

/-- The natural comparison map `toHodgePair p R ψ ⋙ hodgePairExteriorAddCommGrp k ⟶ exteriorAlg p R`
identifying exterior algebras along `ULift (Fin P.rank) ≃ Fin P.rank`. -/
noncomputable def toHodgePairExteriorHom (ψ : k →+* Localization.Away (p : R)) :
    toHodgePair p R ψ ⋙ hodgePairExteriorAddCommGrp k ⟶ exteriorAlg p R where
  app P := AddCommGrpCat.ofHom
    (ExteriorAlgebra.map
      (LinearEquiv.funCongrLeft P.GenericRing P.GenericRing
        (Equiv.ulift (α := Fin P.rank)).symm).toLinearMap).toRingHom.toAddMonoidHom
  naturality {P Q} f := AddCommGrpCat.ext fun
      (x : ExteriorAlgebra P.GenericRing (ULift.{u} (Fin P.rank) → P.GenericRing)) ↦ by
    have hmap : ∀ y : ExteriorAlgebra P.GenericRing (ULift.{u} (Fin P.rank) → P.GenericRing),
        ExteriorAlgebra.map
            (LinearEquiv.funCongrLeft Q.GenericRing Q.GenericRing
              (Equiv.ulift (α := Fin Q.rank)).symm).toLinearMap
            (semilinearMap
              ((LinearEquiv.funCongrLeft Q.GenericRing Q.GenericRing
                  (Equiv.ulift (α := Fin Q.rank))).toLinearMap ∘ₛₗ
                (LinearMap.snd Q.GenericRing Q.GenericRing Q.FreeModule ∘ₛₗ f.modHom) ∘ₛₗ
                (LinearEquiv.funCongrLeft P.GenericRing P.GenericRing
                  (Equiv.ulift (α := Fin P.rank)).symm).toLinearMap) y) =
          semilinearMap (LinearMap.snd Q.GenericRing Q.GenericRing Q.FreeModule ∘ₛₗ f.modHom)
            (ExteriorAlgebra.map
              (LinearEquiv.funCongrLeft P.GenericRing P.GenericRing
                (Equiv.ulift (α := Fin P.rank)).symm).toLinearMap y) := fun y ↦ by
      induction y using ExteriorAlgebra.induction with
      | algebraMap r =>
        rw [semilinearMap_algebraMap, AlgHom.commutes, AlgHom.commutes, semilinearMap_algebraMap]
      | ι m =>
        rw [semilinearMap_ι, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι,
          semilinearMap_ι]
        rfl
      | add y₁ y₂ hy₁ hy₂ => rw [map_add, map_add, map_add, map_add, hy₁, hy₂]
      | mul y₁ y₂ hy₁ hy₂ => rw [map_mul, map_mul, map_mul, map_mul, hy₁, hy₂]
    exact hmap x

@[simp]
theorem toHodgePairExteriorHom_app_apply (ψ : k →+* Localization.Away (p : R))
    (P : HodgeTatePair p R)
    (x : ExteriorAlgebra P.GenericRing (ULift.{u} (Fin P.rank) → P.GenericRing)) :
    (toHodgePairExteriorHom p R ψ).app P x =
      ExteriorAlgebra.map
        (LinearEquiv.funCongrLeft P.GenericRing P.GenericRing
          (Equiv.ulift (α := Fin P.rank)).symm).toLinearMap x :=
  (rfl)

/-- `toHodgePairExteriorHom` intertwines `hodgePairExteriorScalarEnd k t` with
`exteriorScalarEnd (genericScalar ψ t)`. -/
@[reassoc]
theorem toHodgePairExteriorHom_comp_exteriorScalarEnd (ψ : k →+* Localization.Away (p : R))
    (t : k) :
    (toHodgePair p R ψ).whiskerLeft (hodgePairExteriorScalarEnd k t) ≫
        toHodgePairExteriorHom p R ψ =
      toHodgePairExteriorHom p R ψ ≫
        exteriorScalarEnd (genericScalar ψ t) (genericRingMap_genericScalar ψ t) := by
  refine NatTrans.ext <| funext fun P ↦ AddCommGrpCat.ext fun x ↦ ?_
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app, AddCommGrpCat.comp_apply,
    AddCommGrpCat.comp_apply]
  let y : ExteriorAlgebra P.GenericRing (ULift.{u} (Fin P.rank) → P.GenericRing) := x
  exact (map_smul
    (ExteriorAlgebra.map
      (LinearEquiv.funCongrLeft P.GenericRing P.GenericRing
        (Equiv.ulift (α := Fin P.rank)).symm).toLinearMap)
    (genericScalar ψ t P) y).trans
    (exteriorScalarEnd_app_apply (genericScalar ψ t) (genericRingMap_genericScalar ψ t) P _).symm

/-- `toHodgePairExteriorHom` intertwines the module-scaling site endomorphism `hodgePairScaleEnd`
with `scaleModule (genericScalar ψ t)`. -/
@[reassoc]
theorem toHodgePairExteriorHom_comp_scaleModule (ψ : k →+* Localization.Away (p : R)) (t : k) :
    (toHodgePair p R ψ).whiskerLeft
        (Functor.whiskerRight (hodgePairScaleEnd k t) (hodgePairExteriorAddCommGrp k)) ≫
        toHodgePairExteriorHom p R ψ =
      toHodgePairExteriorHom p R ψ ≫
        scaleModule (genericScalar ψ t) (genericRingMap_genericScalar ψ t) := by
  refine NatTrans.ext <| funext fun P ↦ AddCommGrpCat.ext fun x ↦ ?_
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply]
  have hmap : ∀ y : ExteriorAlgebra P.GenericRing (ULift.{u} (Fin P.rank) → P.GenericRing),
      ExteriorAlgebra.map
          (LinearEquiv.funCongrLeft P.GenericRing P.GenericRing
            (Equiv.ulift (α := Fin P.rank)).symm).toLinearMap
          (semilinearMap (genericScalar ψ t P •
            (LinearMap.id : (ULift.{u} (Fin P.rank) → P.GenericRing) →ₗ[P.GenericRing]
              (ULift.{u} (Fin P.rank) → P.GenericRing))) y) =
        ExteriorAlgebra.map
          (genericScalar ψ t P •
            (LinearMap.id : P.FreeModule →ₗ[P.GenericRing] P.FreeModule))
          (ExteriorAlgebra.map
            (LinearEquiv.funCongrLeft P.GenericRing P.GenericRing
              (Equiv.ulift (α := Fin P.rank)).symm).toLinearMap y) := fun y ↦ by
    induction y using ExteriorAlgebra.induction with
    | algebraMap r =>
      rw [semilinearMap_algebraMap, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
      rfl
    | ι m =>
      rw [semilinearMap_ι, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι,
        ExteriorAlgebra.map_apply_ι]
      simp [LinearMap.smul_apply]
    | add y₁ y₂ hy₁ hy₂ => rw [map_add, map_add, map_add, map_add, hy₁, hy₂]
    | mul y₁ y₂ hy₁ hy₂ => rw [map_mul, map_mul, map_mul, map_mul, hy₁, hy₂]
  exact (hmap x).trans
    (scaleModule_app_apply (genericScalar ψ t) (genericRingMap_genericScalar ψ t) P _).symm

end ToHodgePair

section HodgeTateMap

variable {p : ℕ} [Fact p.Prime] {R k : Type u} [CommRing R] [CommRing k]
  [HasExt.{t} (TauCeti.CommAlgCat.HodgePair.{u} k ⥤ AddCommGrpCat.{u})]
  [HasExt.{w} (HodgeTatePair p R ⥤ AddCommGrpCat.{u})]

/-- The *Hodge–Tate map* `λ_h : H^q_Hodge(N) →+ TotalExt (B ⋙ N) (genericAddCommGrp p R)` for a
functor `B : HodgeTatePair p R ⥤ CommAlgCat k` equipped with
`toSqZero : B ⟶ toHodgePair p R ψ ⋙ CommAlgCat.HodgePair.sqZeroExt`. It pulls a Hodge class back
along `toSqZero` and takes its Yoneda product with `contractionPow p R h`. -/
noncomputable def hodgeTateMap (ψ : k →+* Localization.Away (p : R))
    {B : HodgeTatePair p R ⥤ CommAlgCat.{u} k}
    (toSqZero : B ⟶ toHodgePair p R ψ ⋙ TauCeti.CommAlgCat.HodgePair.sqZeroExt)
    (N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (h q : ℕ) :
    Ext.{t} (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N) (hodgePairExteriorAddCommGrp k) q →+
      TotalExt.{w} (B ⋙ N) (genericAddCommGrp p R) :=
  Functor.weightedExtComparison (toHodgePair p R ψ) (toHodgePairExteriorHom p R ψ)
    (contractionCocycle p R).extClass (exteriorProj p R) (Functor.whiskerRight toSqZero N) h q

/-- Unfolding `hodgeTateMap` in terms of `totalExtComparison` and `contractionPow`. -/
theorem hodgeTateMap_apply (ψ : k →+* Localization.Away (p : R))
    {B : HodgeTatePair p R ⥤ CommAlgCat.{u} k}
    (toSqZero : B ⟶ toHodgePair p R ψ ⋙ TauCeti.CommAlgCat.HodgePair.sqZeroExt)
    (N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (h q : ℕ)
    (x : Ext.{t} (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N) (hodgePairExteriorAddCommGrp k) q) :
    hodgeTateMap.{t, w} ψ toSqZero N h q x =
      TotalExt.comp
        (Functor.totalExtComparison (toHodgePair p R ψ) (toHodgePairExteriorHom p R ψ)
          (Functor.whiskerRight toSqZero N) (DirectSum.of _ q x))
        (contractionPow.{w} p R h) := by
  rw [hodgeTateMap, Functor.weightedExtComparison_apply, contractionPow_def,
    FunctorCocycle.totalExtClass_def]

/-- **Degree of the Hodge–Tate map.** For a Hodge class `x` of degree `q`, `hodgeTateMap` lands in
homogeneous degree `q + h`. -/
theorem hodgeTateMap_eq_of (ψ : k →+* Localization.Away (p : R))
    {B : HodgeTatePair p R ⥤ CommAlgCat.{u} k}
    (toSqZero : B ⟶ toHodgePair p R ψ ⋙ TauCeti.CommAlgCat.HodgePair.sqZeroExt)
    (N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (h q : ℕ)
    (x : Ext.{t} (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N) (hodgePairExteriorAddCommGrp k) q) :
    ∃ e : Ext.{w} (B ⋙ N) (genericAddCommGrp p R) (q + h),
      hodgeTateMap.{t, w} ψ toSqZero N h q x = DirectSum.of _ (q + h) e := by
  obtain ⟨e, he⟩ := exists_contractionPow_eq_directSumOf.{w} (p := p) (R := R) h
  refine ⟨(Functor.extComparison (toHodgePair p R ψ) (toHodgePairExteriorHom p R ψ)
    (Functor.whiskerRight toSqZero N) q x).comp e rfl, ?_⟩
  rw [hodgeTateMap_apply, Functor.totalExtComparison_of, he, TotalExt.comp_of_of]

/-- **Naturality of the Hodge–Tate map.** For any natural transformation `γ : M ⟶ N` of functors
`CommAlgCat k ⥤ AddCommGrpCat`, pulling back along `B.whiskerLeft γ` commutes with
`hodgeTateMap`. -/
theorem mk₀_comp_hodgeTateMap (ψ : k →+* Localization.Away (p : R))
    {B : HodgeTatePair p R ⥤ CommAlgCat.{u} k}
    (toSqZero : B ⟶ toHodgePair p R ψ ⋙ TauCeti.CommAlgCat.HodgePair.sqZeroExt)
    {M N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}} (γ : M ⟶ N) (h q : ℕ)
    (x : Ext.{t} (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N) (hodgePairExteriorAddCommGrp k) q) :
    TotalExt.comp (TotalExt.mk₀ (B.whiskerLeft γ)) (hodgeTateMap.{t, w} ψ toSqZero N h q x) =
      hodgeTateMap.{t, w} ψ toSqZero M h q
        ((Ext.mk₀ (TauCeti.CommAlgCat.HodgePair.sqZeroExt.whiskerLeft γ)).comp x (zero_add q)) :=
  Functor.mk₀_comp_weightedExtComparison (toHodgePair p R ψ) (toHodgePairExteriorHom p R ψ)
    (contractionCocycle p R).extClass (exteriorProj p R)
    (by
      ext P
      simp [Functor.whiskerRight, Functor.whiskerLeft])
    h q x

/-- **`k`-linearity of the Hodge–Tate map.** Pushing a Hodge class forward by scalar multiplication
by `t : k` on exterior forms corresponds under `hodgeTateMap` to multiplying by `t` on
`genericAddCommGrp p R`. -/
theorem hodgeTateMap_smul (ψ : k →+* Localization.Away (p : R))
    {B : HodgeTatePair p R ⥤ CommAlgCat.{u} k}
    (toSqZero : B ⟶ toHodgePair p R ψ ⋙ TauCeti.CommAlgCat.HodgePair.sqZeroExt)
    (N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (t : k) (h q : ℕ)
    (x : Ext.{t} (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N) (hodgePairExteriorAddCommGrp k) q) :
    hodgeTateMap.{t, w} ψ toSqZero N h q
        (x.comp (Ext.mk₀ (hodgePairExteriorScalarEnd k t)) (add_zero q)) =
      TotalExt.comp (hodgeTateMap.{t, w} ψ toSqZero N h q x)
        (TotalExt.mk₀
          (genericScalarEnd (genericScalar ψ t) (genericRingMap_genericScalar ψ t))) := by
  rw [hodgeTateMap]
  exact Functor.weightedExtComparison_comp_mk₀ (toHodgePair p R ψ) (toHodgePairExteriorHom p R ψ)
    (contractionCocycle p R).extClass (exteriorProj p R) (Functor.whiskerRight toSqZero N)
    (toHodgePairExteriorHom_comp_exteriorScalarEnd p R ψ t)
    (by
      rw [← FunctorCocycle.totalExtClass_def]
      exact commute_totalExtClass_exteriorScalarEnd
        (genericScalar ψ t) (genericRingMap_genericScalar ψ t))
    (exteriorScalarEnd_comp_exteriorProj (genericScalar ψ t) (genericRingMap_genericScalar ψ t))
    h q x

/-- **Weight-`h` scaling of the Hodge–Tate map.** Pulling a Hodge class back along the module
scaling `(a, m) ↦ (a, t • m)` of `CommAlgCat.HodgePair k` multiplies `hodgeTateMap` by `t ^ h`. -/
theorem hodgeTateMap_scale (ψ : k →+* Localization.Away (p : R))
    {B : HodgeTatePair p R ⥤ CommAlgCat.{u} k}
    (toSqZero : B ⟶ toHodgePair p R ψ ⋙ TauCeti.CommAlgCat.HodgePair.sqZeroExt)
    (N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (t : k) (h q : ℕ)
    (x : Ext.{t} (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N) (hodgePairExteriorAddCommGrp k) q) :
    hodgeTateMap.{t, w} ψ toSqZero N h q
        ((Ext.mk₀
          (Functor.whiskerRight (hodgePairScaleEnd k t)
            (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N))).comp x (zero_add q)) =
      TotalExt.comp (hodgeTateMap.{t, w} ψ toSqZero N h q x)
        (TotalExt.mk₀ (genericScalarEnd (fun P ↦ genericScalar ψ t P ^ h)
          (fun f ↦ by rw [map_pow, genericRingMap_genericScalar]))) := by
  have hsκ : TotalExt.comp
        (TotalExt.mk₀ (scaleModule (genericScalar ψ t) (genericRingMap_genericScalar ψ t)))
        (DirectSum.of _ 1 (contractionCocycle p R).extClass : TotalExt.{w} _ _) =
      TotalExt.comp
        (TotalExt.comp (DirectSum.of _ 1 (contractionCocycle p R).extClass : TotalExt.{w} _ _)
          (TotalExt.mk₀ (scaleModule (genericScalar ψ t) (genericRingMap_genericScalar ψ t))))
        (TotalExt.mk₀
          (exteriorScalarEnd (genericScalar ψ t) (genericRingMap_genericScalar ψ t))) := by
    rw [← FunctorCocycle.totalExtClass_def, TotalExt.comp_assoc, TotalExt.mk₀_comp_mk₀]
    exact ((contractionCocycle p R).totalExtClass_naturality (contractionCocycle p R)
      (scaleModule (genericScalar ψ t) (genericRingMap_genericScalar ψ t))
      (scaleModule (genericScalar ψ t) (genericRingMap_genericScalar ψ t) ≫
        exteriorScalarEnd (genericScalar ψ t) (genericRingMap_genericScalar ψ t))
      (fun f ↦ scaleModule_app_comp_contractionCocycle_component
        (genericScalar ψ t) (genericRingMap_genericScalar ψ t) f)).symm
  have hscale := Functor.weightedExtComparison_scale_whiskerRight
    (toHodgePair p R ψ) (toHodgePairExteriorHom p R ψ)
    (contractionCocycle p R).extClass (exteriorProj p R) (Functor.whiskerRight toSqZero N)
    (hodgePairScaleEnd k t)
    (toHodgePairExteriorHom_comp_scaleModule p R ψ t)
    hsκ
    (by
      rw [← FunctorCocycle.totalExtClass_def]
      exact commute_totalExtClass_exteriorScalarEnd
        (genericScalar ψ t) (genericRingMap_genericScalar ψ t))
    (by rw [scaleModule_comp_exteriorProj, Category.comp_id])
    (exteriorScalarEnd_comp_exteriorProj (genericScalar ψ t) (genericRingMap_genericScalar ψ t))
    h q x
  rw [hodgeTateMap, hscale, TotalExt.comp_mk₀_id,
    TotalExt.mk₀_pow (End.of (genericScalarEnd (genericScalar ψ t)
      (genericRingMap_genericScalar ψ t))) h,
    genericScalarEnd_pow]

end HodgeTateMap

end TauCeti.PadicTest.HodgeTatePair
