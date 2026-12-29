/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.HodgePair.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Total.Weighted.Basic
public import TauCeti.RingTheory.Perfectoid.PadicTest.HodgeTatePair.ContractionPow

import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import TauCeti.Algebra.Homology.Ext.YonedaPower

/-!
# The Hodge–Tate map on Hodge–Tate pairs: linearity, naturality, degree, and scaling

Given a prime `p`, a commutative ring `R`, and a ring homomorphism
`ψ : k →+* Localization.Away (p : R)` (in the motivating `p`-adic Hodge theory setting,
`R = O_C` and `k` embeds in an algebraic closure of `ℚ_p` inside `ℂ_p ≅ O_C[1/p]`), every
`p`-adic test `S` over `R` has generic ring
`T = S[1/p]` naturally equipped with a `k`-algebra structure via
`TauCeti.PadicTest.genericStructureMap`. Sending a Hodge–Tate pair `(S, T ^ r)` to the Hodge pair
`(T, T ^ ULift (Fin r))` over `k` defines a functor
`toHodgePair p R ψ : HodgeTatePair p R ⥤ CommAlgCat.HodgePair k` together with a natural
identification `toHodgePairExteriorHom` of exterior-algebra coefficients.

For any functor `B : HodgeTatePair p R ⥤ CommAlgCat k` equipped with a natural transformation
`toSqZero : B ⟶ toHodgePair p R ψ ⋙ CommAlgCat.HodgePair.sqZeroExt` (such as
`B_{S,M} = B_S ×_T (T ⊕ M) → T ⊕ M`) and any functor `N : CommAlgCat k ⥤ AddCommGrpCat`, the
*Hodge–Tate map* `hodgeTateMap` sends a degree-`q` Hodge cohomology class on `N` to the total
cohomology `TotalExt (B ⋙ N) (genericAddCommGrp p R)` by pulling back along `toSqZero` and
composing with the `h`-th contraction power `contractionPow p R h`.

This file establishes the four structural properties of the Hodge–Tate map:
* homogeneity of degree `q + h` (`exists_hodgeTateMap_eq_directSumOf`);
* naturality in `N` (`mk₀_comp_hodgeTateMap`);
* `k`-linearity (`hodgeTateMap_comp_mk₀`);
* weight-`h` scaling: the scaling `(a, m) ↦ (a, t • m)` of Hodge cohomology becomes multiplication
  by `t ^ h` (`hodgeTateMap_scale`).

## Main definitions

* `TauCeti.PadicTest.HodgeTatePair.genericScalar` (`genericScalar_def`,
  `genericRingMap_genericScalar`): natural scalar family on Hodge–Tate pairs induced by
  `ψ : k →+* Localization.Away (p : R)`.
* `TauCeti.PadicTest.HodgeTatePair.freeModuleULiftEquiv` (`freeModuleULiftEquiv_apply`,
  `freeModuleULiftEquiv_symm_apply`, `freeModuleULiftEquiv_single`): reindexing equivalence between
  `ULift (Fin P.rank) → P.GenericRing` and `P.FreeModule`.
* `TauCeti.PadicTest.HodgeTatePair.toHodgePair` (`toHodgePair_obj_baseAlg`,
  `toHodgePair_obj_Index`, `toHodgePair_map_alg_apply`, `toHodgePair_map_mod_apply`): the functor
  `HodgeTatePair p R ⥤ CommAlgCat.HodgePair k` induced by `ψ : k →+* Localization.Away (p : R)`.
* `TauCeti.PadicTest.HodgeTatePair.SqZeroRing`, `TauCeti.PadicTest.HodgeTatePair.sqZeroMap`
  (`sqZeroMap_apply`, `sqZeroMap_id`, `sqZeroMap_comp`, `sqZeroMap_eq_sqZeroExt_map`): the trivial
  square-zero extension `T ⊕ M` of a pair and the ring map `(s, m) ↦ (f(s), φ₁ m)` underlying
  `toHodgePair ψ ⋙ CommAlgCat.HodgePair.sqZeroExt`, which does not depend on `ψ`.
* `TauCeti.PadicTest.HodgeTatePair.toHodgePairExteriorHom` (`toHodgePairExteriorHom_app_apply`,
  `whiskerLeft_moduleScalarAction_comp_toHodgePairExteriorHom`,
  `whiskerLeft_whiskerRight_scaleEnd_comp_toHodgePairExteriorHom`):
  the natural identification of exterior-algebra coefficients along `toHodgePair`, intertwining
  both scalar multiplication and module scaling.
* `TauCeti.PadicTest.HodgeTatePair.hodgeTateMap`: the Hodge–Tate map `λ_h`.

## Main results

* `TauCeti.PadicTest.HodgeTatePair.hodgeTateMap_def`: the unfolding of the definition.
* `TauCeti.PadicTest.HodgeTatePair.hodgeTateMap_apply`: `hodgeTateMap` is pull-back along
  `toSqZero` followed by Yoneda composition with `contractionPow p R h`.
* `TauCeti.PadicTest.HodgeTatePair.exists_hodgeTateMap_eq_directSumOf`: `hodgeTateMap` lands in
  degree `q + h`.
* `TauCeti.PadicTest.HodgeTatePair.mk₀_comp_hodgeTateMap`: `hodgeTateMap` is natural in `N`.
* `TauCeti.PadicTest.HodgeTatePair.hodgeTateMap_comp_mk₀`: `hodgeTateMap` is `k`-linear.
* `TauCeti.PadicTest.HodgeTatePair.hodgeTateMap_scale`: `hodgeTateMap` turns the scaling
  `(a, m) ↦ (a, t • m)` of Hodge cohomology into multiplication by `t ^ h`.

## References

* B. Bhatt, *The Hodge–Tate decomposition via perfectoid spaces*, §3.4 (construction of the
  Hodge–Tate map via pullback along the square-zero thickening and Yoneda composition with the
  contraction class).
* P. Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Forum Math. Pi 1 (2013), e1,
  Corollary 1.8.

The map constructed here is an adaptation to Hodge cohomology of functors on test rings;
bijectivity is not claimed.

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

section Scalar

variable {p : ℕ} [Fact p.Prime] {R k : Type u} [CommRing R] [CommRing k]

/-- The natural scalar family on Hodge–Tate pairs induced by `t : k` along
`ψ : k →+* Localization.Away (p : R)`. -/
noncomputable def genericScalar (ψ : k →+* Localization.Away (p : R)) (t : k)
    (P : HodgeTatePair p R) : P.GenericRing :=
  P.test.genericStructureMap (ψ t)

/-- Defining equation of `genericScalar`. -/
theorem genericScalar_def (ψ : k →+* Localization.Away (p : R)) (t : k)
    (P : HodgeTatePair p R) :
    genericScalar ψ t P = P.test.genericStructureMap (ψ t) :=
  (rfl)

/-- `genericScalar ψ t` is preserved by every morphism of Hodge–Tate pairs. -/
@[simp]
theorem genericRingMap_genericScalar (ψ : k →+* Localization.Away (p : R)) (t : k)
    {P Q : HodgeTatePair p R} (f : P ⟶ Q) :
    genericRingMap (c := P.test) f.testHom (genericScalar ψ t P) = genericScalar ψ t Q :=
  P.test.genericRingMap_genericStructureMap f.testHom (ψ t)

/-- Reindexing `ULift (Fin P.rank) → P.GenericRing` to `P.FreeModule = (Fin P.rank → P.GenericRing)`
along `Equiv.ulift`. -/
def freeModuleULiftEquiv (P : HodgeTatePair p R) :
    (ULift.{u} (Fin P.rank) → P.GenericRing) ≃ₗ[P.GenericRing] P.FreeModule :=
  LinearEquiv.funCongrLeft P.GenericRing P.GenericRing (Equiv.ulift (α := Fin P.rank)).symm

/-- `freeModuleULiftEquiv` evaluates at `i : Fin P.rank` by lifting `i`. -/
@[simp]
theorem freeModuleULiftEquiv_apply (P : HodgeTatePair p R)
    (x : ULift.{u} (Fin P.rank) → P.GenericRing) (i : Fin P.rank) :
    P.freeModuleULiftEquiv x i = x (ULift.up i) := by
  simp [freeModuleULiftEquiv]

/-- `freeModuleULiftEquiv.symm` evaluates at `i : ULift (Fin P.rank)` by unlifting `i`. -/
@[simp]
theorem freeModuleULiftEquiv_symm_apply (P : HodgeTatePair p R)
    (x : P.FreeModule) (i : ULift.{u} (Fin P.rank)) :
    P.freeModuleULiftEquiv.symm x i = x i.down := by
  simp [freeModuleULiftEquiv]

/-- The basis vector `e_i` of `ULift (Fin n) → T` corresponds to the basis vector `e_i` of
`T ^ n`. -/
@[simp]
theorem freeModuleULiftEquiv_single (P : HodgeTatePair p R) (i : Fin P.rank) :
    P.freeModuleULiftEquiv (Pi.single (ULift.up i) 1) = Pi.single i 1 := by
  ext j
  rw [freeModuleULiftEquiv_apply]
  exact congrFun (Pi.single_comp_equiv Equiv.ulift.symm (ULift.up i) 1) j

end Scalar

section ToHodgePair

variable (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] {k : Type u} [CommRing k]

/-- The functor `HodgeTatePair p R ⥤ CommAlgCat.HodgePair k` induced by
`ψ : k →+* Localization.Away (p : R)`, sending `(S, T ^ r)` to `(T, T ^ ULift (Fin r))` and
`(f, (φ₀, φ₁))` to `(f[1/p], φ₁)`. -/
@[expose]
noncomputable def toHodgePair (ψ : k →+* Localization.Away (p : R)) :
    HodgeTatePair p R ⥤ TauCeti.CommAlgCat.HodgePair.{u} k where
  obj P :=
    let : Algebra k P.GenericRing := (P.test.genericStructureMap.comp ψ).toAlgebra
    { baseAlg := CommAlgCat.of k P.GenericRing
      Index := ULift.{u} (Fin P.rank)
      fintypeIndex := inferInstance
      linearOrderIndex := Equiv.linearOrder Equiv.ulift }
  map {P Q} f :=
    let : Algebra k P.GenericRing := (P.test.genericStructureMap.comp ψ).toAlgebra
    letI : Algebra k Q.GenericRing := (Q.test.genericStructureMap.comp ψ).toAlgebra
    { alg := CommAlgCat.ofHom
        { (genericRingMap (c := P.test) f.testHom).toRingHom with
          commutes' := fun r ↦ P.test.genericRingMap_genericStructureMap f.testHom (ψ r) }
      mod :=
        Q.freeModuleULiftEquiv.symm.toLinearMap ∘ₛₗ
          (LinearMap.snd Q.GenericRing Q.GenericRing Q.FreeModule ∘ₛₗ f.modHom) ∘ₛₗ
          P.freeModuleULiftEquiv.toLinearMap }
  map_id P := by
    apply TauCeti.CommAlgCat.HodgePair.hom_ext
    · apply ConcreteCategory.hom_ext
      intro x
      simp [genericRingMap_id]
    · intro i
      have h (m : ULift.{u} (Fin P.rank) → P.GenericRing) :
          P.freeModuleULiftEquiv.symm (((𝟙 P : P ⟶ P).modHom (P.freeModuleULiftEquiv m)).snd) =
            m := by
        ext j
        rw [freeModuleULiftEquiv_symm_apply, id_modHom_apply]
        simp
      exact h (Pi.single i 1)
  map_comp {P Q W} f g := by
    apply TauCeti.CommAlgCat.HodgePair.hom_ext
    · apply ConcreteCategory.hom_ext
      intro x
      exact DFunLike.congr_fun (genericRingMap_comp (c := P.test) f.testHom g.testHom) x
    · intro i
      have h (m : ULift.{u} (Fin P.rank) → P.GenericRing) :
          W.freeModuleULiftEquiv.symm (((f ≫ g).modHom (P.freeModuleULiftEquiv m)).snd) =
            W.freeModuleULiftEquiv.symm
              ((g.modHom (Q.freeModuleULiftEquiv (Q.freeModuleULiftEquiv.symm
                ((f.modHom (P.freeModuleULiftEquiv m)).snd)))).snd) := by
        ext j
        simp only [freeModuleULiftEquiv_symm_apply, LinearEquiv.apply_symm_apply]
        exact congrFun
          (LinearMap.pairComp_apply_snd g.modHom f.modHom (P.freeModuleULiftEquiv m)) j.down
      exact h (Pi.single i 1)

/-- The underlying algebra of `(toHodgePair p R ψ).obj P` is `P.GenericRing` with the `k`-algebra
structure induced by `P.test.genericStructureMap.comp ψ`. -/
@[simp]
theorem toHodgePair_obj_baseAlg (ψ : k →+* Localization.Away (p : R)) (P : HodgeTatePair p R) :
    ((toHodgePair p R ψ).obj P).baseAlg =
      let : Algebra k P.GenericRing := (P.test.genericStructureMap.comp ψ).toAlgebra
      CommAlgCat.of k P.GenericRing :=
  (rfl)

/-- The index set of `(toHodgePair p R ψ).obj P` is `ULift (Fin P.rank)`. -/
@[simp]
theorem toHodgePair_obj_Index (ψ : k →+* Localization.Away (p : R)) (P : HodgeTatePair p R) :
    ((toHodgePair p R ψ).obj P).Index = ULift.{u} (Fin P.rank) :=
  (rfl)

/-- The algebra component of `(toHodgePair p R ψ).map f` acts as `genericRingMap f.testHom`. -/
@[simp]
theorem toHodgePair_map_alg_apply (ψ : k →+* Localization.Away (p : R))
    {P Q : HodgeTatePair p R} (f : P ⟶ Q) (x : P.GenericRing) :
    ((toHodgePair p R ψ).map f).alg x = genericRingMap (c := P.test) f.testHom x :=
  (rfl)

/-- The module component of `(toHodgePair p R ψ).map f` acts by conjugating `snd ∘ f.modHom` with
`freeModuleULiftEquiv`. -/
@[simp]
theorem toHodgePair_map_mod_apply (ψ : k →+* Localization.Away (p : R))
    {P Q : HodgeTatePair p R} (f : P ⟶ Q) (x : ULift.{u} (Fin P.rank) → P.GenericRing) :
    ((toHodgePair p R ψ).map f).mod x =
      Q.freeModuleULiftEquiv.symm (f.modHom (P.freeModuleULiftEquiv x)).snd :=
  (rfl)

/-- The natural comparison map
`toHodgePair p R ψ ⋙ CommAlgCat.HodgePair.exteriorAddCommGrp ⟶ exteriorAlg p R`
identifying exterior algebras along `freeModuleULiftEquiv`. -/
noncomputable def toHodgePairExteriorHom (ψ : k →+* Localization.Away (p : R)) :
    toHodgePair p R ψ ⋙ TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp ⟶ exteriorAlg p R where
  app P := AddCommGrpCat.ofHom
    (ExteriorAlgebra.map P.freeModuleULiftEquiv.toLinearMap).toRingHom.toAddMonoidHom
  naturality {P Q} f := AddCommGrpCat.ext fun x ↦ by
    let φ := LinearMap.snd Q.GenericRing Q.GenericRing Q.FreeModule ∘ₛₗ f.modHom
    have hlin : Q.freeModuleULiftEquiv.toLinearMap ∘ₛₗ
        (Q.freeModuleULiftEquiv.symm.toLinearMap ∘ₛₗ φ ∘ₛₗ P.freeModuleULiftEquiv.toLinearMap) =
        φ ∘ₛₗ P.freeModuleULiftEquiv.toLinearMap := by
      ext m i
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, freeModuleULiftEquiv_apply,
        freeModuleULiftEquiv_symm_apply]
    -- The `AddCommGrpCat.ext` goal compares the bundled composites
    -- `(toHodgePair p R ψ ⋙ exteriorAddCommGrp).map f ≫ app Q` and
    -- `app P ≫ (exteriorAlg p R).map f` applied to `x`. Unfolding `AddCommGrpCat` composition,
    -- `exteriorAddCommGrp_map_apply`, `toHodgePair_map_mod_apply` and `exteriorAlg_map_apply`
    -- (all `rfl` lemmas) turns its two sides into the two ends of this `calc`. `rw` cannot do this
    -- reduction: `app` has no lemma yet inside its own definition, and the semilinear types of
    -- the two sides agree only up to unfolding.
    calc
      ExteriorAlgebra.map Q.freeModuleULiftEquiv.toLinearMap
          (semilinearMap
            (Q.freeModuleULiftEquiv.symm.toLinearMap ∘ₛₗ φ ∘ₛₗ P.freeModuleULiftEquiv.toLinearMap)
            x)
        = semilinearMap
            (Q.freeModuleULiftEquiv.toLinearMap ∘ₛₗ
              (Q.freeModuleULiftEquiv.symm.toLinearMap ∘ₛₗ φ ∘ₛₗ
                P.freeModuleULiftEquiv.toLinearMap)) x := map_semilinearMap _ _ x
      _ = semilinearMap (φ ∘ₛₗ P.freeModuleULiftEquiv.toLinearMap) x := by rw [hlin]
      _ = semilinearMap φ (ExteriorAlgebra.map P.freeModuleULiftEquiv.toLinearMap x) :=
            (semilinearMap_map φ P.freeModuleULiftEquiv.toLinearMap x).symm

/-- At `P`, `(toHodgePairExteriorHom p R ψ).app P` is the exterior-algebra map induced by
`P.freeModuleULiftEquiv`. -/
theorem toHodgePairExteriorHom_app_apply (ψ : k →+* Localization.Away (p : R))
    (P : HodgeTatePair p R)
    (x : ExteriorAlgebra P.GenericRing (ULift.{u} (Fin P.rank) → P.GenericRing)) :
    (toHodgePairExteriorHom p R ψ).app P x =
      ExteriorAlgebra.map P.freeModuleULiftEquiv.toLinearMap x :=
  (rfl)

/-- `toHodgePairExteriorHom` intertwines `Functor.moduleScalarAction` on
`CommAlgCat.HodgePair.exteriorAlg` with `exteriorScalarEnd (genericScalar ψ t)`. -/
@[reassoc]
theorem whiskerLeft_moduleScalarAction_comp_toHodgePairExteriorHom
    (ψ : k →+* Localization.Away (p : R)) (t : k) :
    (toHodgePair p R ψ).whiskerLeft
        (TauCeti.CommAlgCat.HodgePair.exteriorAction t).asHom ≫
        toHodgePairExteriorHom p R ψ =
      toHodgePairExteriorHom p R ψ ≫
        exteriorScalarEnd (genericScalar ψ t) (genericRingMap_genericScalar ψ t) := by
  refine NatTrans.ext <| funext fun P ↦ AddCommGrpCat.ext fun x ↦ ?_
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app, AddCommGrpCat.comp_apply,
    AddCommGrpCat.comp_apply]
  -- `x` has the `forget₂`-wrapped functor-application type
  -- `(toHodgePair p R ψ ⋙ exteriorAddCommGrp).obj P`, which is definitionally
  -- `ExteriorAlgebra P.GenericRing (ULift (Fin P.rank) → P.GenericRing)` with the `k`-algebra
  -- structure `(P.test.genericStructureMap.comp ψ).toAlgebra`; re-type `x` as `y` so `rw` matches
  -- `toHodgePairExteriorHom_app_apply` and `algebraMap_smul` syntactically.
  let : Algebra k P.GenericRing := (P.test.genericStructureMap.comp ψ).toAlgebra
  let y : ExteriorAlgebra P.GenericRing (ULift.{u} (Fin P.rank) → P.GenericRing) := x
  have hsmul : ((TauCeti.CommAlgCat.HodgePair.exteriorAction t).asHom.app
      ((toHodgePair p R ψ).obj P)) y = t • y :=
    Functor.moduleScalarAction_app_apply
      (TauCeti.CommAlgCat.HodgePair.exteriorAlg ⋙ forget₂ (AlgCat.{u} k) (ModuleCat.{u} k))
      t ((toHodgePair p R ψ).obj P) y
  rw [hsmul, toHodgePairExteriorHom_app_apply p R ψ P (t • y),
    toHodgePairExteriorHom_app_apply p R ψ P y, exteriorScalarEnd_app_apply,
    ← algebraMap_smul P.GenericRing t y]
  exact map_smul (ExteriorAlgebra.map P.freeModuleULiftEquiv.toLinearMap) (genericScalar ψ t P) y

/-- `toHodgePairExteriorHom` intertwines the module-scaling site endomorphism
`CommAlgCat.HodgePair.scaleEnd t` with `scaleModule (genericScalar ψ t)`. -/
@[reassoc]
theorem whiskerLeft_whiskerRight_scaleEnd_comp_toHodgePairExteriorHom
    (ψ : k →+* Localization.Away (p : R)) (t : k) :
    (toHodgePair p R ψ).whiskerLeft
        (Functor.whiskerRight (TauCeti.CommAlgCat.HodgePair.scaleEnd t)
          TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp) ≫
        toHodgePairExteriorHom p R ψ =
      toHodgePairExteriorHom p R ψ ≫
        scaleModule (genericScalar ψ t) (genericRingMap_genericScalar ψ t) := by
  refine NatTrans.ext <| funext fun P ↦ AddCommGrpCat.ext fun x ↦ ?_
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply]
  -- Re-type `x` from the `forget₂`-wrapped functor application
  -- `(toHodgePair p R ψ ⋙ exteriorAddCommGrp).obj P` to its definitional carrier
  -- `ExteriorAlgebra P.GenericRing (ULift (Fin P.rank) → P.GenericRing)` so `rw` matches
  -- `exteriorAddCommGrp_map_scaleEnd_app` and `toHodgePairExteriorHom_app_apply` syntactically.
  let y : ExteriorAlgebra P.GenericRing (ULift.{u} (Fin P.rank) → P.GenericRing) := x
  let sU : (ULift.{u} (Fin P.rank) → P.GenericRing) →ₗ[P.GenericRing]
      (ULift.{u} (Fin P.rank) → P.GenericRing) := genericScalar ψ t P • LinearMap.id
  let sF : P.FreeModule →ₗ[P.GenericRing] P.FreeModule := genericScalar ψ t P • LinearMap.id
  have hlin : P.freeModuleULiftEquiv.toLinearMap ∘ₗ sU =
      sF ∘ₗ P.freeModuleULiftEquiv.toLinearMap := by
    ext m i
    simp [sU, sF]
  have hext : (ExteriorAlgebra.map P.freeModuleULiftEquiv.toLinearMap).comp
      (ExteriorAlgebra.map sU) =
        (ExteriorAlgebra.map sF).comp (ExteriorAlgebra.map P.freeModuleULiftEquiv.toLinearMap) := by
    rw [ExteriorAlgebra.map_comp_map, ExteriorAlgebra.map_comp_map, hlin]
  have hmap : TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp.map
      ((TauCeti.CommAlgCat.HodgePair.scaleEnd t).app ((toHodgePair p R ψ).obj P)) y =
      ExteriorAlgebra.map sU y :=
    TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp_map_scaleEnd_app t
      ((toHodgePair p R ψ).obj P) y
  rw [hmap, toHodgePairExteriorHom_app_apply p R ψ P (ExteriorAlgebra.map sU y),
    toHodgePairExteriorHom_app_apply p R ψ P y, scaleModule_app_apply]
  exact DFunLike.congr_fun hext y

end ToHodgePair

section SqZeroRing

open _root_.TrivSqZeroExt

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

/-- The trivial square-zero extension `T ⊕ M` of a Hodge–Tate pair, with `M` indexed by
`ULift (Fin r)` as in `toHodgePair`. -/
abbrev SqZeroRing (P : HodgeTatePair p R) : Type u :=
  TrivSqZeroExt P.GenericRing (ULift.{u} (Fin P.rank) → P.GenericRing)

/-- The map `T ⊕ M → T' ⊕ M'`, `(s, m) ↦ (f(s), φ₁ m)`, of a map of pairs `(f, (φ₀, φ₁))`: the
ring map underlying the map of `toHodgePair ψ ⋙ CommAlgCat.HodgePair.sqZeroExt`, which does not
depend on `ψ` (`sqZeroMap_eq_sqZeroExt_map`); here `ψ` is the identity of `R[1/p]`. -/
noncomputable def sqZeroMap {P Q : HodgeTatePair p R} (f : P ⟶ Q) : P.SqZeroRing →+* Q.SqZeroRing :=
  (CommAlgCat.HodgePair.sqZeroExt.map
    ((toHodgePair p R (RingHom.id (Localization.Away (p : R)))).map f)).hom.toRingHom

/-- `sqZeroMap f` sends `(s, m)` to `(f(s), φ₁ m)`. -/
theorem sqZeroMap_apply {P Q : HodgeTatePair p R} (f : P ⟶ Q) (x : P.SqZeroRing) :
    sqZeroMap f x = inl (genericRingMap (c := P.test) f.testHom x.fst) +
      inr (Q.freeModuleULiftEquiv.symm (f.modHom (P.freeModuleULiftEquiv x.snd)).snd) :=
  -- The carrier of `sqZeroExt.obj` is `P.SqZeroRing` only up to unfolding the `let` algebra
  -- structure of `toHodgePair`, so the main lemma is applied as a term rather than rewritten.
  CommAlgCat.HodgePair.sqZeroExt_map_hom_apply
    ((toHodgePair p R (RingHom.id (Localization.Away (p : R)))).map f) x

/-- The first component of `sqZeroMap f x` is the image of that of `x`. -/
@[simp]
theorem fst_sqZeroMap {P Q : HodgeTatePair p R} (f : P ⟶ Q) (x : P.SqZeroRing) :
    (sqZeroMap f x).fst = genericRingMap (c := P.test) f.testHom x.fst := by
  rw [sqZeroMap_apply, fst_add, fst_inl, fst_inr, add_zero]

/-- The second component of `sqZeroMap f x` is `φ₁` of that of `x`. -/
@[simp]
theorem snd_sqZeroMap {P Q : HodgeTatePair p R} (f : P ⟶ Q) (x : P.SqZeroRing) :
    (sqZeroMap f x).snd =
      Q.freeModuleULiftEquiv.symm (f.modHom (P.freeModuleULiftEquiv x.snd)).snd := by
  rw [sqZeroMap_apply, snd_add, snd_inl, snd_inr, zero_add]

/-- `sqZeroMap` sends identities to identities. -/
@[simp]
theorem sqZeroMap_id (P : HodgeTatePair p R) : sqZeroMap (𝟙 P) = RingHom.id P.SqZeroRing := by
  refine RingHom.ext fun x ↦ TrivSqZeroExt.ext ?_ ?_
  · rw [fst_sqZeroMap, id_testHom, id_def, genericRingMap_id, AlgHom.id_apply, RingHom.id_apply]
  · rw [snd_sqZeroMap, id_modHom_apply, LinearEquiv.symm_apply_apply, RingHom.id_apply]

/-- `sqZeroMap` sends composites to composites. -/
theorem sqZeroMap_comp {P Q W : HodgeTatePair p R} (f : P ⟶ Q) (g : Q ⟶ W) :
    sqZeroMap (f ≫ g) = (sqZeroMap g).comp (sqZeroMap f) := by
  refine RingHom.ext fun x ↦ TrivSqZeroExt.ext ?_ ?_
  · rw [RingHom.comp_apply, fst_sqZeroMap, fst_sqZeroMap, fst_sqZeroMap, comp_testHom, comp_def,
      genericRingMap_comp, AlgHom.comp_apply]
  · rw [RingHom.comp_apply, snd_sqZeroMap, snd_sqZeroMap, snd_sqZeroMap, comp_modHom_apply,
      LinearEquiv.apply_symm_apply]

/-- `sqZeroMap` sends composites to composites, on elements. -/
@[simp]
theorem sqZeroMap_comp_apply {P Q W : HodgeTatePair p R} (f : P ⟶ Q) (g : Q ⟶ W)
    (x : P.SqZeroRing) : sqZeroMap (f ≫ g) x = sqZeroMap g (sqZeroMap f x) := by
  rw [sqZeroMap_comp, RingHom.comp_apply]

/-- `sqZeroMap` is the map of trivial square-zero extensions of `toHodgePair ψ ⋙ sqZeroExt`. -/
theorem sqZeroMap_eq_sqZeroExt_map {k : Type u} [CommRing k] (ψ : k →+* Localization.Away (p : R))
    {P Q : HodgeTatePair p R} (f : P ⟶ Q)
    (x : P.SqZeroRing) :
    sqZeroMap f x = (CommAlgCat.HodgePair.sqZeroExt.map ((toHodgePair p R ψ).map f)).hom x := by
  rw [sqZeroMap_apply]
  exact (CommAlgCat.HodgePair.sqZeroExt_map_hom_apply ((toHodgePair p R ψ).map f) x).symm

end SqZeroRing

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
    Ext.{t} (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N)
        TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp q →+
      TotalExt.{w} (B ⋙ N) (genericAddCommGrp p R) :=
  Functor.weightedExtComparison (toHodgePair p R ψ) (toHodgePairExteriorHom p R ψ)
    (contractionCocycle p R).extClass (exteriorProj p R) (Functor.whiskerRight toSqZero N) h q

/-- `hodgeTateMap` unfolded to `Functor.weightedExtComparison`: the definition is not exposed, so
other modules rewrite with this lemma. -/
theorem hodgeTateMap_def (ψ : k →+* Localization.Away (p : R))
    {B : HodgeTatePair p R ⥤ CommAlgCat.{u} k}
    (toSqZero : B ⟶ toHodgePair p R ψ ⋙ TauCeti.CommAlgCat.HodgePair.sqZeroExt)
    (N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (h q : ℕ) :
    hodgeTateMap.{t, w} ψ toSqZero N h q =
      Functor.weightedExtComparison (toHodgePair p R ψ) (toHodgePairExteriorHom p R ψ)
        (contractionCocycle p R).extClass (exteriorProj p R) (Functor.whiskerRight toSqZero N)
        h q := by
  rw [hodgeTateMap]

/-- Unfolding `hodgeTateMap` in terms of `totalExtComparison` and `contractionPow`. -/
theorem hodgeTateMap_apply (ψ : k →+* Localization.Away (p : R))
    {B : HodgeTatePair p R ⥤ CommAlgCat.{u} k}
    (toSqZero : B ⟶ toHodgePair p R ψ ⋙ TauCeti.CommAlgCat.HodgePair.sqZeroExt)
    (N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (h q : ℕ)
    (x : Ext.{t} (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N)
      TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp q) :
    hodgeTateMap.{t, w} ψ toSqZero N h q x =
      TotalExt.comp
        (Functor.totalExtComparison (toHodgePair p R ψ) (toHodgePairExteriorHom p R ψ)
          (Functor.whiskerRight toSqZero N) (DirectSum.of _ q x))
        (contractionPow.{w} p R h) := by
  rw [hodgeTateMap, Functor.weightedExtComparison_apply, contractionPow_def,
    FunctorCocycle.totalExtClass_def]

/-- **Degree of the Hodge–Tate map.** For a Hodge class `x` of degree `q`, `hodgeTateMap` lands in
homogeneous degree `q + h`. -/
theorem exists_hodgeTateMap_eq_directSumOf (ψ : k →+* Localization.Away (p : R))
    {B : HodgeTatePair p R ⥤ CommAlgCat.{u} k}
    (toSqZero : B ⟶ toHodgePair p R ψ ⋙ TauCeti.CommAlgCat.HodgePair.sqZeroExt)
    (N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (h q : ℕ)
    (x : Ext.{t} (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N)
      TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp q) :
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
    (x : Ext.{t} (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N)
      TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp q) :
    TotalExt.comp (TotalExt.mk₀ (B.whiskerLeft γ)) (hodgeTateMap.{t, w} ψ toSqZero N h q x) =
      hodgeTateMap.{t, w} ψ toSqZero M h q
        ((Ext.mk₀ (TauCeti.CommAlgCat.HodgePair.sqZeroExt.whiskerLeft γ)).comp x (zero_add q)) :=
  Functor.mk₀_comp_weightedExtComparison (toHodgePair p R ψ) (toHodgePairExteriorHom p R ψ)
    (contractionCocycle p R).extClass (exteriorProj p R)
    (by
      ext P
      simp [NatTrans.naturality])
    h q x

/-- **`k`-linearity of the Hodge–Tate map.** Pushing a Hodge class forward by scalar multiplication
by `t : k` on exterior forms corresponds under `hodgeTateMap` to multiplying by `t` on
`genericAddCommGrp p R`. -/
theorem hodgeTateMap_comp_mk₀ (ψ : k →+* Localization.Away (p : R))
    {B : HodgeTatePair p R ⥤ CommAlgCat.{u} k}
    (toSqZero : B ⟶ toHodgePair p R ψ ⋙ TauCeti.CommAlgCat.HodgePair.sqZeroExt)
    (N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (t : k) (h q : ℕ)
    (x : Ext.{t} (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N)
      TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp q) :
    hodgeTateMap.{t, w} ψ toSqZero N h q
        (x.comp
          (Ext.mk₀ (TauCeti.CommAlgCat.HodgePair.exteriorAction t).asHom) (add_zero q)) =
      TotalExt.comp (hodgeTateMap.{t, w} ψ toSqZero N h q x)
        (TotalExt.mk₀
          (genericScalarEnd (genericScalar ψ t) (genericRingMap_genericScalar ψ t))) := by
  -- `weightedExtComparison` takes the class in the form `DirectSum.of _ 1 extClass`.
  have hκ := commute_totalExtClass_exteriorScalarEnd.{w}
    (genericScalar ψ t) (genericRingMap_genericScalar ψ t)
  rw [FunctorCocycle.totalExtClass_def] at hκ
  rw [hodgeTateMap]
  exact Functor.weightedExtComparison_comp_mk₀ (toHodgePair p R ψ) (toHodgePairExteriorHom p R ψ)
    (contractionCocycle p R).extClass (exteriorProj p R) (Functor.whiskerRight toSqZero N)
    (whiskerLeft_moduleScalarAction_comp_toHodgePairExteriorHom p R ψ t) hκ
    (exteriorScalarEnd_comp_exteriorProj (genericScalar ψ t) (genericRingMap_genericScalar ψ t))
    h q x

/-- **Weight-`h` scaling of the Hodge–Tate map.** Pulling a Hodge class back along the module
scaling `(a, m) ↦ (a, t • m)` of `CommAlgCat.HodgePair k` multiplies `hodgeTateMap` by `t ^ h`. -/
theorem hodgeTateMap_scale (ψ : k →+* Localization.Away (p : R))
    {B : HodgeTatePair p R ⥤ CommAlgCat.{u} k}
    (toSqZero : B ⟶ toHodgePair p R ψ ⋙ TauCeti.CommAlgCat.HodgePair.sqZeroExt)
    (N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (t : k) (h q : ℕ)
    (x : Ext.{t} (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N)
      TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp q) :
    hodgeTateMap.{t, w} ψ toSqZero N h q
        ((Ext.mk₀
          (Functor.whiskerRight (TauCeti.CommAlgCat.HodgePair.scaleEnd t)
            (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N))).comp x (zero_add q)) =
      TotalExt.comp (hodgeTateMap.{t, w} ψ toSqZero N h q x)
        (TotalExt.mk₀ (genericScalarEnd (fun P ↦ genericScalar ψ t P ^ h)
          (fun f ↦ by rw [map_pow, genericRingMap_genericScalar]))) := by
  -- `weightedExtComparison` takes the class in the form `DirectSum.of _ 1 extClass`.
  have hsκ := scaleModule_comp_totalExtClass.{w}
    (genericScalar ψ t) (genericRingMap_genericScalar ψ t)
  have hmκ := commute_totalExtClass_exteriorScalarEnd.{w}
    (genericScalar ψ t) (genericRingMap_genericScalar ψ t)
  rw [FunctorCocycle.totalExtClass_def] at hsκ hmκ
  have hscale := Functor.weightedExtComparison_scale_whiskerRight
    (toHodgePair p R ψ) (toHodgePairExteriorHom p R ψ)
    (contractionCocycle p R).extClass (exteriorProj p R) (Functor.whiskerRight toSqZero N)
    (TauCeti.CommAlgCat.HodgePair.scaleEnd t)
    (whiskerLeft_whiskerRight_scaleEnd_comp_toHodgePairExteriorHom p R ψ t) hsκ hmκ
    (by rw [scaleModule_comp_exteriorProj, Category.comp_id])
    (exteriorScalarEnd_comp_exteriorProj (genericScalar ψ t) (genericRingMap_genericScalar ψ t))
    h q x
  rw [hodgeTateMap, hscale, TotalExt.comp_mk₀_id,
    TotalExt.mk₀_pow (End.of (genericScalarEnd (genericScalar ψ t)
      (genericRingMap_genericScalar ψ t))) h,
    genericScalarEnd_pow]

end HodgeTateMap

end TauCeti.PadicTest.HodgeTatePair
