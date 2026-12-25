/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.UliftCoeff
public import TauCeti.RingTheory.Perfectoid.PadicTest.HodgeTatePair.HodgeTateMap

/-!
# The Hodge–Tate map with raised coefficients

`TauCeti.PadicTest.HodgeTatePair.hodgeTateMap` is defined for Hodge classes with coefficients in
`AddCommGrpCat.{u}`. Classes whose coefficients are raised to a larger universe by
`CategoryTheory.Functor.uliftCoeff` (whiskering with `AddCommGrpCat.uliftFunctor`), such as point
classes, need the same map one universe up. `raisedHodgeTateMap` is built from the data of
`hodgeTateMap` with every coefficient functor, natural transformation and the contraction class
raised, and raising commutes with the Hodge–Tate map.

## Main definitions

* `TauCeti.PadicTest.HodgeTatePair.raisedHodgeTateMap`: the Hodge–Tate map on Hodge classes with
  coefficients raised by `Functor.uliftCoeff`.

## Main results

* `TauCeti.PadicTest.HodgeTatePair.raisedHodgeTateMap_def`: the unfolding of the definition.
* `TauCeti.PadicTest.HodgeTatePair.mk₀_comp_raisedHodgeTateMap`: naturality in the coefficient
  functor.
* `TauCeti.PadicTest.HodgeTatePair.raisedHodgeTateMap_mapExactFunctor`: the raised map of a raised
  class is the raised image of `hodgeTateMap` of the class.
* `TauCeti.PadicTest.HodgeTatePair.raisedHodgeTateMap_comp_mk₀`: `k`-linearity.
-/

public section

open CategoryTheory Abelian

universe t t' w w' s u

namespace TauCeti.PadicTest.HodgeTatePair

variable {p : ℕ} [Fact p.Prime] {R k : Type u} [CommRing R] [CommRing k]
  [HasExt.{w} (HodgeTatePair p R ⥤ AddCommGrpCat.{u})]
  [HasExt.{t'} (TauCeti.CommAlgCat.HodgePair.{u} k ⥤ AddCommGrpCat.{max u s})]
  [HasExt.{w'} (HodgeTatePair p R ⥤ AddCommGrpCat.{max u s})]

/-- The *Hodge–Tate map with raised coefficients*: `hodgeTateMap` for Hodge classes with
coefficients raised by `Functor.uliftCoeff`, built from the raised comparison data. -/
noncomputable def raisedHodgeTateMap (ψ : k →+* Localization.Away (p : R))
    {B : HodgeTatePair p R ⥤ CommAlgCat.{u} k}
    (toSqZero : B ⟶ toHodgePair p R ψ ⋙ TauCeti.CommAlgCat.HodgePair.sqZeroExt)
    (N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (h q : ℕ) :
    Ext.{t'} ((Functor.uliftCoeff.{s, u} _).obj (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N))
        ((Functor.uliftCoeff.{s, u} _).obj TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp) q →+
      TotalExt.{w'} ((Functor.uliftCoeff.{s, u} _).obj (B ⋙ N))
        ((Functor.uliftCoeff.{s, u} _).obj (genericAddCommGrp p R)) :=
  Functor.weightedExtComparison (toHodgePair p R ψ)
    ((Functor.uliftCoeff.{s, u} _).map (toHodgePairExteriorHom p R ψ))
    ((contractionCocycle p R).extClass.{w}.mapExactFunctor (Functor.uliftCoeff.{s, u} _))
    ((Functor.uliftCoeff.{s, u} _).map (exteriorProj p R))
    ((Functor.uliftCoeff.{s, u} _).map (Functor.whiskerRight toSqZero N)) h q

/-- `raisedHodgeTateMap` unfolded: the definition is not exposed, so other modules rewrite with
this lemma. -/
theorem raisedHodgeTateMap_def (ψ : k →+* Localization.Away (p : R))
    {B : HodgeTatePair p R ⥤ CommAlgCat.{u} k}
    (toSqZero : B ⟶ toHodgePair p R ψ ⋙ TauCeti.CommAlgCat.HodgePair.sqZeroExt)
    (N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (h q : ℕ) :
    raisedHodgeTateMap.{t', w, w', s} ψ toSqZero N h q =
      Functor.weightedExtComparison (toHodgePair p R ψ)
        ((Functor.uliftCoeff.{s, u} _).map (toHodgePairExteriorHom p R ψ))
        ((contractionCocycle p R).extClass.{w}.mapExactFunctor (Functor.uliftCoeff.{s, u} _))
        ((Functor.uliftCoeff.{s, u} _).map (exteriorProj p R))
        ((Functor.uliftCoeff.{s, u} _).map (Functor.whiskerRight toSqZero N)) h q := by
  rw [raisedHodgeTateMap]

/-- **Naturality of the raised Hodge–Tate map.** For a natural transformation `γ : M ⟶ N`, pulling
back along the raised `B.whiskerLeft γ` commutes with `raisedHodgeTateMap`. -/
theorem mk₀_comp_raisedHodgeTateMap (ψ : k →+* Localization.Away (p : R))
    {B : HodgeTatePair p R ⥤ CommAlgCat.{u} k}
    (toSqZero : B ⟶ toHodgePair p R ψ ⋙ TauCeti.CommAlgCat.HodgePair.sqZeroExt)
    {M N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}} (γ : M ⟶ N) (h q : ℕ)
    (x : Ext.{t'} ((Functor.uliftCoeff.{s, u} _).obj (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N))
      ((Functor.uliftCoeff.{s, u} _).obj TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp) q) :
    TotalExt.comp (TotalExt.mk₀ ((Functor.uliftCoeff.{s, u} _).map (B.whiskerLeft γ)))
        (raisedHodgeTateMap ψ toSqZero N h q x) =
      raisedHodgeTateMap ψ toSqZero M h q
        ((Ext.mk₀ ((Functor.uliftCoeff.{s, u} _).map
          (TauCeti.CommAlgCat.HodgePair.sqZeroExt.whiskerLeft γ))).comp x (zero_add q)) := by
  have h₀ : B.whiskerLeft γ ≫ Functor.whiskerRight toSqZero N =
      Functor.whiskerRight toSqZero M ≫
        (toHodgePair p R ψ).whiskerLeft (TauCeti.CommAlgCat.HodgePair.sqZeroExt.whiskerLeft γ) := by
    ext P
    simp [NatTrans.naturality]
  have hab : (Functor.uliftCoeff.{s, u} _).map (B.whiskerLeft γ) ≫
      (Functor.uliftCoeff.{s, u} _).map (Functor.whiskerRight toSqZero N) =
      (Functor.uliftCoeff.{s, u} _).map (Functor.whiskerRight toSqZero M) ≫
        (toHodgePair p R ψ).whiskerLeft ((Functor.uliftCoeff.{s, u} _).map
          (TauCeti.CommAlgCat.HodgePair.sqZeroExt.whiskerLeft γ)) := by
    rw [← Functor.map_comp, h₀, Functor.map_comp]
    -- raising commutes with whiskering on the left by `toHodgePair p R ψ`
    rfl
  rw [raisedHodgeTateMap, raisedHodgeTateMap, Functor.mk₀_comp_weightedExtComparison _ _ _ _ hab]

/-- **Raising commutes with the Hodge–Tate map.** The raised Hodge–Tate map of a raised class is the
raised Hodge–Tate map of the class. -/
theorem raisedHodgeTateMap_mapExactFunctor
    [HasExt.{t} (TauCeti.CommAlgCat.HodgePair.{u} k ⥤ AddCommGrpCat.{u})]
    (ψ : k →+* Localization.Away (p : R))
    {B : HodgeTatePair p R ⥤ CommAlgCat.{u} k}
    (toSqZero : B ⟶ toHodgePair p R ψ ⋙ TauCeti.CommAlgCat.HodgePair.sqZeroExt)
    (N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (h q : ℕ)
    (x : Ext.{t} (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N)
      TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp q) :
    raisedHodgeTateMap.{t', w, w', s, u} ψ toSqZero N h q
        (x.mapExactFunctor.{t, t'} (Functor.uliftCoeff.{s, u} _)) =
      TotalExt.map.{w, w'} (Functor.uliftCoeff.{s, u} _)
        (hodgeTateMap.{t, w} ψ toSqZero N h q x) := by
  have key : TotalExt.map.{w, w'} (Functor.uliftCoeff.{s, u} _)
      (TotalExt.map.{t, w} ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj (toHodgePair p R ψ))
        (DirectSum.of _ q x)) =
      TotalExt.map.{t', w'}
        ((Functor.whiskeringLeft _ _ AddCommGrpCat.{max u s}).obj (toHodgePair p R ψ))
        (DirectSum.of _ q (x.mapExactFunctor (Functor.uliftCoeff.{s, u} _))) := by
    rw [TotalExt.map_map, ← TotalExt.map_of, TotalExt.map_map]
    -- both composites send `F` to `toHodgePair p R ψ ⋙ F ⋙ AddCommGrpCat.uliftFunctor`
    rfl
  have hpow (a : TotalExt.{w} (exteriorAlg p R) (exteriorAlg p R)) (n : ℕ) :
      TotalExt.map.{w, w'} (Functor.uliftCoeff.{s, u} _) (a ^ n) =
        TotalExt.map.{w, w'} (Functor.uliftCoeff.{s, u} _) a ^ n :=
    by simpa only [TotalExt.mapRingHom_apply] using
      map_pow (TotalExt.mapRingHom.{w, w'} (Functor.uliftCoeff.{s, u} _) _) a n
  rw [raisedHodgeTateMap, hodgeTateMap_apply, contractionPow_def,
    FunctorCocycle.totalExtClass_def, Functor.weightedExtComparison_apply,
    Functor.totalExtComparison_apply,
    Functor.totalExtComparison_apply, TotalExt.map_comp, TotalExt.map_comp, TotalExt.map_comp,
    TotalExt.map_comp, TotalExt.map_mk₀, TotalExt.map_mk₀, TotalExt.map_mk₀, hpow, key]
  simp only [TotalExt.map_of]
  -- `(whiskeringLeft _ _ _).obj φ` of a raised functor `F ⋙ AddCommGrpCat.uliftFunctor` and the
  -- raised `φ ⋙ F` are both `φ ⋙ F ⋙ AddCommGrpCat.uliftFunctor`
  rfl

/-- **`k`-linearity of the raised Hodge–Tate map.** Pushing a raised Hodge class forward by the
raised scalar multiplication by `a : k` on exterior forms corresponds under `raisedHodgeTateMap` to
the raised multiplication by `a` on `genericAddCommGrp p R`. -/
theorem raisedHodgeTateMap_comp_mk₀ (ψ : k →+* Localization.Away (p : R))
    {B : HodgeTatePair p R ⥤ CommAlgCat.{u} k}
    (toSqZero : B ⟶ toHodgePair p R ψ ⋙ TauCeti.CommAlgCat.HodgePair.sqZeroExt)
    (N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (a : k) (h q : ℕ)
    (x : Ext.{t'} ((Functor.uliftCoeff.{s, u} _).obj (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N))
      ((Functor.uliftCoeff.{s, u} _).obj TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp) q) :
    raisedHodgeTateMap ψ toSqZero N h q
        (x.comp (Ext.mk₀ ((Functor.uliftCoeff.{s, u} _).map
          (TauCeti.CommAlgCat.HodgePair.exteriorAction a).asHom)) (add_zero q)) =
      TotalExt.comp (raisedHodgeTateMap ψ toSqZero N h q x)
        (TotalExt.mk₀ ((Functor.uliftCoeff.{s, u} _).map
          (genericScalarEnd (genericScalar ψ a) (genericRingMap_genericScalar ψ a)))) := by
  have hβ : (toHodgePair p R ψ).whiskerLeft ((Functor.uliftCoeff.{s, u} _).map
        (TauCeti.CommAlgCat.HodgePair.exteriorAction a).asHom) ≫
        (Functor.uliftCoeff.{s, u} _).map (toHodgePairExteriorHom p R ψ) =
      (Functor.uliftCoeff.{s, u} _).map (toHodgePairExteriorHom p R ψ) ≫
        (Functor.uliftCoeff.{s, u} _).map
          (exteriorScalarEnd (genericScalar ψ a) (genericRingMap_genericScalar ψ a)) := by
    rw [← Functor.map_comp, ← whiskerLeft_moduleScalarAction_comp_toHodgePairExteriorHom,
      Functor.map_comp]
    -- raising commutes with whiskering on the left by `toHodgePair p R ψ`
    rfl
  have hκ : Commute (DirectSum.of _ 1 ((contractionCocycle p R).extClass.{w}.mapExactFunctor
        (Functor.uliftCoeff.{s, u} _)) : TotalExt.{w'} _ _)
      (TotalExt.mk₀ ((Functor.uliftCoeff.{s, u} _).map
        (exteriorScalarEnd (genericScalar ψ a) (genericRingMap_genericScalar ψ a)))) := by
    have hc := (commute_totalExtClass_exteriorScalarEnd.{w} (genericScalar ψ a)
      (genericRingMap_genericScalar ψ a)).map
        (TotalExt.mapRingHom.{w, w'} (Functor.uliftCoeff.{s, u} _) (exteriorAlg p R))
    rw [FunctorCocycle.totalExtClass_def] at hc
    rw [TotalExt.mapRingHom_apply, TotalExt.mapRingHom_apply, TotalExt.map_of,
      TotalExt.map_mk₀] at hc
    exact hc
  have hπ : (Functor.uliftCoeff.{s, u} _).map
        (exteriorScalarEnd (genericScalar ψ a) (genericRingMap_genericScalar ψ a)) ≫
        (Functor.uliftCoeff.{s, u} _).map (exteriorProj p R) =
      (Functor.uliftCoeff.{s, u} _).map (exteriorProj p R) ≫
        (Functor.uliftCoeff.{s, u} _).map
          (genericScalarEnd (genericScalar ψ a) (genericRingMap_genericScalar ψ a)) := by
    rw [← Functor.map_comp, exteriorScalarEnd_comp_exteriorProj, Functor.map_comp]
  rw [raisedHodgeTateMap]
  exact Functor.weightedExtComparison_comp_mk₀ _ _ _ _ _ hβ hκ hπ h q x

end TauCeti.PadicTest.HodgeTatePair
