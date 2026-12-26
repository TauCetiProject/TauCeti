/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.UliftCoeff
public import TauCeti.RingTheory.Perfectoid.PadicTest.HodgeTatePair.HodgeTateMap

import TauCeti.Algebra.Homology.Ext.YonedaPower

/-!
# The Hodge–Tate map with raised coefficients

`TauCeti.PadicTest.HodgeTatePair.hodgeTateMap` is defined for Hodge classes with coefficients in
`AddCommGrpCat.{u}`. Classes whose coefficients are raised to a larger universe by
`CategoryTheory.Functor.uliftCoeff` (whiskering with `AddCommGrpCat.uliftFunctor`), such as point
classes, need the same map one universe up. `raisedHodgeTateMap` is built from the data of
`hodgeTateMap` with every coefficient functor, natural transformation and the contraction class
raised, and raising commutes with the Hodge–Tate map.

## Main definitions

* `TauCeti.PadicTest.HodgeTatePair.raisedContractionCocycle`: the raised contraction cocycle, whose
  class is the raised contraction class (`mapExactFunctor_contractionCocycle_extClass`).
* `TauCeti.PadicTest.HodgeTatePair.raisedHodgeTateMap`: the Hodge–Tate map on Hodge classes with
  coefficients raised by `Functor.uliftCoeff`.

## Main results

* `TauCeti.PadicTest.HodgeTatePair.raisedHodgeTateMap_def`: the unfolding of the definition.
* `TauCeti.PadicTest.HodgeTatePair.mk₀_comp_raisedHodgeTateMap`: naturality in the coefficient
  functor.
* `TauCeti.PadicTest.HodgeTatePair.raisedHodgeTateMap_mapExactFunctor`: the raised map of a raised
  class is the raised image of `hodgeTateMap` of the class.
* `TauCeti.PadicTest.HodgeTatePair.raisedHodgeTateMap_comp_mk₀`: `k`-linearity.
* `TauCeti.PadicTest.HodgeTatePair.exists_raisedHodgeTateMap_eq_directSumOf`: the map lands in
  degree `q + h`.
* `TauCeti.PadicTest.HodgeTatePair.raisedHodgeTateMap_scale`: weight-`h` scaling.

## Provenance

Adapted, through `TauCeti.RingTheory.Perfectoid.PadicTest.HodgeTatePair.HodgeTateMap`, from
`grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/HodgeTate/Map.lean` (`New.Variety.hodgeTateMap`,
`New.Variety.hodgeTateMap_map`, `New.Variety.hodgeTateMap_scale`).
-/

public section

open CategoryTheory Abelian

universe t t' w w' s u

namespace TauCeti.PadicTest.HodgeTatePair

section RaisedData

variable (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]

/-- The raised exterior algebras. -/
noncomputable abbrev raisedExteriorAlg : HodgeTatePair p R ⥤ AddCommGrpCat.{max u s} :=
  (Functor.uliftCoeff.{s, u} _).obj (exteriorAlg p R)

/-- The raised generic rings. -/
noncomputable abbrev raisedGenericAddCommGrp : HodgeTatePair p R ⥤ AddCommGrpCat.{max u s} :=
  (Functor.uliftCoeff.{s, u} _).obj (genericAddCommGrp p R)

/-- The raised projection of the exterior algebras to the generic rings. -/
noncomputable abbrev raisedExteriorProj :
    raisedExteriorAlg.{s, u} p R ⟶ raisedGenericAddCommGrp.{s, u} p R :=
  (Functor.uliftCoeff.{s, u} _).map (exteriorProj p R)

/-- The raised contraction cocycle. -/
noncomputable abbrev raisedContractionCocycle :
    FunctorCocycle (raisedExteriorAlg.{s, u} p R) (raisedExteriorAlg.{s, u} p R) :=
  (contractionCocycle p R).whiskerRight AddCommGrpCat.uliftFunctor.{s, u}

/-- The raised contraction class is the class of the raised contraction cocycle. -/
theorem mapExactFunctor_contractionCocycle_extClass
    [HasExt.{w} (HodgeTatePair p R ⥤ AddCommGrpCat.{u})]
    [HasExt.{w'} (HodgeTatePair p R ⥤ AddCommGrpCat.{max u s})] :
    (contractionCocycle p R).extClass.{w}.mapExactFunctor (Functor.uliftCoeff.{s, u} _) =
      (raisedContractionCocycle.{s, u} p R).extClass.{w'} :=
  FunctorCocycle.mapExactFunctor_extClass_whiskeringRight _ _

/-- The class of the raised contraction cocycle in `TotalExt` is the raised image of the class of
the contraction cocycle. -/
theorem map_totalExtClass_contractionCocycle
    [HasExt.{w} (HodgeTatePair p R ⥤ AddCommGrpCat.{u})]
    [HasExt.{w'} (HodgeTatePair p R ⥤ AddCommGrpCat.{max u s})] :
    TotalExt.map.{w, w'} (Functor.uliftCoeff.{s, u} _) (contractionCocycle p R).totalExtClass =
      DirectSum.of _ 1 (raisedContractionCocycle.{s, u} p R).extClass := by
  rw [FunctorCocycle.totalExtClass_def, TotalExt.map_of,
    mapExactFunctor_contractionCocycle_extClass]

end RaisedData

variable {p : ℕ} [Fact p.Prime] {R k : Type u} [CommRing R] [CommRing k]
  [HasExt.{t'} (TauCeti.CommAlgCat.HodgePair.{u} k ⥤ AddCommGrpCat.{max u s})]
  [HasExt.{w'} (HodgeTatePair p R ⥤ AddCommGrpCat.{max u s})]

omit [HasExt.{t'} (TauCeti.CommAlgCat.HodgePair.{u} k ⥤ AddCommGrpCat.{max u s})] in
/-- The raised contraction class commutes with the raised scalar multiplications (the raised
`commute_totalExtClass_exteriorScalarEnd`). -/
theorem commute_raisedContractionCocycle_exteriorScalarEnd
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q) :
    Commute (DirectSum.of _ 1 (raisedContractionCocycle.{s, u} p R).extClass : TotalExt.{w'} _ _)
      (TotalExt.mk₀ ((Functor.uliftCoeff.{s, u} _).map (exteriorScalarEnd a ha))) := by
  -- the statement does not mention unraised `Ext` groups, so any choice of them will do
  have := HasExt.standard (HodgeTatePair p R ⥤ AddCommGrpCat.{u})
  have hc := (commute_totalExtClass_exteriorScalarEnd a ha).map
    (TotalExt.mapRingHom (Functor.uliftCoeff.{s, u} _) (exteriorAlg p R))
  rwa [TotalExt.mapRingHom_apply, TotalExt.mapRingHom_apply, map_totalExtClass_contractionCocycle,
    TotalExt.map_mk₀] at hc

omit [HasExt.{t'} (TauCeti.CommAlgCat.HodgePair.{u} k ⥤ AddCommGrpCat.{max u s})] in
/-- The raised contraction class has weight `1` under the raised module scalings (the raised
`scaleModule_comp_totalExtClass`). -/
theorem scaleModule_comp_raisedContractionCocycle_extClass
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q) :
    TotalExt.comp (TotalExt.mk₀ ((Functor.uliftCoeff.{s, u} _).map (scaleModule a ha)))
        (DirectSum.of _ 1 (raisedContractionCocycle.{s, u} p R).extClass : TotalExt.{w'} _ _) =
      TotalExt.comp (TotalExt.comp (DirectSum.of _ 1 (raisedContractionCocycle.{s, u} p R).extClass)
        (TotalExt.mk₀ ((Functor.uliftCoeff.{s, u} _).map (scaleModule a ha))))
        (TotalExt.mk₀ ((Functor.uliftCoeff.{s, u} _).map (exteriorScalarEnd a ha))) := by
  -- the statement does not mention unraised `Ext` groups, so any choice of them will do
  have := HasExt.standard (HodgeTatePair p R ⥤ AddCommGrpCat.{u})
  have hc := congrArg (TotalExt.map (Functor.uliftCoeff.{s, u} _))
    (scaleModule_comp_totalExtClass a ha)
  rwa [TotalExt.map_comp, TotalExt.map_comp, TotalExt.map_comp, TotalExt.map_mk₀,
    TotalExt.map_mk₀, map_totalExtClass_contractionCocycle] at hc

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
    (raisedContractionCocycle.{s, u} p R).extClass (raisedExteriorProj.{s, u} p R)
    ((Functor.uliftCoeff.{s, u} _).map (Functor.whiskerRight toSqZero N)) h q

/-- `raisedHodgeTateMap` unfolded: the definition is not exposed, so other modules rewrite with
this lemma. -/
theorem raisedHodgeTateMap_def (ψ : k →+* Localization.Away (p : R))
    {B : HodgeTatePair p R ⥤ CommAlgCat.{u} k}
    (toSqZero : B ⟶ toHodgePair p R ψ ⋙ TauCeti.CommAlgCat.HodgePair.sqZeroExt)
    (N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (h q : ℕ) :
    raisedHodgeTateMap.{t', w', s} ψ toSqZero N h q =
      Functor.weightedExtComparison (toHodgePair p R ψ)
        ((Functor.uliftCoeff.{s, u} _).map (toHodgePairExteriorHom p R ψ))
        (raisedContractionCocycle.{s, u} p R).extClass (raisedExteriorProj.{s, u} p R)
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
    rw [← Functor.map_comp, h₀, Functor.map_comp, Functor.uliftCoeff_map_whiskerLeft]
  rw [raisedHodgeTateMap, raisedHodgeTateMap, Functor.mk₀_comp_weightedExtComparison _ _ _ _ hab]

/-- **Raising commutes with the Hodge–Tate map.** `raisedHodgeTateMap` of the raised class `x` is
the image under raising coefficients of `hodgeTateMap` of `x`. -/
theorem raisedHodgeTateMap_mapExactFunctor
    [HasExt.{t} (TauCeti.CommAlgCat.HodgePair.{u} k ⥤ AddCommGrpCat.{u})]
    [HasExt.{w} (HodgeTatePair p R ⥤ AddCommGrpCat.{u})]
    (ψ : k →+* Localization.Away (p : R))
    {B : HodgeTatePair p R ⥤ CommAlgCat.{u} k}
    (toSqZero : B ⟶ toHodgePair p R ψ ⋙ TauCeti.CommAlgCat.HodgePair.sqZeroExt)
    (N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (h q : ℕ)
    (x : Ext.{t} (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N)
      TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp q) :
    raisedHodgeTateMap.{t', w', s, u} ψ toSqZero N h q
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
    Functor.weightedExtComparison_apply,
    Functor.totalExtComparison_apply,
    Functor.totalExtComparison_apply, TotalExt.map_comp, TotalExt.map_comp, TotalExt.map_comp,
    TotalExt.map_comp, TotalExt.map_mk₀, TotalExt.map_mk₀, TotalExt.map_mk₀, hpow,
    map_totalExtClass_contractionCocycle, key]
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
      Functor.map_comp, Functor.uliftCoeff_map_whiskerLeft]
  have hπ : (Functor.uliftCoeff.{s, u} _).map
        (exteriorScalarEnd (genericScalar ψ a) (genericRingMap_genericScalar ψ a)) ≫
        (Functor.uliftCoeff.{s, u} _).map (exteriorProj p R) =
      (Functor.uliftCoeff.{s, u} _).map (exteriorProj p R) ≫
        (Functor.uliftCoeff.{s, u} _).map
          (genericScalarEnd (genericScalar ψ a) (genericRingMap_genericScalar ψ a)) := by
    rw [← Functor.map_comp, exteriorScalarEnd_comp_exteriorProj, Functor.map_comp]
  rw [raisedHodgeTateMap]
  exact Functor.weightedExtComparison_comp_mk₀ _ _ _ _ _ hβ
    (commute_raisedContractionCocycle_exteriorScalarEnd _ _) hπ h q x

/-- **Degree of the raised Hodge–Tate map.** For a raised Hodge class `x` of degree `q`,
`raisedHodgeTateMap` lands in homogeneous degree `q + h`. -/
theorem exists_raisedHodgeTateMap_eq_directSumOf (ψ : k →+* Localization.Away (p : R))
    {B : HodgeTatePair p R ⥤ CommAlgCat.{u} k}
    (toSqZero : B ⟶ toHodgePair p R ψ ⋙ TauCeti.CommAlgCat.HodgePair.sqZeroExt)
    (N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (h q : ℕ)
    (x : Ext.{t'} ((Functor.uliftCoeff.{s, u} _).obj (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N))
      ((Functor.uliftCoeff.{s, u} _).obj TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp) q) :
    ∃ e : Ext.{w'} ((Functor.uliftCoeff.{s, u} _).obj (B ⋙ N))
        (raisedGenericAddCommGrp.{s, u} p R) (q + h),
      raisedHodgeTateMap ψ toSqZero N h q x = DirectSum.of _ (q + h) e := by
  have hd : q + h • 1 = q + h := by rw [smul_eq_mul, mul_one]
  rw [raisedHodgeTateMap, Functor.weightedExtComparison_eq_of, ← hd]
  exact ⟨_, rfl⟩

/-- **Weight-`h` scaling of the raised Hodge–Tate map.** Pulling a raised Hodge class back along
the module scaling `(a, m) ↦ (a, t • m)` of `CommAlgCat.HodgePair k` multiplies
`raisedHodgeTateMap` by `t ^ h`. -/
theorem raisedHodgeTateMap_scale (ψ : k →+* Localization.Away (p : R))
    {B : HodgeTatePair p R ⥤ CommAlgCat.{u} k}
    (toSqZero : B ⟶ toHodgePair p R ψ ⋙ TauCeti.CommAlgCat.HodgePair.sqZeroExt)
    (N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (t : k) (h q : ℕ)
    (x : Ext.{t'} ((Functor.uliftCoeff.{s, u} _).obj (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N))
      ((Functor.uliftCoeff.{s, u} _).obj TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp) q) :
    raisedHodgeTateMap ψ toSqZero N h q
        ((Ext.mk₀ (Functor.whiskerRight (TauCeti.CommAlgCat.HodgePair.scaleEnd t)
          ((Functor.uliftCoeff.{s, u} _).obj
            (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N)))).comp x (zero_add q)) =
      TotalExt.comp (raisedHodgeTateMap ψ toSqZero N h q x)
        (TotalExt.mk₀ ((Functor.uliftCoeff.{s, u} _).map
          (genericScalarEnd (fun P ↦ genericScalar ψ t P ^ h)
            (fun f ↦ by rw [map_pow, genericRingMap_genericScalar])))) := by
  have hβ : (toHodgePair p R ψ).whiskerLeft ((Functor.uliftCoeff.{s, u} _).map
        (Functor.whiskerRight (TauCeti.CommAlgCat.HodgePair.scaleEnd t)
          TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp)) ≫
        (Functor.uliftCoeff.{s, u} _).map (toHodgePairExteriorHom p R ψ) =
      (Functor.uliftCoeff.{s, u} _).map (toHodgePairExteriorHom p R ψ) ≫
        (Functor.uliftCoeff.{s, u} _).map
          (scaleModule (genericScalar ψ t) (genericRingMap_genericScalar ψ t)) := by
    rw [← Functor.uliftCoeff_map_whiskerLeft, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (whiskerLeft_whiskerRight_scaleEnd_comp_toHodgePairExteriorHom p R ψ t)
  have hsπ : (Functor.uliftCoeff.{s, u} _).map
        (scaleModule (genericScalar ψ t) (genericRingMap_genericScalar ψ t)) ≫
        raisedExteriorProj.{s, u} p R = raisedExteriorProj.{s, u} p R ≫ 𝟙 _ := by
    rw [← Functor.map_comp, scaleModule_comp_exteriorProj, Category.comp_id]
  have hmπ : (Functor.uliftCoeff.{s, u} _).map
        (exteriorScalarEnd (genericScalar ψ t) (genericRingMap_genericScalar ψ t)) ≫
        raisedExteriorProj.{s, u} p R =
      raisedExteriorProj.{s, u} p R ≫ (Functor.uliftCoeff.{s, u} _).map
        (genericScalarEnd (genericScalar ψ t) (genericRingMap_genericScalar ψ t)) := by
    rw [← Functor.map_comp, exteriorScalarEnd_comp_exteriorProj, Functor.map_comp]
  have hpow : (TotalExt.mk₀ ((Functor.uliftCoeff.{s, u} _).map
        (genericScalarEnd (genericScalar ψ t) (genericRingMap_genericScalar ψ t))) :
          TotalExt.{w'} _ _) ^ h =
      TotalExt.mk₀ ((Functor.uliftCoeff.{s, u} _).map
        (genericScalarEnd (fun P ↦ genericScalar ψ t P ^ h)
          (fun f ↦ by rw [map_pow, genericRingMap_genericScalar]))) := by
    have := HasExt.standard (HodgeTatePair p R ⥤ AddCommGrpCat.{u})
    rw [← genericScalarEnd_pow (genericScalar ψ t) (genericRingMap_genericScalar ψ t),
      ← TotalExt.map_mk₀, ← TotalExt.map_mk₀, ← TotalExt.mk₀_pow (End.of _) h,
      ← TotalExt.mapRingHom_apply, ← TotalExt.mapRingHom_apply, map_pow]
  rw [raisedHodgeTateMap, ← hpow]
  exact (Functor.weightedExtComparison_scale_whiskerRight _ _ _ _ _
    (TauCeti.CommAlgCat.HodgePair.scaleEnd t) hβ
    (scaleModule_comp_raisedContractionCocycle_extClass _ _)
    (commute_raisedContractionCocycle_exteriorScalarEnd _ _) hsπ hmπ h q x).trans
      (by rw [TotalExt.comp_mk₀_id])

end TauCeti.PadicTest.HodgeTatePair
