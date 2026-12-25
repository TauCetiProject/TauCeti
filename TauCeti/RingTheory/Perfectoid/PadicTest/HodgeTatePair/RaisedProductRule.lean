/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PadicTest.HodgeTatePair.RaisedHodgeTateMap
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.UliftCoeff.Tensor
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Total.Weighted.Product
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Tensor.CocycleLeibniz
public import TauCeti.RingTheory.Perfectoid.PadicTest.HodgeTatePair.ProductRule
public import TauCeti.Algebra.Category.Grp.FunctorTensor.ModuleCoeff

/-!
# The product rule for the Hodge–Tate map with raised coefficients

For raised Hodge classes `x` of degree `q` of `N` and `y` of `N'`, the Hodge–Tate map `λ` with
raised coefficients (`TauCeti.PadicTest.HodgeTatePair.raisedHodgeTateMap`) satisfies the graded
binomial rule `λ_l (x × y) = ∑_{i ≤ l} C(l, i) (-1)^((q + i)(l - i)) μ (λ_i x ⊠ λ_{l-i} y)`, where
`×` is the external product along the wedge product of exterior forms, `⊠` the total external
product and `μ` the multiplication of the generic rings, all raised.

The coefficients are raised by `CategoryTheory.Functor.uliftCoeff` to `AddCommGrpCat.{max u s}`,
the setting of `raisedHodgeTateMap` (classes such as point classes live there). Raising commutes
with objectwise tensor products only up to `Functor.uliftCoeffTensorIso`, so the products are
raised through it.

The proof applies the abstract product rule
`CategoryTheory.Functor.weightedExtComparison_mk₀_comp_externalProduct`: the raised contraction
class is the class of the raised contraction cocycle
(`TauCeti.FunctorCocycle.mapExactFunctor_extClass_whiskeringRight`), hence a graded derivation of
the raised wedge product (`TauCeti.FunctorCocycle.externalProduct_comp_extClass`), and the
comparison map from Hodge pairs is multiplicative
(`whiskerLeft_exteriorMulPairing_comp_toHodgePairExteriorHom`).

## Main results

* `TauCeti.PadicTest.HodgeTatePair.externalProduct_comp_raisedWedgePairing_comp_contraction`: the
  raised contraction class is a graded derivation of the raised wedge product.
* `TauCeti.PadicTest.HodgeTatePair.raisedHodgeTateMap_mk₀_comp_externalProduct`: the product rule
  for `raisedHodgeTateMap`.

## Provenance

Adapted from `New.Variety.HodgeTatePair.contractionPow_succ_cup`,
`New.Variety.HodgeTatePair.contractionPow_cup` and `New.Variety.hodgeTateMap_cup` in
`src/Lib/PadicComparison/HodgeTate/Map.lean`, and `New.Variety.Comparison.pull_cup`, of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open CategoryTheory Abelian TauCeti.Abelian Limits TensorProduct

universe t' w w' s u

namespace TauCeti.PadicTest.HodgeTatePair

variable (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]

local notation "T" => objectwiseTensor (HodgeTatePair p R)

/-- Raising the coefficients of functors on Hodge–Tate pairs. -/
noncomputable abbrev raiseHT :
    (HodgeTatePair p R ⥤ AddCommGrpCat.{u}) ⥤ (HodgeTatePair p R ⥤ AddCommGrpCat.{max u s}) :=
  Functor.uliftCoeff.{s, u} (HodgeTatePair p R)

/-- The raised exterior algebras. -/
noncomputable abbrev raisedExteriorAlg : HodgeTatePair p R ⥤ AddCommGrpCat.{max u s} :=
  (raiseHT.{s, u} p R).obj (exteriorAlg p R)

/-- The raised generic rings. -/
noncomputable abbrev raisedGeneric : HodgeTatePair p R ⥤ AddCommGrpCat.{max u s} :=
  (raiseHT.{s, u} p R).obj (genericAddCommGrp p R)

/-- The raised projection of the exterior algebras to the generic rings. -/
noncomputable abbrev raisedExteriorProj : raisedExteriorAlg.{s, u} p R ⟶ raisedGeneric.{s, u} p R :=
  (raiseHT.{s, u} p R).map (exteriorProj p R)

/-- The raised grade involution. -/
noncomputable abbrev raisedGradeInvolution :
    raisedExteriorAlg.{s, u} p R ⟶ raisedExteriorAlg.{s, u} p R :=
  (raiseHT.{s, u} p R).map (gradeInvolution p R)

/-- The wedge product on the raised exterior algebras. -/
noncomputable abbrev raisedWedgePairing :
    ((T).obj (raisedExteriorAlg.{s, u} p R)).obj (raisedExteriorAlg.{s, u} p R) ⟶
      raisedExteriorAlg.{s, u} p R :=
  (Functor.uliftCoeffTensorIso.{s} (exteriorAlg p R) (exteriorAlg p R)).inv ≫
    (raiseHT.{s, u} p R).map (wedgePairing p R)

/-- The multiplication of the raised generic rings. -/
noncomputable abbrev raisedGenericMulPairing :
    ((T).obj (raisedGeneric.{s, u} p R)).obj (raisedGeneric.{s, u} p R) ⟶
      raisedGeneric.{s, u} p R :=
  (Functor.uliftCoeffTensorIso.{s} (genericAddCommGrp p R) (genericAddCommGrp p R)).inv ≫
    (raiseHT.{s, u} p R).map (genericMulPairing p R)

/-- The raised contraction cocycle. -/
noncomputable abbrev raisedContractionCocycle :
    FunctorCocycle (raisedExteriorAlg.{s, u} p R) (raisedExteriorAlg.{s, u} p R) :=
  (contractionCocycle p R).whiskerRight AddCommGrpCat.uliftFunctor.{s, u}

/-- The raised projection to the generic ring is multiplicative. -/
theorem raisedWedgePairing_comp_exteriorProj :
    raisedWedgePairing.{s, u} p R ≫ raisedExteriorProj.{s, u} p R =
      ((T).map (raisedExteriorProj.{s, u} p R)).app (raisedExteriorAlg.{s, u} p R) ≫
        ((T).obj (raisedGeneric.{s, u} p R)).map (raisedExteriorProj.{s, u} p R) ≫
          raisedGenericMulPairing.{s, u} p R := by
  rw [Functor.uliftCoeffTensorIso_inv_naturality_assoc, raisedWedgePairing, Category.assoc,
    ← Functor.map_comp, wedgePairing_comp_exteriorProj, ← Category.assoc, Functor.map_comp]

/-- The raised grade involution fixes the projection to the generic ring. -/
theorem raisedGradeInvolution_comp_exteriorProj :
    raisedGradeInvolution.{s, u} p R ≫ raisedExteriorProj.{s, u} p R =
      raisedExteriorProj.{s, u} p R := by
  rw [← Functor.map_comp, gradeInvolution_comp_exteriorProj]

/-- The raised contraction class is the class of the raised contraction cocycle. -/
theorem mapExactFunctor_contractionCocycle_extClass
    [HasExt.{w} (HodgeTatePair p R ⥤ AddCommGrpCat.{u})]
    [HasExt.{w'} (HodgeTatePair p R ⥤ AddCommGrpCat.{max u s})] :
    (contractionCocycle p R).extClass.{w}.mapExactFunctor (raiseHT.{s, u} p R) =
      (raisedContractionCocycle.{s, u} p R).extClass.{w'} :=
  FunctorCocycle.mapExactFunctor_extClass_whiskeringRight _ _

/-- The raised wedge product intertwines the tensor square of the raised contraction cocycle with
the raised cocycle, as `wedgePairing_app_comp_contractionCocycle_component` does unraised. -/
theorem raisedWedgePairing_app_comp_raisedContractionCocycle_component {P Q : HodgeTatePair p R}
    (f : P ⟶ Q) :
    (raisedWedgePairing.{s, u} p R).app P ≫ (raisedContractionCocycle.{s, u} p R).component f =
      ((raisedContractionCocycle.{s, u} p R).tensor
          (raisedContractionCocycle.{s, u} p R)).component f ≫
        (biprod.fst ≫ raisedWedgePairing.{s, u} p R + biprod.snd ≫
          ((T).map (raisedGradeInvolution.{s, u} p R)).app (raisedExteriorAlg.{s, u} p R) ≫
            raisedWedgePairing.{s, u} p R).app Q := by
  have h := wedgePairing_app_comp_contractionCocycle_component (p := p) (R := R) f
  simp only [NatTrans.app_add, NatTrans.comp_app, Preadditive.comp_add,
    FunctorCocycle.tensor_component_comp_fst_assoc,
    FunctorCocycle.tensor_component_comp_snd_assoc] at h ⊢
  have hσ := congrArg (fun g ↦ NatTrans.app g Q)
    (Functor.uliftCoeffTensorIso_inv_naturality.{s} (gradeInvolution p R) (𝟙 (exteriorAlg p R)))
  simp only [CategoryTheory.Functor.map_id, NatTrans.comp_app, Category.id_comp] at hσ
  rw [Category.assoc, reassoc_of% hσ]
  simp only [Functor.whiskeringRight_obj_map, Functor.whiskerRight_app,
    FunctorCocycle.whiskerRight_component, ← Functor.map_comp, h, Functor.map_add,
    Preadditive.comp_add]
  simp only [Functor.map_comp, Functor.uliftCoeffTensorIso_inv_app_comp_map_mapHom_assoc]
  -- `(raisedExteriorAlg p R).map f` is `uliftFunctor.map ((exteriorAlg p R).map f)`
  rfl

/-- The raised grade involution anticommutes with the raised contraction class (the raised
`mk₀_gradeInvolution_comp_totalExtClass`). -/
theorem mk₀_raisedGradeInvolution_comp_of_mapExactFunctor
    [HasExt.{w} (HodgeTatePair p R ⥤ AddCommGrpCat.{u})]
    [HasExt.{w'} (HodgeTatePair p R ⥤ AddCommGrpCat.{max u s})] :
    TotalExt.comp (TotalExt.mk₀ (raisedGradeInvolution.{s, u} p R))
        (DirectSum.of _ 1 ((contractionCocycle p R).extClass.{w}.mapExactFunctor
          (raiseHT.{s, u} p R)) : TotalExt.{w'} _ _) =
      -TotalExt.comp (DirectSum.of _ 1 ((contractionCocycle p R).extClass.{w}.mapExactFunctor
          (raiseHT.{s, u} p R))) (TotalExt.mk₀ (raisedGradeInvolution.{s, u} p R)) := by
  have hc := congrArg (TotalExt.map.{w, w'} (raiseHT.{s, u} p R))
    (mk₀_gradeInvolution_comp_totalExtClass.{w} (p := p) (R := R))
  rw [FunctorCocycle.totalExtClass_def, map_neg, TotalExt.map_comp, TotalExt.map_comp,
    TotalExt.map_mk₀, TotalExt.map_of] at hc
  exact hc

/-- **Leibniz rule for the raised contraction class**: it is a graded derivation of the raised
wedge product on external products. -/
theorem externalProduct_comp_raisedWedgePairing_comp_contraction
    [HasExt.{w} (HodgeTatePair p R ⥤ AddCommGrpCat.{u})]
    [HasExt.{w'} (HodgeTatePair p R ⥤ AddCommGrpCat.{max u s})]
    {M L : HodgeTatePair p R ⥤ AddCommGrpCat.{max u s}} [M.HasFlatValues] {a : ℕ}
    (x : Ext.{w'} M (raisedExteriorAlg.{s, u} p R) a)
    (y : TotalExt.{w'} L (raisedExteriorAlg.{s, u} p R)) :
    TotalExt.comp (TotalExt.comp (TotalExt.externalProduct (DirectSum.of _ a x) y)
        (TotalExt.mk₀ (raisedWedgePairing.{s, u} p R)))
        (DirectSum.of _ 1 ((contractionCocycle p R).extClass.{w}.mapExactFunctor
          (raiseHT.{s, u} p R))) =
      (-1 : ℤ) ^ a • TotalExt.comp (TotalExt.externalProduct
          (TotalExt.comp (DirectSum.of _ a x) (TotalExt.mk₀ (raisedGradeInvolution.{s, u} p R)))
          (TotalExt.comp y (DirectSum.of _ 1 ((contractionCocycle p R).extClass.{w}.mapExactFunctor
            (raiseHT.{s, u} p R))))) (TotalExt.mk₀ (raisedWedgePairing.{s, u} p R)) +
        TotalExt.comp (TotalExt.externalProduct
          (TotalExt.comp (DirectSum.of _ a x)
            (DirectSum.of _ 1 ((contractionCocycle p R).extClass.{w}.mapExactFunctor
              (raiseHT.{s, u} p R)))) y) (TotalExt.mk₀ (raisedWedgePairing.{s, u} p R)) := by
  rw [mapExactFunctor_contractionCocycle_extClass.{w, w'}]
  exact FunctorCocycle.externalProduct_comp_extClass _ _ _
    (raisedWedgePairing_app_comp_raisedContractionCocycle_component.{s, u} p R) x y

section Comparison

variable {p R} {k : Type u} [CommRing k] (ψ : k →+* Localization.Away (p : R))
  {B : HodgeTatePair p R ⥤ CommAlgCat.{u} k}
  (toSqZero : B ⟶ toHodgePair p R ψ ⋙ TauCeti.CommAlgCat.HodgePair.sqZeroExt)

/-- The wedge product of the raised exterior forms on Hodge pairs. -/
noncomputable abbrev raisedHodgeMulPairing :
    ((objectwiseTensor _).obj ((Functor.uliftCoeff.{s, u} (TauCeti.CommAlgCat.HodgePair.{u} k)).obj
      TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp)).obj
        ((Functor.uliftCoeff.{s, u} _).obj TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp) ⟶
      (Functor.uliftCoeff.{s, u} _).obj TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp :=
  (Functor.uliftCoeffTensorIso.{s} TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp
      TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp).inv ≫
    (Functor.uliftCoeff.{s, u} _).map TauCeti.CommAlgCat.HodgePair.exteriorMulPairing

/-- The identification of the raised `sqZeroExt ⋙ (N ⊗ N')` with the tensor product of the raised
factors. -/
noncomputable abbrev raisedSqZeroTensorHom (N N' : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) :
    (Functor.uliftCoeff.{s, u} _).obj
        (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ ((objectwiseTensor _).obj N).obj N') ⟶
      ((objectwiseTensor _).obj ((Functor.uliftCoeff.{s, u} _).obj
        (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N))).obj
          ((Functor.uliftCoeff.{s, u} _).obj (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N')) :=
  (Functor.uliftCoeff.{s, u} _).map
      (eqToHom (objectwiseTensor.comp_obj_obj TauCeti.CommAlgCat.HodgePair.sqZeroExt N N')) ≫
    (Functor.uliftCoeffTensorIso.{s} _ _).hom

/-- The identification of the raised `B ⋙ (N ⊗ N')` with the tensor product of the raised
factors. -/
noncomputable abbrev raisedBaseTensorHom (B : HodgeTatePair p R ⥤ CommAlgCat.{u} k)
    (N N' : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) :
    (Functor.uliftCoeff.{s, u} _).obj (B ⋙ ((objectwiseTensor _).obj N).obj N') ⟶
      ((objectwiseTensor _).obj ((Functor.uliftCoeff.{s, u} _).obj (B ⋙ N))).obj
          ((Functor.uliftCoeff.{s, u} _).obj (B ⋙ N')) :=
  (Functor.uliftCoeff.{s, u} _).map (eqToHom (objectwiseTensor.comp_obj_obj B N N')) ≫
    (Functor.uliftCoeffTensorIso.{s} _ _).hom

/-- The raised `toHodgePairExteriorHom` is multiplicative. -/
theorem whiskerLeft_raisedHodgeMulPairing_comp_toHodgePairExteriorHom :
    (toHodgePair p R ψ).whiskerLeft raisedHodgeMulPairing.{s, u} ≫
        (raiseHT.{s, u} p R).map (toHodgePairExteriorHom p R ψ) =
      ((T).map ((raiseHT.{s, u} p R).map (toHodgePairExteriorHom p R ψ))).app _ ≫
        ((T).obj (raisedExteriorAlg.{s, u} p R)).map
          ((raiseHT.{s, u} p R).map (toHodgePairExteriorHom p R ψ)) ≫
        raisedWedgePairing.{s, u} p R := by
  rw [raisedWedgePairing, Functor.uliftCoeffTensorIso_inv_naturality_assoc, ← Functor.map_comp,
    Category.assoc, ← whiskerLeft_exteriorMulPairing_comp_toHodgePairExteriorHom]
  -- raising commutes with whiskering on the left by `toHodgePair p R ψ`, also for
  -- `uliftCoeffTensorIso`, which is defined objectwise
  rfl

/-- The raised `whiskerRight toSqZero` is compatible with tensor products. -/
theorem raiseHT_map_whiskerRight_comp_raisedSqZeroTensorHom
    (N N' : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) :
    (raiseHT.{s, u} p R).map (Functor.whiskerRight toSqZero (((objectwiseTensor _).obj N).obj N'))
        ≫ (toHodgePair p R ψ).whiskerLeft (raisedSqZeroTensorHom.{s, u} N N') =
      raisedBaseTensorHom.{s, u} B N N' ≫
        ((T).map ((raiseHT.{s, u} p R).map (Functor.whiskerRight toSqZero N))).app _ ≫
        ((T).obj _).map ((raiseHT.{s, u} p R).map (Functor.whiskerRight toSqZero N')) :=
  -- the source `B ⋙ (N ⊗ N')` is `(B ⋙ N) ⊗ (B ⋙ N')` by definition
  -- (`objectwiseTensor.comp_obj_obj`); both sides send `up (m ⊗ m')` to
  -- `up (N(toSqZero) m) ⊗ up (N'(toSqZero) m')`
  Functor.uliftCoeff_tensor_hom_ext (M := B ⋙ N) (N := B ⋙ N') fun _ _ _ ↦ rfl

/-- **Product rule for the raised Hodge–Tate map.** For raised Hodge classes `x`, `y` of degrees
`q`, `q'`, the raised Hodge–Tate map sends their external product along the raised wedge product
to
`∑_{i ≤ l} C(l, i) (-1)^((q + i)(l - i)) μ (λ_i x ⊠ λ_{l-i} y)`, with `μ` the raised
multiplication of the generic rings, read through the raised `B ⋙ (N ⊗ N') ≅ (B ⋙ N) ⊗ (B ⋙ N')`.
-/
theorem raisedHodgeTateMap_mk₀_comp_externalProduct [Algebra ℚ k]
    [HasExt.{w} (HodgeTatePair p R ⥤ AddCommGrpCat.{u})]
    [HasExt.{w'} (HodgeTatePair p R ⥤ AddCommGrpCat.{max u s})]
    [HasExt.{t'} (TauCeti.CommAlgCat.HodgePair.{u} k ⥤ AddCommGrpCat.{max u s})]
    {N N' : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}}
    [(TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N).HasFlatValues] [(B ⋙ N).HasFlatValues]
    {q q' n : ℕ} (hq : q + q' = n) (l : ℕ)
    (x : Ext.{t'} ((Functor.uliftCoeff.{s, u} _).obj (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N))
      ((Functor.uliftCoeff.{s, u} _).obj TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp) q)
    (y : Ext.{t'} ((Functor.uliftCoeff.{s, u} _).obj (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N'))
      ((Functor.uliftCoeff.{s, u} _).obj TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp) q') :
    raisedHodgeTateMap.{t', w, w', s} ψ toSqZero (((objectwiseTensor _).obj N).obj N') l n
        ((Ext.mk₀ (raisedSqZeroTensorHom.{s, u} N N')).comp
          (Ext.externalProduct raisedHodgeMulPairing.{s, u} x y hq) (zero_add n)) =
      ∑ i ∈ Finset.range (l + 1), ((l.choose i : ℤ) * (-1) ^ ((q + i) * (l - i))) •
        TotalExt.comp (TotalExt.mk₀ (raisedBaseTensorHom.{s, u} B N N'))
          (TotalExt.comp (TotalExt.externalProduct
            (raisedHodgeTateMap.{t', w, w', s} ψ toSqZero N i q x)
            (raisedHodgeTateMap.{t', w, w', s} ψ toSqZero N' (l - i) q' y))
            (TotalExt.mk₀ (raisedGenericMulPairing.{s, u} p R))) := by
  have key := Functor.weightedExtComparison_mk₀_comp_externalProduct
    (F := (Functor.uliftCoeff.{s, u} _).obj TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp)
    (F' := raisedExteriorAlg.{s, u} p R)
    (N₁ := (Functor.uliftCoeff.{s, u} _).obj (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N))
    (N₂ := (Functor.uliftCoeff.{s, u} _).obj (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N'))
    (N₁₂ := (Functor.uliftCoeff.{s, u} _).obj
      (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ ((objectwiseTensor _).obj N).obj N'))
    (N₁' := (raiseHT.{s, u} p R).obj (B ⋙ N)) (N₂' := (raiseHT.{s, u} p R).obj (B ⋙ N'))
    (N₁₂' := (raiseHT.{s, u} p R).obj (B ⋙ ((objectwiseTensor _).obj N).obj N'))
    (S := raisedGeneric.{s, u} p R) (toHodgePair p R ψ)
    ((raiseHT.{s, u} p R).map (toHodgePairExteriorHom p R ψ)) raisedHodgeMulPairing.{s, u}
    (raisedWedgePairing.{s, u} p R) (raisedSqZeroTensorHom.{s, u} N N')
    (raisedBaseTensorHom.{s, u} B N N')
    ((raiseHT.{s, u} p R).map (Functor.whiskerRight toSqZero N))
    ((raiseHT.{s, u} p R).map (Functor.whiskerRight toSqZero N'))
    ((raiseHT.{s, u} p R).map (Functor.whiskerRight toSqZero (((objectwiseTensor _).obj N).obj N')))
    ((contractionCocycle p R).extClass.{w}.mapExactFunctor (raiseHT.{s, u} p R))
    (raisedExteriorProj.{s, u} p R) (raisedGenericMulPairing.{s, u} p R)
    (raisedGradeInvolution.{s, u} p R)
    (raisedWedgePairing_comp_exteriorProj p R)
    (mk₀_raisedGradeInvolution_comp_of_mapExactFunctor p R)
    (raisedGradeInvolution_comp_exteriorProj p R)
    (fun x y ↦ externalProduct_comp_raisedWedgePairing_comp_contraction
      (M := (raiseHT.{s, u} p R).obj (B ⋙ N)) (L := (raiseHT.{s, u} p R).obj (B ⋙ N')) p R x y)
    (whiskerLeft_raisedHodgeMulPairing_comp_toHodgePairExteriorHom ψ)
    (raiseHT_map_whiskerRight_comp_raisedSqZeroTensorHom ψ toSqZero N N') hq l x y
  simp only [raisedHodgeTateMap_def]
  exact key
end Comparison

end TauCeti.PadicTest.HodgeTatePair
