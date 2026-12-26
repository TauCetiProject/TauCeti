/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PadicTest.HodgeTatePair.Raised.HodgeTateMap
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.UliftCoeff.Tensor
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Total.Weighted.Product
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Tensor.Cocycle.Leibniz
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
`CategoryTheory.Functor.weightedExtComparison_mk₀_comp_externalProduct`: the class of the raised
contraction cocycle (`raisedContractionCocycle`) is a graded derivation of the raised wedge product
(`TauCeti.FunctorCocycle.externalProduct_comp_extClass`), and the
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

universe t' w' s u

namespace TauCeti.PadicTest.HodgeTatePair

variable (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]

local notation "T" => objectwiseTensor (HodgeTatePair p R)

/-- The raised grade involution. -/
noncomputable abbrev raisedGradeInvolution :
    raisedExteriorAlg.{s, u} p R ⟶ raisedExteriorAlg.{s, u} p R :=
  (Functor.uliftCoeff.{s, u} _).map (gradeInvolution p R)

/-- The wedge product on the raised exterior algebras. -/
noncomputable abbrev raisedWedgePairing :
    ((T).obj (raisedExteriorAlg.{s, u} p R)).obj (raisedExteriorAlg.{s, u} p R) ⟶
      raisedExteriorAlg.{s, u} p R :=
  (Functor.uliftCoeffTensorIso.{s} (exteriorAlg p R) (exteriorAlg p R)).inv ≫
    (Functor.uliftCoeff.{s, u} _).map (wedgePairing p R)

/-- The multiplication of the raised generic rings. -/
noncomputable abbrev raisedGenericMulPairing :
    ((T).obj (raisedGenericAddCommGrp.{s, u} p R)).obj (raisedGenericAddCommGrp.{s, u} p R) ⟶
      raisedGenericAddCommGrp.{s, u} p R :=
  (Functor.uliftCoeffTensorIso.{s} (genericAddCommGrp p R) (genericAddCommGrp p R)).inv ≫
    (Functor.uliftCoeff.{s, u} _).map (genericMulPairing p R)

/-- The raised projection to the generic ring is multiplicative. -/
theorem raisedWedgePairing_comp_raisedExteriorProj :
    raisedWedgePairing.{s, u} p R ≫ raisedExteriorProj.{s, u} p R =
      ((T).map (raisedExteriorProj.{s, u} p R)).app (raisedExteriorAlg.{s, u} p R) ≫
        ((T).obj (raisedGenericAddCommGrp.{s, u} p R)).map (raisedExteriorProj.{s, u} p R) ≫
          raisedGenericMulPairing.{s, u} p R := by
  rw [Functor.uliftCoeffTensorIso_inv_naturality_assoc, raisedWedgePairing, Category.assoc,
    ← Functor.map_comp, wedgePairing_comp_exteriorProj, ← Category.assoc, Functor.map_comp]

/-- The raised grade involution fixes the projection to the generic ring. -/
theorem raisedGradeInvolution_comp_raisedExteriorProj :
    raisedGradeInvolution.{s, u} p R ≫ raisedExteriorProj.{s, u} p R =
      raisedExteriorProj.{s, u} p R := by
  rw [← Functor.map_comp, gradeInvolution_comp_exteriorProj]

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
theorem mk₀_raisedGradeInvolution_comp_contraction
    [HasExt.{w'} (HodgeTatePair p R ⥤ AddCommGrpCat.{max u s})] :
    TotalExt.comp (TotalExt.mk₀ (raisedGradeInvolution.{s, u} p R))
        (DirectSum.of _ 1 (raisedContractionCocycle.{s, u} p R).extClass : TotalExt.{w'} _ _) =
      -TotalExt.comp (DirectSum.of _ 1 (raisedContractionCocycle.{s, u} p R).extClass)
        (TotalExt.mk₀ (raisedGradeInvolution.{s, u} p R)) := by
  -- the statement does not mention unraised `Ext` groups, so any choice of them will do
  have := HasExt.standard (HodgeTatePair p R ⥤ AddCommGrpCat.{u})
  have hc := congrArg (TotalExt.map (Functor.uliftCoeff.{s, u} _))
    (mk₀_gradeInvolution_comp_totalExtClass (p := p) (R := R))
  rwa [map_neg, TotalExt.map_comp, TotalExt.map_comp, TotalExt.map_mk₀,
    map_totalExtClass_contractionCocycle] at hc

/-- **Leibniz rule for the raised contraction class**: it is a graded derivation of the raised
wedge product on external products. -/
theorem externalProduct_comp_raisedWedgePairing_comp_contraction
    [HasExt.{w'} (HodgeTatePair p R ⥤ AddCommGrpCat.{max u s})]
    {M L : HodgeTatePair p R ⥤ AddCommGrpCat.{max u s}} [M.HasFlatValues] {a : ℕ}
    (x : Ext.{w'} M (raisedExteriorAlg.{s, u} p R) a)
    (y : TotalExt.{w'} L (raisedExteriorAlg.{s, u} p R)) :
    TotalExt.comp (TotalExt.comp (TotalExt.externalProduct (DirectSum.of _ a x) y)
        (TotalExt.mk₀ (raisedWedgePairing.{s, u} p R)))
        (DirectSum.of _ 1 (raisedContractionCocycle.{s, u} p R).extClass) =
      (-1 : ℤ) ^ a • TotalExt.comp (TotalExt.externalProduct
          (TotalExt.comp (DirectSum.of _ a x) (TotalExt.mk₀ (raisedGradeInvolution.{s, u} p R)))
          (TotalExt.comp y (DirectSum.of _ 1 (raisedContractionCocycle.{s, u} p R).extClass)))
          (TotalExt.mk₀ (raisedWedgePairing.{s, u} p R)) +
        TotalExt.comp (TotalExt.externalProduct
          (TotalExt.comp (DirectSum.of _ a x)
            (DirectSum.of _ 1 (raisedContractionCocycle.{s, u} p R).extClass)) y)
          (TotalExt.mk₀ (raisedWedgePairing.{s, u} p R)) :=
  FunctorCocycle.externalProduct_comp_extClass _ _ _
    (raisedWedgePairing_app_comp_raisedContractionCocycle_component.{s, u} p R) x y

section Comparison

variable {p R} {k : Type u} [CommRing k] (ψ : k →+* Localization.Away (p : R))
  {B : HodgeTatePair p R ⥤ CommAlgCat.{u} k}
  (toSqZero : B ⟶ toHodgePair p R ψ ⋙ TauCeti.CommAlgCat.HodgePair.sqZeroExt)

/-- The wedge product of the raised exterior forms on Hodge pairs. -/
noncomputable abbrev raisedExteriorMulPairing :
    ((objectwiseTensor _).obj ((Functor.uliftCoeff.{s, u} (TauCeti.CommAlgCat.HodgePair.{u} k)).obj
      TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp)).obj
        ((Functor.uliftCoeff.{s, u} _).obj TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp) ⟶
      (Functor.uliftCoeff.{s, u} _).obj TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp :=
  (Functor.uliftCoeffTensorIso.{s} TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp
      TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp).inv ≫
    (Functor.uliftCoeff.{s, u} _).map TauCeti.CommAlgCat.HodgePair.exteriorMulPairing

/-- The raised `toHodgePairExteriorHom` is multiplicative. -/
theorem whiskerLeft_raisedExteriorMulPairing_comp_toHodgePairExteriorHom :
    (toHodgePair p R ψ).whiskerLeft raisedExteriorMulPairing.{s, u} ≫
        (Functor.uliftCoeff.{s, u} _).map (toHodgePairExteriorHom p R ψ) =
      ((T).map ((Functor.uliftCoeff.{s, u} _).map (toHodgePairExteriorHom p R ψ))).app _ ≫
        ((T).obj (raisedExteriorAlg.{s, u} p R)).map
          ((Functor.uliftCoeff.{s, u} _).map (toHodgePairExteriorHom p R ψ)) ≫
        raisedWedgePairing.{s, u} p R := by
  have h : (Functor.uliftCoeff.{s, u} _).map
        ((toHodgePair p R ψ).whiskerLeft TauCeti.CommAlgCat.HodgePair.exteriorMulPairing) ≫
          (Functor.uliftCoeff.{s, u} _).map (toHodgePairExteriorHom p R ψ) =
      (Functor.uliftCoeff.{s, u} _).map (((T).map (toHodgePairExteriorHom p R ψ)).app _ ≫
        ((T).obj (exteriorAlg p R)).map (toHodgePairExteriorHom p R ψ)) ≫
          (Functor.uliftCoeff.{s, u} _).map (wedgePairing p R) := by
    rw [← Functor.map_comp, ← Functor.map_comp,
      whiskerLeft_exteriorMulPairing_comp_toHodgePairExteriorHom]
    exact congrArg _ (Category.assoc _ _ _).symm
  rw [raisedWedgePairing, Functor.uliftCoeffTensorIso_inv_naturality_assoc,
    raisedExteriorMulPairing, Functor.whiskerLeft_comp,
    Functor.whiskerLeft_uliftCoeffTensorIso_inv, ← Functor.uliftCoeff_map_whiskerLeft]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h)

/-- **Product rule for the raised Hodge–Tate map.** For raised Hodge classes `x`, `y` of degrees
`q`, `q'`, the raised Hodge–Tate map sends their external product along the raised wedge product to
`∑_{i ≤ l} C(l, i) (-1)^((q + i)(l - i)) μ (λ_i x ⊠ λ_{l-i} y)`, with `μ` the raised
multiplication of the generic rings, read through the raised `B ⋙ (N ⊗ N') ≅ (B ⋙ N) ⊗ (B ⋙ N')`.
-/
theorem raisedHodgeTateMap_mk₀_comp_externalProduct [Algebra ℚ k]
    [HasExt.{w'} (HodgeTatePair p R ⥤ AddCommGrpCat.{max u s})]
    [HasExt.{t'} (TauCeti.CommAlgCat.HodgePair.{u} k ⥤ AddCommGrpCat.{max u s})]
    {N N' : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}}
    [(TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N).HasFlatValues] [(B ⋙ N).HasFlatValues]
    {q q' n : ℕ} (hq : q + q' = n) (l : ℕ)
    (x : Ext.{t'} ((Functor.uliftCoeff.{s, u} _).obj (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N))
      ((Functor.uliftCoeff.{s, u} _).obj TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp) q)
    (y : Ext.{t'} ((Functor.uliftCoeff.{s, u} _).obj (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N'))
      ((Functor.uliftCoeff.{s, u} _).obj TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp) q') :
    raisedHodgeTateMap.{t', w', s} ψ toSqZero (((objectwiseTensor _).obj N).obj N') l n
        ((Ext.mk₀ (Functor.uliftCoeffCompTensorIso.{s}
            TauCeti.CommAlgCat.HodgePair.sqZeroExt N N').hom).comp
          (Ext.externalProduct raisedExteriorMulPairing.{s, u} x y hq) (zero_add n)) =
      ∑ i ∈ Finset.range (l + 1), ((l.choose i : ℤ) * (-1) ^ ((q + i) * (l - i))) •
        TotalExt.comp (TotalExt.mk₀ (Functor.uliftCoeffCompTensorIso.{s} B N N').hom)
          (TotalExt.comp (TotalExt.externalProduct
            (raisedHodgeTateMap.{t', w', s} ψ toSqZero N i q x)
            (raisedHodgeTateMap.{t', w', s} ψ toSqZero N' (l - i) q' y))
            (TotalExt.mk₀ (raisedGenericMulPairing.{s, u} p R))) := by
  have key := Functor.weightedExtComparison_mk₀_comp_externalProduct
    (F := (Functor.uliftCoeff.{s, u} _).obj TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp)
    (F' := raisedExteriorAlg.{s, u} p R)
    (N₁ := (Functor.uliftCoeff.{s, u} _).obj (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N))
    (N₂ := (Functor.uliftCoeff.{s, u} _).obj (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N'))
    (N₁₂ := (Functor.uliftCoeff.{s, u} _).obj
      (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ ((objectwiseTensor _).obj N).obj N'))
    (N₁' := (Functor.uliftCoeff.{s, u} _).obj (B ⋙ N))
    (N₂' := (Functor.uliftCoeff.{s, u} _).obj (B ⋙ N'))
    (N₁₂' := (Functor.uliftCoeff.{s, u} _).obj (B ⋙ ((objectwiseTensor _).obj N).obj N'))
    (S := raisedGenericAddCommGrp.{s, u} p R) (toHodgePair p R ψ)
    ((Functor.uliftCoeff.{s, u} _).map (toHodgePairExteriorHom p R ψ))
    raisedExteriorMulPairing.{s, u} (raisedWedgePairing.{s, u} p R)
    (Functor.uliftCoeffCompTensorIso.{s}
      TauCeti.CommAlgCat.HodgePair.sqZeroExt N N').hom
    (Functor.uliftCoeffCompTensorIso.{s} B N N').hom
    ((Functor.uliftCoeff.{s, u} _).map (Functor.whiskerRight toSqZero N))
    ((Functor.uliftCoeff.{s, u} _).map (Functor.whiskerRight toSqZero N'))
    ((Functor.uliftCoeff.{s, u} _).map
      (Functor.whiskerRight toSqZero (((objectwiseTensor _).obj N).obj N')))
    (raisedContractionCocycle.{s, u} p R).extClass
    (raisedExteriorProj.{s, u} p R) (raisedGenericMulPairing.{s, u} p R)
    (raisedGradeInvolution.{s, u} p R)
    (raisedWedgePairing_comp_raisedExteriorProj p R)
    (mk₀_raisedGradeInvolution_comp_contraction p R)
    (raisedGradeInvolution_comp_raisedExteriorProj p R)
    (fun x y ↦ externalProduct_comp_raisedWedgePairing_comp_contraction
      (M := (Functor.uliftCoeff.{s, u} _).obj (B ⋙ N))
      (L := (Functor.uliftCoeff.{s, u} _).obj (B ⋙ N')) p R x y)
    (whiskerLeft_raisedExteriorMulPairing_comp_toHodgePairExteriorHom ψ)
    (Functor.uliftCoeff_map_whiskerRight_comp_whiskerLeft_uliftCoeffCompTensorIso_hom
      (toHodgePair p R ψ) toSqZero N N') hq l x y
  simp only [raisedHodgeTateMap_def]
  exact key

end Comparison

end TauCeti.PadicTest.HodgeTatePair
