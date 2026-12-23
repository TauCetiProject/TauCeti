/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PadicTest.HodgeTatePair.HodgeTateMap
public import TauCeti.RingTheory.Perfectoid.PadicTest.HodgeTatePair.Wedge
public import TauCeti.RingTheory.Perfectoid.PadicTest.HodgeTatePair.Flat
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Total.Binomial
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge.CrossProduct
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Tensor.Cocycle

/-!
# The product rule for the Hodge–Tate map

For a Hodge class `v` of degree `q` of `N` and `v'` of `N'`, the Hodge–Tate map `λ` of
`TauCeti.PadicTest.HodgeTatePair.hodgeTateMap` satisfies the graded binomial rule
`λ_l (v × v') = ∑_{h ≤ l} C(l, h) (-1)^((q + h)(l - h)) μ (λ_h v ⊠ λ_{l-h} v')`,
where `×` is the cross product of Hodge cohomology, `⊠` the total external product and `μ` the
multiplication of the generic rings `S[1/p]`.

The proof instantiates the abstract binomial rule
`CategoryTheory.Abelian.TotalExt.externalProduct_comp_mk₀_comp_pow_comp_mk₀` with the contraction
class: its Leibniz hypothesis is the Leibniz square of the contraction cocycle
(`wedgePairing_app_comp_contractionCocycle_component`) read on external products with the Koszul
sign of `TauCeti.FunctorCocycle.externalProduct_comp_tensor_snd`, and the comparison map from
Hodge pairs to Hodge–Tate pairs carries cross products to wedge products of external products.

## Main results

* `TauCeti.PadicTest.HodgeTatePair.externalProduct_comp_wedgePairing_comp_contraction`: the
  contraction class is a graded derivation of the wedge product on external products.
* `TauCeti.PadicTest.HodgeTatePair.contractionPow_externalProduct`: the binomial rule for the
  contraction powers `contractionPow`.
* `TauCeti.PadicTest.HodgeTatePair.whiskerLeft_exteriorMulPairing_comp_toHodgePairExteriorHom`:
  `toHodgePairExteriorHom` is multiplicative.
* `TauCeti.PadicTest.HodgeTatePair.hodgeComparison_cross`: the comparison of a cross product is
  the wedge product of the external product of the comparisons.
* `TauCeti.PadicTest.HodgeTatePair.hodgeTateMap_cross`: the product rule for `hodgeTateMap`.

## Provenance

Adapted from `New.Variety.HodgeTatePair.contractionPow_succ_cup`,
`New.Variety.HodgeTatePair.contractionPow_cup` and `New.Variety.hodgeTateMap_cup` in
`src/Lib/PadicComparison/HodgeTate/Map.lean`, and `New.Variety.Comparison.pull_cup`, of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

universe t w u

open CategoryTheory Abelian TauCeti.Abelian

namespace TauCeti.PadicTest.HodgeTatePair

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
  [HasExt.{w} (HodgeTatePair p R ⥤ AddCommGrpCat.{u})]

local notation "T" => objectwiseTensor (HodgeTatePair p R)

/-- **Leibniz rule for the contraction class.** The contraction class `κ` is a graded derivation
of the wedge product on external products: `(x ∧ y) κ = (-1)^a (x σ) ∧ (y κ) + (x κ) ∧ y` for
`x` of degree `a`, where `σ` is the grade involution. -/
theorem externalProduct_comp_wedgePairing_comp_contraction
    [EnoughInjectives (HodgeTatePair p R ⥤ AddCommGrpCat.{u})]
    {M L : HodgeTatePair p R ⥤ AddCommGrpCat.{u}} [M.HasFlatValues]
    {a : ℕ} (x : Ext.{w} M (exteriorAlg p R) a) (y : TotalExt.{w} L (exteriorAlg p R)) :
    TotalExt.comp (TotalExt.comp (TotalExt.externalProduct (DirectSum.of _ a x) y)
        (TotalExt.mk₀ (wedgePairing p R))) (DirectSum.of _ 1 (contractionCocycle p R).extClass) =
      (-1 : ℤ) ^ a •
        TotalExt.comp (TotalExt.externalProduct
          (TotalExt.comp (DirectSum.of _ a x) (TotalExt.mk₀ (gradeInvolution p R)))
          (TotalExt.comp y (DirectSum.of _ 1 (contractionCocycle p R).extClass)))
          (TotalExt.mk₀ (wedgePairing p R)) +
      TotalExt.comp (TotalExt.externalProduct
        (TotalExt.comp (DirectSum.of _ a x) (DirectSum.of _ 1 (contractionCocycle p R).extClass)) y)
        (TotalExt.mk₀ (wedgePairing p R)) := by
  -- the wedge product carries the tensor square of the cocycle to the cocycle
  -- (`wedgePairing_app_comp_contractionCocycle_component`)
  have hsq := FunctorCocycle.totalExtClass_naturality
    ((contractionCocycle p R).tensor (contractionCocycle p R)) (contractionCocycle p R)
    (wedgePairing p R) (Limits.biprod.fst ≫ wedgePairing p R + Limits.biprod.snd ≫
      ((T).map (gradeInvolution p R)).app (exteriorAlg p R) ≫ wedgePairing p R)
    wedgePairing_app_comp_contractionCocycle_component
  rw [← FunctorCocycle.totalExtClass_def, TotalExt.comp_assoc, ← hsq, ← TotalExt.comp_assoc,
    TotalExt.mk₀, Ext.mk₀_add, map_add, map_add, ← TotalExt.mk₀, ← TotalExt.mk₀,
    ← TotalExt.mk₀_comp_mk₀, ← TotalExt.mk₀_comp_mk₀, ← TotalExt.comp_assoc,
    ← TotalExt.comp_assoc, FunctorCocycle.externalProduct_comp_tensor_fst,
    FunctorCocycle.externalProduct_comp_tensor_snd, ← TotalExt.mk₀_comp_mk₀,
    ← TotalExt.comp_assoc, map_zsmul, AddMonoidHom.smul_apply, map_zsmul,
    AddMonoidHom.smul_apply, ← TotalExt.externalProduct_comp_mk₀_left, add_comm]

/-- **Binomial rule for the contraction powers.** Writing `u_l` for `contractionPow l`,
`u_l (x ∧ y) = ∑_{h ≤ l} C(l, h) (-1)^((a + h)(l - h)) μ (u_h x ⊠ u_{l-h} y)` for `x` of
degree `a`, where `μ` is the multiplication of the generic rings. -/
theorem contractionPow_externalProduct [EnoughInjectives (HodgeTatePair p R ⥤ AddCommGrpCat.{u})]
    {M L : HodgeTatePair p R ⥤ AddCommGrpCat.{u}}
    [M.HasFlatValues] {a : ℕ} (l : ℕ) (x : Ext.{w} M (exteriorAlg p R) a)
    (y : TotalExt.{w} L (exteriorAlg p R)) :
    TotalExt.comp (TotalExt.comp (TotalExt.externalProduct (DirectSum.of _ a x) y)
        (TotalExt.mk₀ (wedgePairing p R))) (contractionPow p R l) =
      ∑ h ∈ Finset.range (l + 1), l.choose h • (-1 : ℤ) ^ ((a + h) * (l - h)) •
        TotalExt.comp (TotalExt.externalProduct
          (TotalExt.comp (DirectSum.of _ a x) (contractionPow p R h))
          (TotalExt.comp y (contractionPow p R (l - h))))
          (TotalExt.mk₀ (genericMulPairing p R)) := by
  have hκ := mk₀_gradeInvolution_comp_totalExtClass (p := p) (R := R)
  simp only [contractionPow_def, FunctorCocycle.totalExtClass_def] at hκ ⊢
  exact TotalExt.externalProduct_comp_mk₀_comp_pow_comp_mk₀ wedgePairing_comp_exteriorProj hκ
    gradeInvolution_comp_exteriorProj externalProduct_comp_wedgePairing_comp_contraction l x y

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  [HasExt.{t} (TauCeti.CommAlgCat.HodgePair.{u} k ⥤ AddCommGrpCat.{u})]
  (ψ : k →+* Localization.Away (p : R)) {B : HodgeTatePair p R ⥤ CommAlgCat.{u} k}
  (toSqZero : B ⟶ toHodgePair p R ψ ⋙ TauCeti.CommAlgCat.HodgePair.sqZeroExt)
  {N N' : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}}
  [(TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N).HasFlatValues] [(B ⋙ N).HasFlatValues]

/-- The comparison of a Hodge class `v` of degree `q`: its pull-back along `toSqZero`, read on
Hodge–Tate pairs with coefficients `⋀ M` (the class to which `hodgeTateMap` applies
`contractionPow`). -/
noncomputable abbrev hodgeComparison (N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) {q : ℕ}
    (v : N.HodgeCohomology.{t} q) : TotalExt.{w} (B ⋙ N) (exteriorAlg p R) :=
  Functor.totalExtComparison (toHodgePair p R ψ) (toHodgePairExteriorHom p R ψ)
    (Functor.whiskerRight toSqZero N :
      B ⋙ N ⟶ toHodgePair p R ψ ⋙ (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N))
    (DirectSum.of _ q (ExtWithAction.toExt _ v))

omit [Algebra ℚ k] in
/-- The comparison of a Hodge class of degree `q` is homogeneous of degree `q`. -/
theorem exists_hodgeComparison_eq_of (N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) {q : ℕ}
    (v : N.HodgeCohomology.{t} q) :
    ∃ x : Ext.{w} (B ⋙ N) (exteriorAlg p R) q,
      hodgeComparison ψ toSqZero N v = DirectSum.of _ q x :=
  ⟨_, by
    rw [hodgeComparison, Functor.totalExtComparison_apply, TotalExt.map_of, TotalExt.mk₀,
      TotalExt.mk₀, TotalExt.comp_of_of _ _ (add_zero q)]
    -- the source of the restricted class is `toHodgePair ⋙ (sqZeroExt ⋙ N)` up to associativity
    exact TotalExt.comp_of_of _ _ (zero_add q)⟩

omit [Algebra ℚ k] [HasExt.{t} (TauCeti.CommAlgCat.HodgePair.{u} k ⥤ AddCommGrpCat.{u})]
  [HasExt.{w} (HodgeTatePair p R ⥤ AddCommGrpCat.{u})] in
/-- `toHodgePairExteriorHom` is multiplicative: it carries the wedge product of exterior forms on
Hodge pairs to the wedge product `wedgePairing` on Hodge–Tate pairs. -/
theorem whiskerLeft_exteriorMulPairing_comp_toHodgePairExteriorHom :
    (toHodgePair p R ψ).whiskerLeft TauCeti.CommAlgCat.HodgePair.exteriorMulPairing ≫
        toHodgePairExteriorHom p R ψ =
      ((T).map (toHodgePairExteriorHom p R ψ)).app _ ≫
        ((T).obj (exteriorAlg p R)).map (toHodgePairExteriorHom p R ψ) ≫ wedgePairing p R := by
  refine objectwiseTensor.hom_ext
    (M := toHodgePair p R ψ ⋙ TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp)
    (N := toHodgePair p R ψ ⋙ TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp) fun P x y ↦ ?_
  -- the source `toHodgePair ⋙ (⋀ ⊗ ⋀)` is `(toHodgePair ⋙ ⋀) ⊗ (toHodgePair ⋙ ⋀)` by
  -- definition (`objectwiseTensor.comp_obj_obj`), so the left side is restated with `change`
  change (toHodgePairExteriorHom p R ψ).app P
      (TauCeti.CommAlgCat.HodgePair.exteriorMulPairing.app ((toHodgePair p R ψ).obj P)
        (show (((objectwiseTensor _).obj TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp).obj
          TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp).obj ((toHodgePair p R ψ).obj P) from
            x ⊗ₜ y)) = _
  refine (congrArg (ConcreteCategory.hom ((toHodgePairExteriorHom p R ψ).app P))
    (TauCeti.CommAlgCat.HodgePair.exteriorMulPairing_app_tmul ((toHodgePair p R ψ).obj P) x
      y)).trans ?_
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply,
    objectwiseTensor.map_app_app_tmul, objectwiseTensor.obj_map_app_tmul, wedgePairing_app_tmul]
  -- `toHodgePairExteriorHom` is the exterior-algebra map of `freeModuleULiftEquiv`, an algebra
  -- map; `show` reads `x` in that exterior algebra
  exact (toHodgePairExteriorHom_app_apply p R ψ P _).trans ((map_mul
    (ExteriorAlgebra.map P.freeModuleULiftEquiv.toLinearMap)
    (show ExteriorAlgebra P.GenericRing (ULift.{u} (Fin P.rank) → P.GenericRing) from x) y).trans
    (congrArg₂ (· * ·) (toHodgePairExteriorHom_app_apply p R ψ P x).symm
      (toHodgePairExteriorHom_app_apply p R ψ P y).symm))

/-- **The comparison map respects cross products.** The comparison of `v × v'` is the wedge
product of the external product of the comparisons of `v` and `v'`. -/
theorem hodgeComparison_cross {q q' n : ℕ} (hq : q + q' = n)
    (v : N.HodgeCohomology.{t} q) (v' : N'.HodgeCohomology.{t} q') :
    hodgeComparison ψ toSqZero (((objectwiseTensor _).obj N).obj N')
        (Functor.hodgeCohomologyCross v v' hq) =
      TotalExt.comp (TotalExt.externalProduct (hodgeComparison ψ toSqZero N v)
        (hodgeComparison ψ toSqZero N' v')) (TotalExt.mk₀ (wedgePairing p R)) := by
  -- both sides pull the external product of `v` and `v'` back along `toSqZero ⊗ toSqZero` and
  -- push it forward along `toHodgePairExteriorHom` and the wedge product
  have hα : Functor.whiskerRight toSqZero (((objectwiseTensor _).obj N).obj N') ≫
      ((Functor.whiskeringLeft _ _ _).obj (toHodgePair p R ψ)).map
        (eqToHom (objectwiseTensor.comp_obj_obj TauCeti.CommAlgCat.HodgePair.sqZeroExt N N')) =
      ((objectwiseTensor _).map (Functor.whiskerRight toSqZero N :
          B ⋙ N ⟶ toHodgePair p R ψ ⋙ (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N))).app
          (B ⋙ N') ≫
        ((objectwiseTensor _).obj
          (toHodgePair p R ψ ⋙ (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N))).map
          (Functor.whiskerRight toSqZero N' :
            B ⋙ N' ⟶ toHodgePair p R ψ ⋙ (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N')) :=
    -- on `m ⊗ m'` both sides are `N(f) m ⊗ N'(f) m'`; the `eqToHom` is an identity, since
    -- `objectwiseTensor.comp_obj_obj` holds by `rfl`
    objectwiseTensor.hom_ext (M := B ⋙ N) (N := B ⋙ N') fun _ _ _ ↦ rfl
  have hβ := whiskerLeft_exteriorMulPairing_comp_toHodgePairExteriorHom (p := p) (R := R) ψ
  simp only [hodgeComparison, Functor.totalExtComparison_apply,
    Functor.toExt_hodgeCohomologyCross]
  rw [← TotalExt.comp_of_of (Ext.mk₀ _) _ (zero_add n),
    ← TotalExt.externalProduct_of_of_comp_mk₀ _ _ _ hq, TotalExt.map_comp, TotalExt.map_comp,
    TotalExt.map_mk₀, TotalExt.map_mk₀, TotalExt.map_whiskeringLeft_externalProduct,
    TotalExt.mk₀_comp_externalProduct, TotalExt.externalProduct_comp_mk₀_left_right]
  simp only [TotalExt.comp_assoc, TotalExt.mk₀_comp_mk₀]
  rw [← TotalExt.comp_assoc (TotalExt.mk₀ _) (TotalExt.mk₀ _), TotalExt.mk₀_comp_mk₀, hα]
  refine congrArg (TotalExt.comp _) ((TotalExt.comp_assoc _ _ _).trans ?_)
  rw [TotalExt.mk₀_comp_mk₀, Functor.whiskeringLeft_obj_map, hβ, Category.assoc]
  -- the two sides differ only in `(whiskeringLeft.obj φ).obj ⋀` versus `φ ⋙ ⋀`, equal by
  -- definition (`Functor.whiskeringLeft_obj_obj`)
  rfl

/-- **Product rule for the Hodge–Tate map.** For Hodge classes `v` of degree `q` and `v'`,
`λ_l (v × v') = ∑_{h ≤ l} C(l, h) (-1)^((q + h)(l - h)) μ (λ_h v ⊠ λ_{l-h} v')`, where `μ` is the
multiplication of the generic rings. -/
theorem hodgeTateMap_cross [EnoughInjectives (HodgeTatePair p R ⥤ AddCommGrpCat.{u})]
    {q q' n : ℕ} (hq : q + q' = n) (l : ℕ) (v : N.HodgeCohomology.{t} q)
    (v' : N'.HodgeCohomology.{t} q') :
    hodgeTateMap.{t, w} ψ toSqZero (((objectwiseTensor _).obj N).obj N') l n
        (ExtWithAction.toExt _ (Functor.hodgeCohomologyCross v v' hq)) =
      ∑ h ∈ Finset.range (l + 1), ((l.choose h : ℤ) * (-1) ^ ((q + h) * (l - h))) •
        TotalExt.comp (TotalExt.externalProduct
          (hodgeTateMap.{t, w} ψ toSqZero N h q (ExtWithAction.toExt _ v))
          (hodgeTateMap.{t, w} ψ toSqZero N' (l - h) q' (ExtWithAction.toExt _ v')))
          (TotalExt.mk₀ (genericMulPairing p R)) := by
  obtain ⟨x, hx⟩ := exists_hodgeComparison_eq_of ψ toSqZero N v
  have h_cross := hodgeComparison_cross ψ toSqZero hq v v'
  simp only [hodgeComparison] at hx h_cross
  rw [hodgeTateMap_apply, h_cross, hx]
  refine (contractionPow_externalProduct (M := B ⋙ N) (L := B ⋙ N') l x _).trans ?_
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [← hx, mul_smul, natCast_zsmul, hodgeTateMap_apply, hodgeTateMap_apply]

end TauCeti.PadicTest.HodgeTatePair
