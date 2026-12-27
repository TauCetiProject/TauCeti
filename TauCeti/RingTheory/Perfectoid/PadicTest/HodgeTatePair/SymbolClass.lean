/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.ExtClass
public import TauCeti.Algebra.Homology.Ext.FunctorCocycle
public import TauCeti.Algebra.Category.CommAlgCat.UnimodularUnits
public import TauCeti.RingTheory.Perfectoid.PadicTest.Thickening.Units
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge.GrothendieckSymbol.DegreeOne
public import TauCeti.RingTheory.Perfectoid.PadicTest.HodgeTatePair.Restrict

/-!
# The Hodge-Tate map on Grothendieck's symbol `[dT/T]`

The Hodge-Tate map `λ_1` sends Grothendieck's symbol `[dT/T] ∈ H^1_Hdg(𝔸¹, 𝔸¹ ∖ 0)` to minus the
restriction to Hodge-Tate pairs of the class `symbolUnitsClass` on `p`-adic tests: the Yoneda
product of
* the boundary class of `0 → ℤ[𝔸¹ ∖ 0] → ℤ[𝔸¹] → ℤ[𝔸¹] / ℤ[𝔸¹ ∖ 0] → 0`, and
* the class of the units sequence `0 → T → B_S^× → T^× → 0` of the thickening
  (`thickeningUnitsShortComplex`), pulled back along the coordinate `ℤ[𝔸¹ ∖ 0] → T^×`.

## Main definitions and statements

* `TauCeti.PadicTest.HodgeTatePair.symbolUnitsClass`: the degree-two class above
  (`symbolUnitsClass_def`).
* `TauCeti.PadicTest.HodgeTatePair.hodgeTateMap_symbolClass_one`:
  `λ_1 [dT/T] = -restrictToPairs symbolUnitsClass`.

## Implementation notes

Over a pair `(S, M)` the class `λ_1 [dT/T]` is the boundary class of `(𝔸¹, 𝔸¹ ∖ 0)` over `B_{S,M}`
followed by the form `dT/T` (`pairForm`), the contraction class and the projection to `T`
(`exists_hodgeTateMap_symbolClass_one_eq`); the restriction of `symbolUnitsClass` is the same
boundary class followed by the coordinate and the units class
(`restrictComparison_symbolUnitsClass`). The two are compared by
`FunctorCocycle.extClass_comp_mk₀` with the objectwise section `[v] ↦ b` of the units sequence, for
the coordinate `(b, (s, m))` of `v` (`mk₀_pairForm_comp_contractionCocycle_exteriorProj`).

The sign. The maps of `B_{S,M}` are `b ↦ f(b) + ι(φ₀ m)`. For a unit `(b, (s, m))` and `w` with
`s w = m`, `f(b) = (1 + ι(-φ₀ w)) (f(b) + ι(φ₀ m))` (`thickeningMap_eq_mul_pairRingMap`), and the
contraction cocycle sends `dT/T = w` to `φ₀ w`. The first map of `thickeningUnitsShortComplex` is
`t ↦ 1 + ι t`. The comparison therefore holds after precomposing it with `-1` on `T`, that is, for
the sequence with first map `t ↦ 1 - ι t`, whose class is the negative of the class of
`thickeningUnitsShortComplex`.

## References

* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0, descended from
  https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), file
  `src/Lib/Cohomology/PointClass/ProjectiveNonvanishing.lean`: declarations
  `New.Variety.hodgeTateMap_symbolClass` and
  `New.Variety.pull_mk₀_comp_contractionPow_one_eq_pull_extClass_oneSubMu`. The proof is adapted
  from them.
-/

public section

noncomputable section

universe t t' w u

open CategoryTheory Limits Abelian WittVector TrivSqZeroExt

namespace TauCeti.PadicTest.HodgeTatePair

open TauCeti.CommAlgCat TauCeti.Abelian

variable {p : ℕ} [Fact p.Prime] {R k : Type u} [CommRing R] [CommRing k]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
  [Perfectoid.IsIntegralPerfectoid p R] {ξ τ : WittVector p (PreTilt R p)}
  (hker : RingHom.ker (fontaineTheta R p) = Ideal.span {ξ})
  (hτ : IsUnit (algebraMap R (Localization.Away (p : R)) (fontaineTheta R p τ)))
  (ρ : k →+* fontaineThickening R p 2)

section SymbolUnitsClass

variable [HasExt.{t} (PadicTest p R ⥤ AddCommGrpCat.{u})]

/-- The degree-two class on `p`-adic tests whose restriction to pairs is `-λ_1 [dT/T]`: the Yoneda
product of the boundary class of `(𝔸¹, 𝔸¹ ∖ 0)` on tests with the units class of
`0 → T → B_S^× → T^× → 0` pulled back along the coordinate `ℤ[𝔸¹ ∖ 0] → T^×`. -/
def symbolUnitsClass :
    Ext.{t} (genericAlgFunctor ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ) ⋙
        cokernel (Functor.whiskerRight (unimodular.{u, 0, u} k (Fin 1)).ι AddCommGrpCat.free))
      (PadicTest.genericAddCommGrp p R) 2 :=
  ((unimodular.{u, 0, u} k (Fin 1)).shortExact_free.map_of_exact ((Functor.whiskeringLeft _ _ _).obj
    (genericAlgFunctor ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ)))).extClass.comp
    ((Ext.mk₀ (Functor.whiskerLeft
      (genericAlgFunctor ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ))
      (unimodularCoordUnits k))).comp (thickeningUnitsShortComplex_shortExact hker hτ).extClass
      (zero_add 1)) (by norm_num)

/-- `symbolUnitsClass` is the Yoneda product of the boundary class of `(𝔸¹, 𝔸¹ ∖ 0)` on tests with
the units class pulled back along the coordinate. -/
theorem symbolUnitsClass_def :
    symbolUnitsClass.{t} hker hτ ρ =
      ((unimodular.{u, 0, u} k (Fin 1)).shortExact_free.map_of_exact
        ((Functor.whiskeringLeft _ _ _).obj
          (genericAlgFunctor ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ)))).extClass.comp
        ((Ext.mk₀ (Functor.whiskerLeft
          (genericAlgFunctor ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ))
          (unimodularCoordUnits k))).comp (thickeningUnitsShortComplex_shortExact hker hτ).extClass
          (zero_add 1)) (by norm_num) :=
  (rfl)

end SymbolUnitsClass

/-- **The unit identity behind the sign.** For a point `x = (b, (s, m))` of `B_{S,M}` and `w` with
`s w = m`, the map of pairs `f = (f, (φ₀, φ₁))` satisfies `f(b) = (1 + ι(-φ₀ w)) (f(b) + ι(φ₀ m))`,
where `f(b) + ι(φ₀ m)` is the `B_{S'}` component of `pairRingMap f x`. -/
theorem thickeningMap_eq_mul_pairRingMap {P Q : HodgeTatePair p R} (f : P ⟶ Q)
    (x : P.pairRing) (w : ULift.{u} (Fin P.rank) → P.GenericRing)
    (hw : x.val.2.fst • w = x.val.2.snd) :
    thickeningMap f.testHom x.val.1 =
      (1 + Q.test.thickeningι hker hτ (-(f.modHom (P.freeModuleULiftEquiv w)).fst)) *
        (pairRingMap hker hτ f x).val.1 := by
  have key (c a : Q.GenericRing) (B : Q.test.Thickening) (hB : Q.test.thickeningProj B = c) :
      B = (1 + Q.test.thickeningι hker hτ (-a)) * (B + Q.test.thickeningι hker hτ (c * a)) := by
    rw [add_mul, one_mul, mul_add, mul_comm (Q.test.thickeningι hker hτ (-a)) B, mul_thickeningι,
      hB, thickeningι_mul_thickeningι, add_zero, add_assoc, ← map_add,
      show c * a + c * -a = 0 by ring, map_zero, add_zero]
  rw [pairRingMap_apply_val_fst, ← hw, LinearEquiv.map_smul, LinearMap.map_smulₛₗ, Prod.smul_fst,
    smul_eq_mul]
  refine key _ _ _ ?_
  rw [thickeningProj_thickeningMap, thickeningProj_pairRing]
  -- `(genericRingMap f).toRingHom` and `genericRingMap f` have the same underlying function.
  rfl

/-- The `B_S` component of the coordinate of a point of `𝔸¹ ∖ 0` over `B_{S,M}`, a unit of
`B_S`. -/
private def pairUnitFst (P : HodgeTatePair p R)
    (v : (unimodular.{u, 0, u} k (Fin 1)).toFunctor.obj ((pairAlg hker hτ ρ).obj P)) :
    P.test.Thickeningˣ :=
  Units.map (RingHom.pullbackFst P.test.thickeningProj
      (TrivSqZeroExt.fstHom P.GenericRing P.GenericRing
        (ULift.{u} (Fin P.rank) → P.GenericRing)).toRingHom).toMonoidHom
    (isUnit_of_mem_unimodular_one k v.property).unit

/-- The value of `pairUnitFst` is the `B_S` component of the coordinate. -/
private theorem val_pairUnitFst (P : HodgeTatePair p R)
    (v : (unimodular.{u, 0, u} k (Fin 1)).toFunctor.obj ((pairAlg hker hτ ρ).obj P)) :
    (pairUnitFst hker hτ ρ P v : P.test.Thickening) =
      (show P.pairRing from (v.val : Fin 1 → (pairAlg hker hτ ρ).obj P) 0).val.1 :=
  (rfl)

/-- The objectwise section `ℤ[𝔸¹ ∖ 0](B_{S,M}) → B_Sˣ`, `[v] ↦ ` the `B_S` component of `v`. -/
private def pairUnitSection (P : HodgeTatePair p R) :
    (pairAlg hker hτ ρ ⋙ (unimodular.{u, 0, u} k (Fin 1)).toFunctor ⋙ AddCommGrpCat.free).obj P ⟶
      ((thickeningUnitsShortComplex hker hτ).map
        ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj (forgetTest p R))).X₂.obj P :=
  AddCommGrpCat.freeDesc fun v ↦ Additive.ofMul (pairUnitFst hker hτ ρ P v)

/-- The coordinate `ℤ[𝔸¹ ∖ 0](B_{S,M}) → Tˣ` on pairs: `[v] ↦ ` the image of `v` in `T`. -/
def pairCoordUnits :
    pairAlg hker hτ ρ ⋙ (unimodular.{u, 0, u} k (Fin 1)).toFunctor ⋙ AddCommGrpCat.free ⟶
      forgetTest p R ⋙ (thickeningUnitsShortComplex hker hτ).X₃ :=
  Functor.whiskerRight (pairAlgToGeneric hker hτ ρ)
      ((unimodular.{u, 0, u} k (Fin 1)).toFunctor ⋙ AddCommGrpCat.free) ≫
    Functor.whiskerLeft (forgetTest p R) (Functor.whiskerLeft
      (genericAlgFunctor ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ))
      (unimodularCoordUnits k))

/-- The pullback `ℤ[𝔸¹ ∖ 0](B_{S,M}) → ⋀_T M` to pairs of a map `ω : ℤ[𝔸¹ ∖ 0] ⟶ ⋀` on
square-zero extensions, along `B_{S,M} → T ⊕ M`. When `ω` is `dT/T`, this is the form `dT/T` on
pairs (`exists_pairForm_app_freeMk`). -/
def pairForm
    (ω : ((unimodular.{u, 0, u} k (Fin 1)).whiskerLeft HodgePair.sqZeroExt).toFunctor ⋙
      AddCommGrpCat.free ⟶ HodgePair.exteriorAddCommGrp) :
    pairAlg hker hτ ρ ⋙ (unimodular.{u, 0, u} k (Fin 1)).toFunctor ⋙ AddCommGrpCat.free ⟶
      exteriorAlg p R :=
  Functor.whiskerRight (pairAlgToSqZero hker hτ ρ)
      ((unimodular.{u, 0, u} k (Fin 1)).toFunctor ⋙ AddCommGrpCat.free) ≫
    Functor.whiskerLeft (toHodgePair p R ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ))
      (Functor.whiskerRight
        ((unimodular.{u, 0, u} k (Fin 1)).whiskerLeftToFunctorIso HodgePair.sqZeroExt).hom
        AddCommGrpCat.free ≫ ω) ≫
    toHodgePairExteriorHom p R ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ)

/-- `pairForm ω` is the pullback of `ω` along `B_{S,M} → T ⊕ M`, followed by the identification of
exterior algebras. -/
theorem pairForm_def
    (ω : ((unimodular.{u, 0, u} k (Fin 1)).whiskerLeft HodgePair.sqZeroExt).toFunctor ⋙
      AddCommGrpCat.free ⟶ HodgePair.exteriorAddCommGrp) :
    pairForm hker hτ ρ ω =
      Functor.whiskerRight (pairAlgToSqZero hker hτ ρ)
          ((unimodular.{u, 0, u} k (Fin 1)).toFunctor ⋙ AddCommGrpCat.free) ≫
        Functor.whiskerLeft (toHodgePair p R ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ))
          (Functor.whiskerRight
            ((unimodular.{u, 0, u} k (Fin 1)).whiskerLeftToFunctorIso HodgePair.sqZeroExt).hom
            AddCommGrpCat.free ≫ ω) ≫
        toHodgePairExteriorHom p R ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ) :=
  (rfl)

variable {ρ} in
/-- On a generator `[v]`, `pairForm ω` is `ι w` for some `w` with `s w = m`, where `(s, m)` is the
`T ⊕ M` component of the coordinate of `v`, as soon as `ω` is `dT/T`. -/
theorem exists_pairForm_app_freeMk
    {ω : ((unimodular.{u, 0, u} k (Fin 1)).whiskerLeft HodgePair.sqZeroExt).toFunctor ⋙
      AddCommGrpCat.free ⟶ HodgePair.exteriorAddCommGrp}
    (hω : ∀ (X : HodgePair.{u} k)
      (v : ((unimodular.{u, 0, u} k (Fin 1)).whiskerLeft HodgePair.sqZeroExt).toFunctor.obj X),
      ∃ w : X.Index → X.baseAlg, (v.val 0).fst • w = (v.val 0).snd ∧
        ω.app X (AddCommGrpCat.freeMk v) =
          (ExteriorAlgebra.ι X.baseAlg w : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)))
    (P : HodgeTatePair p R)
    (v : (unimodular.{u, 0, u} k (Fin 1)).toFunctor.obj ((pairAlg hker hτ ρ).obj P)) :
    ∃ w : ULift.{u} (Fin P.rank) → P.GenericRing,
      (show P.pairRing from (v.val : Fin 1 → (pairAlg hker hτ ρ).obj P) 0).val.2.fst • w =
        (show P.pairRing from (v.val : Fin 1 → (pairAlg hker hτ ρ).obj P) 0).val.2.snd ∧
      (pairForm hker hτ ρ ω).app P (AddCommGrpCat.freeMk v) =
        ExteriorAlgebra.ι P.GenericRing (P.freeModuleULiftEquiv w) := by
  set X := (toHodgePair p R ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ)).obj P
  set v' := ((unimodular.{u, 0, u} k (Fin 1)).whiskerLeftToFunctorIso HodgePair.sqZeroExt).hom.app
    X ((unimodular.{u, 0, u} k (Fin 1)).toFunctor.map ((pairAlgToSqZero hker hτ ρ).app P) v)
  obtain ⟨w, hw, hωv⟩ := hω X v'
  have hv' : (v'.val 0 : HodgePair.sqZeroExt.obj X) =
      (show P.pairRing from (v.val : Fin 1 → (pairAlg hker hτ ρ).obj P) 0).val.2 := by
    rw [Subfunctor.whiskerLeftToFunctorIso_hom_app_val]
    exact (unimodular_toFunctor_map_apply k _ v 0).trans (pairAlgToSqZero_app_apply hker hτ ρ P _)
  refine ⟨w, by rw [hv'] at hw; exact hw, ?_⟩
  simp only [pairForm, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    ConcreteCategory.comp_apply]
  rw [Functor.comp_map, AddCommGrpCat.free_map_apply, AddCommGrpCat.free_map_apply, hωv]
  -- `X.baseAlg` is `P.GenericRing` and `X.Index` is `ULift (Fin P.rank)` (`toHodgePair_obj_…`).
  exact (toHodgePairExteriorHom_app_apply p R _ P _).trans (ExteriorAlgebra.map_apply_ι _ _)


/-- `pairUnitSection` sends a generator `[v]` to the `B_S` component of `v`. -/
private theorem pairUnitSection_freeMk (P : HodgeTatePair p R)
    (v : (unimodular.{u, 0, u} k (Fin 1)).toFunctor.obj ((pairAlg hker hτ ρ).obj P)) :
    pairUnitSection hker hτ ρ P (AddCommGrpCat.freeMk v) =
      Additive.ofMul (pairUnitFst hker hτ ρ P v) :=
  AddCommGrpCat.freeDesc_apply _ v

/-- `pairCoordUnits` sends a generator `[v]` to the image in `T` of the coordinate of `v`. -/
theorem val_pairCoordUnits_app_freeMk (P : HodgeTatePair p R)
    (v : (unimodular.{u, 0, u} k (Fin 1)).toFunctor.obj ((pairAlg hker hτ ρ).obj P)) :
    ((Additive.toMul ((pairCoordUnits hker hτ ρ).app P (AddCommGrpCat.freeMk v)) :
        P.GenericRingˣ) : P.GenericRing) =
      P.test.thickeningProj
        (show P.pairRing from (v.val : Fin 1 → (pairAlg hker hτ ρ).obj P) 0).val.1 := by
  -- Evaluate the composite `pairCoordUnits` pointwise.
  change ((Additive.toMul ((unimodularCoordUnits k).app _
    ((Functor.whiskerRight (pairAlgToGeneric hker hτ ρ)
      ((unimodular.{u, 0, u} k (Fin 1)).toFunctor ⋙ AddCommGrpCat.free)).app P
        (AddCommGrpCat.freeMk v))) : P.GenericRingˣ) : P.GenericRing) = _
  rw [Functor.whiskerRight_app, Functor.comp_map, AddCommGrpCat.free_map_apply,
    unimodularCoordUnits_app_freeMk]
  -- The unit `(v' 0).unit` has value `v' 0`, for `v'` the image of `v` in `T`; both sides are
  -- `θ(b)` for the coordinate `(b, (s, m))` of `v`.
  exact (unimodular_toFunctor_map_apply k _ v 0).trans
    ((pairAlgToGeneric_app_apply hker hτ ρ P _).trans (pairRingToGeneric_apply P _))

/-- The section `pairUnitSection` lifts the coordinate `pairCoordUnits` through the projection
`B_S^× → T^×`. -/
private theorem pairUnitSection_comp_g (P : HodgeTatePair p R) :
    pairUnitSection hker hτ ρ P ≫ ((thickeningUnitsShortComplex hker hτ).map
        ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj (forgetTest p R))).g.app P =
      (pairCoordUnits hker hτ ρ).app P := by
  refine AddCommGrpCat.free_hom_ext fun v ↦ Additive.toMul.injective (Units.ext ?_)
  rw [ConcreteCategory.comp_apply, pairUnitSection_freeMk]
  refine (congrArg Units.val (toMul_thickeningUnitsShortComplex_g_app hker hτ P.test _)).trans ?_
  -- `pairUnitFst` has value the `B_S` component of the coordinate (`val_pairUnitFst`).
  exact (val_pairCoordUnits_app_freeMk hker hτ ρ P v).symm

variable {ρ} in
/-- **The failure of naturality of the section.** The failure of `pairUnitSection` to be natural is
the contraction cocycle on `pairForm ω`, projected to `T` with the sign `-1` and mapped to `B_S^×`
by `t ↦ 1 + ι t`; this is `thickeningMap_eq_mul_pairRingMap`. -/
private theorem pairUnitSection_comp_map
    {ω : ((unimodular.{u, 0, u} k (Fin 1)).whiskerLeft HodgePair.sqZeroExt).toFunctor ⋙
      AddCommGrpCat.free ⟶ HodgePair.exteriorAddCommGrp}
    (hω : ∀ (X : HodgePair.{u} k)
      (v : ((unimodular.{u, 0, u} k (Fin 1)).whiskerLeft HodgePair.sqZeroExt).toFunctor.obj X),
      ∃ w : X.Index → X.baseAlg, (v.val 0).fst • w = (v.val 0).snd ∧
        ω.app X (AddCommGrpCat.freeMk v) =
          (ExteriorAlgebra.ι X.baseAlg w : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)))
    {P Q : HodgeTatePair p R} (f : P ⟶ Q) :
    pairUnitSection hker hτ ρ P ≫ ((thickeningUnitsShortComplex hker hτ).map
        ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj (forgetTest p R))).X₂.map f =
      ((contractionCocycle p R).precomp (pairForm hker hτ ρ ω)).component f ≫
        (-exteriorProj p R).app Q ≫ ((thickeningUnitsShortComplex hker hτ).map
          ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj (forgetTest p R))).f.app Q +
      (pairAlg hker hτ ρ ⋙ (unimodular.{u, 0, u} k (Fin 1)).toFunctor ⋙
        AddCommGrpCat.free).map f ≫ pairUnitSection hker hτ ρ Q := by
  refine AddCommGrpCat.free_hom_ext fun v ↦ Additive.toMul.injective (Units.ext ?_)
  obtain ⟨w, hw, hγ⟩ := exists_pairForm_app_freeMk hker hτ hω P v
  have hL : ((Additive.toMul ((pairUnitSection hker hτ ρ P ≫
      ((thickeningUnitsShortComplex hker hτ).map
        ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj (forgetTest p R))).X₂.map f)
        (AddCommGrpCat.freeMk v)) : Q.test.Thickeningˣ) : Q.test.Thickening) =
      thickeningMap f.testHom (pairUnitFst hker hτ ρ P v : P.test.Thickening) := by
    rw [ConcreteCategory.comp_apply, pairUnitSection_freeMk]
    -- `X₂` of the units sequence is `additiveUnits` of `thickeningRingFunctor`.
    exact (congrArg Units.val (CommRingCat.additiveUnits_map_apply _ _)).trans
      (thickeningRingFunctor_map_apply _ _)
  have hκ : (-exteriorProj p R).app Q (((contractionCocycle p R).precomp
      (pairForm hker hτ ρ ω)).component f (AddCommGrpCat.freeMk v)) =
      -(f.modHom (P.freeModuleULiftEquiv w)).fst := by
    rw [FunctorCocycle.precomp_component, ConcreteCategory.comp_apply, hγ,
      contractionCocycle_component_apply, ExteriorAlgebra.semilinearContraction_ι,
      NatTrans.app_neg]
    -- Negation of maps of abelian groups is pointwise, and `exteriorProj` is `algebraMapInv`.
    have h₀ := (exteriorProj_app_apply p R Q _).trans
      (ExteriorAlgebra.algebraMap_leftInverse _ (f.modHom (P.freeModuleULiftEquiv w)).fst)
    exact congrArg Neg.neg h₀
  have h₁ : ((Additive.toMul ((((contractionCocycle p R).precomp
      (pairForm hker hτ ρ ω)).component f ≫ (-exteriorProj p R).app Q ≫
        (oneAddThickeningιNatTrans hker hτ).app Q.test) (AddCommGrpCat.freeMk v)) :
          Q.test.Thickeningˣ) : Q.test.Thickening) =
      1 + Q.test.thickeningι hker hτ (-(f.modHom (P.freeModuleULiftEquiv w)).fst) := by
    -- Evaluate the composite of three maps of abelian groups pointwise.
    change ((Additive.toMul ((oneAddThickeningιNatTrans hker hτ).app Q.test
      ((-exteriorProj p R).app Q (((contractionCocycle p R).precomp
        (pairForm hker hτ ρ ω)).component f (AddCommGrpCat.freeMk v)))) :
          Q.test.Thickeningˣ) : Q.test.Thickening) = _
    rw [hκ]
    exact val_oneAddThickeningιNatTrans_app hker hτ Q.test _
  have h₂ : ((Additive.toMul (((pairAlg hker hτ ρ ⋙ (unimodular.{u, 0, u} k (Fin 1)).toFunctor ⋙
      AddCommGrpCat.free).map f ≫ pairUnitSection hker hτ ρ Q) (AddCommGrpCat.freeMk v)) :
          Q.test.Thickeningˣ) : Q.test.Thickening) =
      (pairRingMap hker hτ f
        (show P.pairRing from (v.val : Fin 1 → (pairAlg hker hτ ρ).obj P) 0)).val.1 := by
    rw [ConcreteCategory.comp_apply, Functor.comp_map, Functor.comp_map,
      AddCommGrpCat.free_map_apply, pairUnitSection_freeMk]
    -- The coordinate of the image of `v` is `pairRingMap f` of the coordinate of `v`.
    exact (val_pairUnitFst hker hτ ρ Q _).trans (congrArg (fun x : Q.pairRing ↦ x.val.1)
      ((unimodular_toFunctor_map_apply k _ v 0).trans (pairAlg_map_apply hker hτ ρ f _)))
  rw [AddCommGrpCat.hom_add_apply]
  refine hL.trans ((thickeningMap_eq_mul_pairRingMap hker hτ f _ w hw).trans ?_)
  refine (congrArg₂ (· * ·) h₁.symm h₂.symm).trans ?_
  -- `Additive.toMul (a + b)` is `Additive.toMul a * Additive.toMul b` by definition.
  rfl

variable [HasExt.{w} (HodgeTatePair p R ⥤ AddCommGrpCat.{u})]

variable {ρ} in
/-- **The cocycle computation of `λ_1 [dT/T]`.** For `ω` sending a unit `a + m` to some `w` with
`a w = m`, pulling the contraction class back along `pairForm ω` and projecting to `T` gives minus
the pullback of the units class of `0 → T → B_S^× → T^× → 0` along the coordinate
(`pairCoordUnits`). -/
theorem mk₀_pairForm_comp_contractionCocycle_exteriorProj
    {ω : ((unimodular.{u, 0, u} k (Fin 1)).whiskerLeft HodgePair.sqZeroExt).toFunctor ⋙
      AddCommGrpCat.free ⟶ HodgePair.exteriorAddCommGrp}
    (hω : ∀ (X : HodgePair.{u} k)
      (v : ((unimodular.{u, 0, u} k (Fin 1)).whiskerLeft HodgePair.sqZeroExt).toFunctor.obj X),
      ∃ w : X.Index → X.baseAlg, (v.val 0).fst • w = (v.val 0).snd ∧
        ω.app X (AddCommGrpCat.freeMk v) =
          (ExteriorAlgebra.ι X.baseAlg w : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg))) :
    (Ext.mk₀ (pairForm hker hτ ρ ω)).comp
        ((contractionCocycle p R).extClass.comp (Ext.mk₀ (exteriorProj p R)) (add_zero 1))
        (zero_add 1) =
      -(Ext.mk₀ (pairCoordUnits hker hτ ρ)).comp
        ((thickeningUnitsShortComplex_shortExact hker hτ).map_of_exact
          ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj (forgetTest p R))).extClass
        (zero_add 1) := by
  have h := ((contractionCocycle p R).precomp (pairForm hker hτ ρ ω)).extClass_comp_mk₀
    ((thickeningUnitsShortComplex_shortExact hker hτ).map_of_exact
      ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj (forgetTest p R)))
    (pairCoordUnits hker hτ ρ) (-exteriorProj p R) (pairUnitSection hker hτ ρ) ?_ ?_
  · have hneg : ((contractionCocycle p R).precomp (pairForm hker hτ ρ ω)).extClass.comp
        (Ext.mk₀ (-exteriorProj p R)) (add_zero 1) =
        -(Ext.mk₀ (pairForm hker hτ ρ ω)).comp
          ((contractionCocycle p R).extClass.comp (Ext.mk₀ (exteriorProj p R)) (add_zero 1))
          (zero_add 1) := by
      rw [Ext.mk₀_neg, Ext.comp_neg, FunctorCocycle.precomp_extClass,
        Ext.comp_assoc_of_third_deg_zero]
    -- `h` and `hneg` have the same left-hand side, up to unfolding `genericAddCommGrp`.
    exact neg_eq_iff_eq_neg.mp (hneg.symm.trans h)
  · exact pairUnitSection_comp_g hker hτ ρ
  · exact pairUnitSection_comp_map hker hτ hω

omit [HasExt.{w} (HodgeTatePair p R ⥤ AddCommGrpCat.{u})] in
/-- `pairForm ω` is the leg `τ₁` of the map of free sequences along `pairAlgToSqZero`, followed by
`ω` and the identification of exterior algebras. -/
private theorem whiskerLeftFreeShortComplexHom_τ₁_comp
    (ω : ((unimodular.{u, 0, u} k (Fin 1)).whiskerLeft HodgePair.sqZeroExt).toFunctor ⋙
      AddCommGrpCat.free ⟶ HodgePair.exteriorAddCommGrp) :
    ((unimodular.{u, 0, u} k (Fin 1)).whiskerLeftFreeShortComplexHom
      (pairAlgToSqZero hker hτ ρ)).τ₁ ≫
        Functor.whiskerLeft (toHodgePair p R ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ))
          ω ≫ toHodgePairExteriorHom p R ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ) =
      pairForm hker hτ ρ ω := by
  simp only [Subfunctor.whiskerLeftFreeShortComplexHom_τ₁, pairForm, Functor.whiskerLeft_comp,
    Category.assoc]

variable [HasExt.{t'} (TauCeti.CommAlgCat.HodgePair.{u} k ⥤ AddCommGrpCat.{u})]

/-- **`λ_1 [dT/T]` as a Yoneda product on pairs.** For the form `ω = dT/T` of
`HodgePair.exists_toExt_symbolClass_one`, `λ_1 [dT/T]` is the boundary class of `(𝔸¹, 𝔸¹ ∖ 0)` over
`B_{S,M}`, followed by `pairForm ω`, the contraction class and the projection to `T`. -/
theorem exists_hodgeTateMap_symbolClass_one_eq :
    ∃ ω : ((unimodular.{u, 0, u} k (Fin 1)).whiskerLeft HodgePair.sqZeroExt).toFunctor ⋙
        AddCommGrpCat.free ⟶ HodgePair.exteriorAddCommGrp,
      (∀ (X : HodgePair.{u} k)
        (v : ((unimodular.{u, 0, u} k (Fin 1)).whiskerLeft HodgePair.sqZeroExt).toFunctor.obj X),
        ∃ w : X.Index → X.baseAlg, (v.val 0).fst • w = (v.val 0).snd ∧
          ω.app X (AddCommGrpCat.freeMk v) =
            (ExteriorAlgebra.ι X.baseAlg w : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg))) ∧
      hodgeTateMap.{t', w} ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ)
          (pairAlgToSqZero hker hτ ρ)
          (cokernel (Functor.whiskerRight (unimodular.{u, 0, u} k (Fin 1)).ι AddCommGrpCat.free))
          1 1 (ExtWithAction.toExt _ (HodgePair.symbolClass.{t'} 1)) =
        DirectSum.of _ 2 (((unimodular.{u, 0, u} k (Fin 1)).shortExact_free.map_of_exact
          ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj (pairAlg hker hτ ρ))).extClass.comp
          ((Ext.mk₀ (pairForm hker hτ ρ ω)).comp
            ((contractionCocycle p R).extClass.comp (Ext.mk₀ (exteriorProj p R)) (add_zero 1))
            (zero_add 1)) (by norm_num)) := by
  obtain ⟨ω, hω, hx⟩ := HodgePair.exists_toExt_symbolClass_one.{t'} (k := k)
  refine ⟨ω, hω, ?_⟩
  rw [hodgeTateMap_apply, hx, Functor.totalExtComparison_of, contractionPow_def, pow_one,
    FunctorCocycle.totalExtClass_def, TotalExt.comp_of_of _ _ (add_zero 1),
    TotalExt.comp_of_of _ _ (by norm_num : 1 + 1 = 2)]
  refine congrArg (DirectSum.of _ 2) ?_
  refine (congrArg (fun y ↦ Ext.comp y _ (by norm_num : 1 + 1 = 2))
    (Functor.extComparison_mk₀_comp_extClass_comp_mk₀
      (N := HodgePair.sqZeroExt ⋙
        cokernel (Functor.whiskerRight (unimodular.{u, 0, u} k (Fin 1)).ι AddCommGrpCat.free))
      (toHodgePair p R ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ))
      ((unimodular.{u, 0, u} k (Fin 1)).whiskerLeft HodgePair.sqZeroExt).shortExact_free
      ((unimodular.{u, 0, u} k (Fin 1)).shortExact_free.map_of_exact
        ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj (pairAlg hker hτ ρ)))
      (toHodgePairExteriorHom p R ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ))
      (Functor.whiskerRight (pairAlgToSqZero hker hτ ρ)
        (cokernel (Functor.whiskerRight (unimodular.{u, 0, u} k (Fin 1)).ι AddCommGrpCat.free)))
      ((unimodular.{u, 0, u} k (Fin 1)).whiskerLeftCokernelFreeIso HodgePair.sqZeroExt).hom ω
      ((unimodular.{u, 0, u} k (Fin 1)).whiskerLeftFreeShortComplexHom (pairAlgToSqZero hker hτ ρ))
      (Subfunctor.whiskerLeftFreeShortComplexHom_τ₃ _ _))).trans ?_
  rw [Ext.comp_assoc_of_second_deg_zero, whiskerLeftFreeShortComplexHom_τ₁_comp]

variable [HasExt.{t} (PadicTest p R ⥤ AddCommGrpCat.{u})]

omit [HasExt.{t'} (TauCeti.CommAlgCat.HodgePair.{u} k ⥤ AddCommGrpCat.{u})] in
/-- **Restriction of `symbolUnitsClass` to pairs.** It is the Yoneda product of the boundary class
of `(𝔸¹, 𝔸¹ ∖ 0)` over `B_{S,M}` with the pullback of the units class along `pairCoordUnits`. -/
theorem restrictComparison_symbolUnitsClass :
    restrictComparison.{t, w} hker hτ ρ
        (cokernel (Functor.whiskerRight (unimodular.{u, 0, u} k (Fin 1)).ι AddCommGrpCat.free)) 2
        (symbolUnitsClass.{t} hker hτ ρ) =
      ((unimodular.{u, 0, u} k (Fin 1)).shortExact_free.map_of_exact
        ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj (pairAlg hker hτ ρ))).extClass.comp
        ((Ext.mk₀ (pairCoordUnits hker hτ ρ)).comp
          ((thickeningUnitsShortComplex_shortExact hker hτ).map_of_exact
            ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj (forgetTest p R))).extClass
          (zero_add 1)) (by norm_num) := by
  -- The map of free sequences along `pairAlgToGeneric`, and its legs `τ₁` and `τ₃`.
  let e := (ShortComplex.mk
      (Functor.whiskerRight (unimodular.{u, 0, u} k (Fin 1)).ι AddCommGrpCat.free)
      (cokernel.π _) (cokernel.condition _)).mapNatTrans
    ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).map (pairAlgToGeneric hker hτ ρ))
  have hτ₁ : e.τ₁ ≫ (forgetTest p R).whiskerLeft
      ((genericAlgFunctor ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ)).whiskerLeft
        (unimodularCoordUnits k)) = pairCoordUnits hker hτ ρ := by
    rw [ShortComplex.mapNatTrans_τ₁, pairCoordUnits]
    -- `(whiskeringLeft _ _ _).map η` at `ℤ[𝔸¹ ∖ 0]` is `whiskerRight η ℤ[𝔸¹ ∖ 0]`.
    rfl
  have hτ₃ : e.τ₃ = Functor.whiskerRight (pairAlgToGeneric hker hτ ρ)
      (cokernel (Functor.whiskerRight (unimodular.{u, 0, u} k (Fin 1)).ι AddCommGrpCat.free)) := by
    rw [ShortComplex.mapNatTrans_τ₃]
    -- `(whiskeringLeft _ _ _).map η` at the cokernel is `whiskerRight η` of the cokernel.
    rfl
  rw [restrictComparison_def, symbolUnitsClass_def, ← hτ₁, ← hτ₃]
  exact Functor.extComparison_extClass_comp_mk₀_comp_extClass (forgetTest p R)
    ((unimodular.{u, 0, u} k (Fin 1)).shortExact_free.map_of_exact
      ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj
        (genericAlgFunctor ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ))))
    (thickeningUnitsShortComplex_shortExact hker hτ)
    ((unimodular.{u, 0, u} k (Fin 1)).shortExact_free.map_of_exact
      ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj (pairAlg hker hτ ρ))) e
    (Functor.whiskerLeft (genericAlgFunctor ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ))
      (unimodularCoordUnits k))

/-- **The Hodge-Tate map on `[dT/T]`.** The Hodge-Tate map `λ_1` sends Grothendieck's symbol
`[dT/T]` to minus the restriction to pairs of `symbolUnitsClass`. The sign comes from the first
map `t ↦ 1 + ι t` of `thickeningUnitsShortComplex` (`thickeningMap_eq_mul_pairRingMap`). -/
theorem hodgeTateMap_symbolClass_one :
    hodgeTateMap.{t', w} ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ)
        (pairAlgToSqZero hker hτ ρ)
        (cokernel (Functor.whiskerRight (unimodular.{u, 0, u} k (Fin 1)).ι AddCommGrpCat.free))
        1 1 (ExtWithAction.toExt _ (HodgePair.symbolClass.{t'} 1)) =
      -restrictToPairs.{t, w} hker hτ ρ _ 2 (symbolUnitsClass.{t} hker hτ ρ) := by
  obtain ⟨ω, hω, h⟩ := exists_hodgeTateMap_symbolClass_one_eq.{t', w} hker hτ ρ
  rw [h, mk₀_pairForm_comp_contractionCocycle_exteriorProj hker hτ hω, restrictToPairs_apply,
    restrictComparison_symbolUnitsClass]
  -- Both sides live in degree `2` of the same total Ext group, up to unfolding `Functor.comp`.
  exact (congrArg (DirectSum.of _ 2) (Ext.comp_neg _ _ _)).trans (map_neg _ _)

end TauCeti.PadicTest.HodgeTatePair

end
