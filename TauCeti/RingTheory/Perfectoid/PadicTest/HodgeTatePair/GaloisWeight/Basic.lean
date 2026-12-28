/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PadicTest.HodgeTatePair.GaloisWeight.PairAlg
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge.BaseChange
import TauCeti.Algebra.Homology.Ext.YonedaPower
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Total.Weighted.Twist
import TauCeti.CategoryTheory.Functor.Basic

/-!
# The weight of the Hodge–Tate map under twists

Let `R` be integral perfectoid, `ξ` a generator of `ker θ_R` and `τ` with `θ_R(τ)` a unit of
`R[1/p]`. Let `ρ : k →+* B_R`, let `f : E →+* k`, and let `g : R →+* R` fix the image of `E` in
`B_R`. Suppose that `g(ξτ) ≡ a·ξτ` modulo `(ker θ_R)²` and that `t : k` has `θ_R(a)·θ(ρ(t)) = 1`.

Let `x` be a Hodge class of degree `q` of a functor `N` on `E`-algebras, and suppose that the
Hodge–Tate map `λ_h` sends the base change of `x` to `k` to the restriction to pairs of a class `ζ`
on `p`-adic tests. Then the pull-back of `ζ` along the twist `S ↦ gS` has the same restriction to
pairs as `t ^ h • ζ` (`TauCeti.PadicTest.HodgeTatePair.restrictToPairs_twist_eq_smul`).

The proof pulls the Hodge class back along the natural maps `(b, (s, m)) ↦ (b, (s, t • m))` from
`B_{S,M}` to the ring of `(gS, M)`. As `x` comes from `E`, this only rescales `M` by `t`; the class
`κ_h` does not change under the twist, and it turns the scaling of `M` into the factor `t ^ h`.

## Provenance

Adapted and generalized from
<https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5>
(commit `bc0e48a9c6`, Apache 2.0, Copyright 2026 Anthropic, PBC, which descends from
<https://github.com/lsernau/grh-lean>), file `src/Lib/PadicComparison/HodgeTate/GaloisWeight.lean`
(`New.Variety.hodgeTateMap_galois_twist`). There the base is `O_C`, `g` is in the Galois group and
`t` is a value of the cyclotomic character.
-/

public section

noncomputable section

universe t₁ t₂ t₃ t₄ u

open CategoryTheory Abelian Ideal WittVector TauCeti.Abelian

namespace TauCeti.PadicTest.HodgeTatePair

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
variable [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
variable [Perfectoid.IsIntegralPerfectoid p R] {ξ τ : WittVector p (PreTilt R p)}
  (hker : RingHom.ker (fontaineTheta R p) = span {ξ})
  (hτ : IsUnit (algebraMap R (Localization.Away (p : R)) (fontaineTheta R p τ)))
  (g : R →+* R) {a : WittVector p (PreTilt R p)}
  (hg : WittVector.map (PreTilt.map p g) (ξ * τ) - a * (ξ * τ) ∈
    RingHom.ker (fontaineTheta R p) ^ 2)
  {k E : Type u} [CommRing k] [CommRing E] (ρ : k →+* fontaineThickening R p 2)
  (f : E →+* k) (hf : ((fontaineThickeningMap p 2 g).comp ρ).comp f = ρ.comp f)
variable {t : k}
  (ht : algebraMap R _ (fontaineTheta R p a) * fontaineThickeningProj R p 2 two_ne_zero (ρ t) = 1)
  (N : CommAlgCat.{u} E ⥤ AddCommGrpCat.{u})

/-- A functor carries a commutative square to a commutative square, up to an identity. -/
private theorem map_comp_map_comp_eq {A B : Type*} [Category* A] [Category* B] (N : A ⥤ B)
    {W X X' Y : A} {r : W ⟶ X} {s : X ⟶ Y} {r' : W ⟶ X'} {s' : X' ⟶ Y} (h : r ≫ s = r' ≫ s')
    {e : N.obj Y ⟶ N.obj Y} (he : e = 𝟙 _) :
    N.map r ≫ N.map s ≫ e = N.map r' ≫ N.map s' := by
  rw [he, Category.comp_id, ← N.map_comp, h, N.map_comp]

/-- `N` of the projections `B_{S,M} → T`, compared with their twists. -/
private theorem whiskerRight_pairAlgToGeneric_app_comp_twist (P : HodgeTatePair p R) :
    (Functor.whiskerRight (pairAlgToGeneric hker hτ ρ) (CommAlgCat.restrictScalars f ⋙ N)).app P ≫
        (Functor.whiskerRight (twistGenericAlgFunctorIso
            ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ) f g
            (awayNatCastMap_comp_fontaineThickeningProj_comp g ρ f hf)).inv N).app P.test ≫
          (genericAlgFunctor ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ) ⋙
            CommAlgCat.restrictScalars f ⋙ N).map ((twistForgetTestIso g).inv.app P) =
      (Functor.whiskerRight (pairAlgScaleTwist hker hτ g hg ρ f hf ht) N).app P ≫
        (Functor.whiskerRight (pairAlgToGeneric hker hτ ρ)
          (CommAlgCat.restrictScalars f ⋙ N)).app (P.twist g) :=
  map_comp_map_comp_eq N
    (pairAlgScaleTwist_app_comp_pairAlgToGeneric_app hker hτ g hg ρ f hf ht P).symm <|
      (congrArg _ (twistForgetTestIso_inv_app g P)).trans (CategoryTheory.Functor.map_id _ _)

/-- `N` of the projections `B_{S,M} → T ⊕ M`, compared with their twists. -/
private theorem whiskerRight_pairAlgToSqZero_comp_twist :
    Functor.whiskerRight (pairAlgScaleTwist hker hτ g hg ρ f hf ht) N ≫
        (twistFunctor g).whiskerLeft
          (Functor.whiskerRight (pairAlgToSqZero hker hτ ρ) (CommAlgCat.restrictScalars f ⋙ N) ≫
            (toHodgePair p R ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ)).whiskerLeft
              (Functor.whiskerRight f.hodgePairRestrictScalarsSqZeroExtIso.inv N)) =
      (Functor.whiskerRight (pairAlgToSqZero hker hτ ρ) (CommAlgCat.restrictScalars f ⋙ N) ≫
          (toHodgePair p R ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ)).whiskerLeft
            (Functor.whiskerRight f.hodgePairRestrictScalarsSqZeroExtIso.inv N)) ≫
        Functor.whiskerRight
          (toHodgePairScaleTwist ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ) f g
            (awayNatCastMap_comp_fontaineThickeningProj_comp g ρ f hf) t)
          (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N) :=
  NatTrans.ext <| funext fun P ↦ (N.map_comp_map_comp_map_eq
    ((pairAlgScaleTwist_app_comp_pairAlgToSqZero_app hker hτ g hg ρ f hf ht P).trans
      (Category.assoc _ _ _))).trans (Category.assoc _ _ _).symm

variable
  [HasExt.{t₁} (TauCeti.CommAlgCat.HodgePair.{u} E ⥤ AddCommGrpCat.{u})]
  [HasExt.{t₂} (TauCeti.CommAlgCat.HodgePair.{u} k ⥤ AddCommGrpCat.{u})]
  [HasExt.{t₃} (PadicTest p R ⥤ AddCommGrpCat.{u})]
  [HasExt.{t₄} (HodgeTatePair p R ⥤ AddCommGrpCat.{u})]

include hg ht in
/-- **The weight of the Hodge–Tate map under twists.** Let `g(ξτ) ≡ a·ξτ` modulo `(ker θ_R)²`, let
`g` fix the image of `E` in `B_R`, and let `t : k` have `θ_R(a)·θ(ρ(t)) = 1`. Let `x` be a Hodge
class of a functor `N` on `E`-algebras, and `ζ` a class on `p`-adic tests whose restriction to pairs
is the value of the Hodge–Tate map `λ_h` at the base change of `x` to `k`. Then the pull-back of `ζ`
along the twist by `g` has the same restriction to pairs as `t ^ h • ζ`. -/
theorem restrictToPairs_twist_eq_smul (h q n : ℕ) (x : N.HodgeCohomology.{t₁} q)
    (ζ : ExtWithAction.{t₃} (genericAction ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ))
      (genericAlgFunctor ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ) ⋙
        CommAlgCat.restrictScalars f ⋙ N) n)
    (hζ : hodgeTateMap.{t₂, t₄} ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ)
        (pairAlgToSqZero hker hτ ρ) (CommAlgCat.restrictScalars f ⋙ N) h q
        (ExtWithAction.toExt _ (N.hodgeCohomologyBaseChange.{t₁, t₂} f q x)) =
      restrictToPairs.{t₃, t₄} hker hτ ρ (CommAlgCat.restrictScalars f ⋙ N) n
        (ExtWithAction.toExt _ ζ)) :
    restrictToPairs.{t₃, t₄} hker hτ ρ (CommAlgCat.restrictScalars f ⋙ N) n
        (Functor.extComparison (PadicTest.twistFunctor g)
          (PadicTest.twistGenericAddCommGrpIso g).hom
          (Functor.whiskerRight (twistGenericAlgFunctorIso
            ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ) f g
            (awayNatCastMap_comp_fontaineThickeningProj_comp g ρ f hf)).inv N) n
          (ExtWithAction.toExt _ ζ)) =
      restrictToPairs.{t₃, t₄} hker hτ ρ (CommAlgCat.restrictScalars f ⋙ N) n
        (ExtWithAction.toExt _ (t ^ h • ζ)) := by
  set ψ := (fontaineThickeningProj R p 2 two_ne_zero).comp ρ
  have hsκ := scaleModule_comp_totalExtClass.{t₄}
    (genericScalar ψ t) (genericRingMap_genericScalar ψ t)
  have hmκ := commute_totalExtClass_exteriorScalarEnd.{t₄}
    (genericScalar ψ t) (genericRingMap_genericScalar ψ t)
  have hκ := totalExtComparison_twistFunctor_contractionPow.{u, t₄} (p := p) g h
  rw [contractionPow_def] at hκ
  rw [FunctorCocycle.totalExtClass_def] at hsκ hmκ hκ
  rw [hodgeTateMap_def, Functor.toExt_hodgeCohomologyBaseChange,
    Functor.weightedExtComparison_extComparison, restrictToPairs_eq_totalExtComparison] at hζ
  have key := Functor.totalExtComparison_twist_eq_comp_pow_of_weightedExtComparison_eq
    (toHodgePair p R ψ ⋙ f.hodgePairRestrictScalars) _ (contractionCocycle p R).extClass
    (exteriorProj p R) _ (forgetTest p R) (𝟙 _) _ (PadicTest.twistFunctor g)
    (PadicTest.twistGenericAddCommGrpIso g).hom
    (Functor.whiskerRight (twistGenericAlgFunctorIso ψ f g
      (awayNatCastMap_comp_fontaineThickeningProj_comp g ρ f hf)).inv N)
    (twistFunctor g) (twistGenericAddCommGrpIso g).hom
    (Functor.whiskerRight (pairAlgScaleTwist hker hτ g hg ρ f hf ht) N)
    (twistForgetTestIso g).inv
    ?_ (whiskerRight_pairAlgToGeneric_app_comp_twist hker hτ g hg ρ f hf ht N)
    (toHodgePairScaleTwist ψ f g
      (awayNatCastMap_comp_fontaineThickeningProj_comp g ρ f hf) t)
    (twistExteriorAlgIso g).inv (m_G := (genericAction ψ t).asHom)
    (whiskerRight_toHodgePairScaleTwist_comp_toHodgePairExteriorHom ψ f g _ t)
    (whiskerRight_pairAlgToSqZero_comp_twist hker hτ g hg ρ f hf ht N) hκ hsκ hmκ
    (scaleModule_comp_exteriorProj _ _) (exteriorScalarEnd_comp_exteriorProj _ _) ?_ hζ
  · rw [restrictToPairs_eq_totalExtComparison, restrictToPairs_eq_totalExtComparison]
    refine (congrArg _ (Functor.totalExtComparison_of _ _ _ _).symm).trans (key.trans ?_)
    refine congrArg _ ?_
    rw [ExtWithAction.toExt_smul, TotalExt.mk₀_pow, _root_.map_pow]
    exact TotalExt.comp_of_of _ _ (add_zero n)
  · intro P
    refine AddCommGrpCat.ext fun (y : P.GenericRing) ↦ ?_
    refine (twistGenericAddCommGrpIso_hom_app_apply g P _).trans ?_
    refine Eq.trans ?_ (PadicTest.twistGenericAddCommGrpIso_hom_app_apply g P.test y).symm
    exact ConcreteCategory.congr_hom ((congrArg (PadicTest.genericAddCommGrp p R).map
      (twistForgetTestIso_inv_app g P)).trans (CategoryTheory.Functor.map_id _ _)) y
  · refine NatTrans.ext <| funext fun P ↦ AddCommGrpCat.ext fun (y : P.GenericRing) ↦ ?_
    refine (genericAction_app_apply P.test ψ t y).trans ?_
    exact (congrArg (· * y) (genericScalar_def ψ t P)).symm.trans
      (genericScalarEnd_app_apply _ _ P y).symm

end TauCeti.PadicTest.HodgeTatePair
