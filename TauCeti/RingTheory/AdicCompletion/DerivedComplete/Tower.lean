/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.ConeToConst
public import TauCeti.Algebra.Category.ModuleCat.Tower.Ihom
public import TauCeti.Algebra.Module.LocalizedModule.Directed
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Localization

/-!
# Derived completion at a multiplicative subset as a derived limit of derived completions

Let `A` be a commutative ring and `T₀, T₁, …` a sequence of multiplicative subsets of `A` such that
every element of `Tₙ` divides an element of `Tₙ₊₁`; equivalently, the saturations of the `Tₙ`
increase. For example, `Tₙ` can be the powers of `fₙ`, for a sequence `f₀ ∣ f₁ ∣ ⋯`. If `M` is an
object of `D(A)`, its derived completions at the `Tₙ` form a tower, as an object of the derived
category of towers of `A`-modules (`TauCeti.derivedCompletionTower`).

Let `S` be a multiplicative subset whose saturation is the union of the saturations of the `Tₙ`:
every element of a `Tₙ` divides an element of `S`, and every element of `S` divides an element of
some `Tₙ`. This file proves that there is a natural isomorphism of endofunctors of `D(A)`

`derivedCompletionAt S M ≅ Rlimₙ (derivedCompletionAt (Tₙ) M)`

(`TauCeti.derivedCompletionAtIsoDerivedLimitTower`), compatible with the units of the completions
and the projections of the limit. No hypothesis on `M` or `A` is needed.

For the proof, replace `M` by a K-injective complex `J` of injective modules. The derived completion
at `Tₙ` is the cone of evaluation at `1`, `Hom_A(Tₙ⁻¹A, J) ⟶ J`, and these cones form a tower
(`TauCeti.ModuleTower.coneToConst`). Since `S⁻¹A` is the colimit of the `Tₙ⁻¹A`
(`TauCeti.localizationDiagramCoconeIsColimit`), the termwise limit of the tower is the cone of
`Hom_A(S⁻¹A, J) ⟶ J`, which is the derived completion of `J` at `S`. It is also the derived limit,
because `lim¹` of the towers `Hom_A(Tₙ⁻¹A, Jⁱ)` vanishes for the injective modules `Jⁱ`
(`TauCeti.ModuleTower.subsingleton_limOne_ihomTower`).

## Main definitions

* `TauCeti.derivedCompletionTower T hT`: the tower of the derived completions at the `Tₙ`, as a
  functor from `D(A)` to the derived category of towers, with its levels identified by
  `TauCeti.derivedCompletionTowerEvalIso`.
* `TauCeti.toDerivedLimitCompletionTower T hT`: the natural map from `M` to the derived limit of its
  derived completions at the `Tₙ`.
* `TauCeti.derivedCompletionAtIsoDerivedLimitTower`: the derived completion at `S` is the derived
  limit of the derived completions at the `Tₙ`.

## Main results

* `TauCeti.derivedCompletionAtUnit_app_comp_derivedCompletionTowerEvalIso_hom_app_comp_transition`:
  the transitions of the tower are compatible with the units of the derived completions.
* `TauCeti.derivedCompletionAtUnit_app_comp_derivedLimitπNatTrans_app`: the projections of
  the limit are compatible with the units of the derived completions.
* `TauCeti.isIso_toDerivedLimitCompletionTower_app_iff`: `M` is derived complete at `S` if and only
  if it is the derived limit of its derived completions at the `Tₙ`.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Appendix B, Paragraph
  B.1, for the Habiro completion as a limit of completions along single elements.
* [Stacks Project, Section 15.93](https://stacks.math.columbia.edu/tag/091N), for derived
  completion.
-/

public section

noncomputable section

open CategoryTheory Limits DerivedCategory CochainComplex Opposite

universe w w' u

namespace TauCeti

open ModuleTower

variable {A : Type u} [CommRing A] (T : ℕ → Submonoid A)
  (hT : Monotone fun n ↦ (T n).saturation)

section Eval

/-- Evaluation at `1` on the tower `Hom_A(T₀⁻¹A, Y) ← Hom_A(T₁⁻¹A, Y) ← ⋯`, as a natural map to the
constant tower on `Y`. -/
def localizationTowerEval :
    ihomTower (localizationDiagram T hT) ⟶ (Functor.const ℕᵒᵖ : ModuleCat.{u} A ⥤ _) where
  app Y :=
    { app n := (localizationEval (T n.unop)).app Y
      naturality m n f := ModuleCat.hom_ext <| LinearMap.ext fun φ ↦
        -- The maps of the constant tower are identities, by definition.
        (congrArg ((localizationEval (T n.unop)).app Y)
          ((ihomTower_obj_map_apply (localizationDiagram T hT) Y f φ).trans
            (congrArg (· ≫ φ) (localizationDiagram_map T hT f.unop)))).trans
          (localizationEval_app_ofHom_comp _ φ) }
  naturality Y Z g := by
    refine NatTrans.ext (funext fun n ↦ ?_)
    exact (congrArg (· ≫ (localizationEval (T n.unop)).app Z)
      (ihomTower_map_app _ g n.unop)).trans ((localizationEval (T n.unop)).naturality g)

/-- In level `n`, `localizationTowerEval` is evaluation at `1` on `Hom_A(Tₙ⁻¹A, Y)`. -/
@[simp]
theorem localizationTowerEval_app_app (Y : ModuleCat.{u} A) (n : ℕ) :
    ((localizationTowerEval T hT).app Y).app (op n) = (localizationEval (T n)).app Y :=
  (rfl)

end Eval

section Limit

variable {S : Submonoid A} (hS : ∀ n, T n ≤ S.saturation.toSubmonoid)
  (h : ∀ s ∈ S, ∃ n, s ∈ (T n).saturation)

/-- Under `Hom_A(S⁻¹A, Y) ≅ limₙ Hom_A(Tₙ⁻¹A, Y)`, evaluation at `1` is the limit of the evaluations
at `1`. -/
private theorem localizationEval_app_comp_constLimIso_hom_app (Y : ModuleCat.{u} A) :
    (localizationEval S).app Y ≫ constLimIso.hom.app Y =
      (ihomIsoLim (localizationDiagramCoconeIsColimit T hT hS (Localization S) h)).hom.app Y ≫
        (limFunctor A).map ((localizationTowerEval T hT).app Y) := by
  let c := localizationDiagramCocone T hT hS (Localization S)
  have key : constToLim Y ∘ₗ ((localizationEval S).app Y).hom =
      limMap ((localizationTowerEval T hT).app Y) ∘ₗ ihomToLim c Y := by
    refine LinearMap.ext fun φ ↦ Subtype.ext (funext fun n ↦ ?_)
    -- The `n`-th coordinate of the right side is evaluation at `1` of the restriction of `φ` along
    -- the map of algebras `Tₙ⁻¹A → S⁻¹A`.
    have hφ : (ihomToLim c Y φ).val n =
        ModuleCat.ofHom (localizationLift (Localization S) (hS n)).toLinearMap ≫ φ :=
      (ihomToLim_apply_coe c Y φ n).trans
        (congrArg (· ≫ φ) (localizationDiagramCocone_ι_app T hT hS (Localization S) n))
    have hn : (limMap ((localizationTowerEval T hT).app Y) (ihomToLim c Y φ)).val n =
        ((localizationEval (T n)).app Y).hom ((ihomToLim c Y φ).val n) := by
      rw [coe_limMap_apply, productMap_apply]
      exact congrArg (fun g ↦ g.hom ((ihomToLim c Y φ).val n))
        (localizationTowerEval_app_app T hT Y n)
    exact (constToLim_apply_coe _ _ n).trans <|
      (localizationEval_app_ofHom_comp (localizationLift (Localization S) (hS n)) φ).symm.trans <|
        (congrArg ((localizationEval (T n)).app Y) hφ).symm.trans hn.symm
  rw [constLimIso_hom_app, ihomIsoLim_hom_app]
  -- By `ModuleCat.hom_comp`, the linear maps underlying the two sides are those of `key`.
  exact ModuleCat.hom_ext key

end Limit

section Derived

variable [HasDerivedCategory.{w} (ModuleTower.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]

/-- The tower of the derived completions of an object of `D(A)` at the multiplicative subsets `Tₙ`,
whose saturations increase with `n`. On a K-injective complex `J` it is the tower of the cones of
evaluation at `1`, `Hom_A(Tₙ⁻¹A, J) ⟶ J`; its levels are identified with the derived completions at
the `Tₙ` by `TauCeti.derivedCompletionTowerEvalIso`. -/
def derivedCompletionTower :
    DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleTower.{u} A) :=
  derivedConeToConst (localizationTowerEval T hT)

/-- The natural map from `M` to the derived limit of its derived completions at the `Tₙ`. -/
def toDerivedLimitCompletionTower :
    𝟭 (DerivedCategory (ModuleCat.{u} A)) ⟶ derivedCompletionTower T hT ⋙ derivedLimit A :=
  toDerivedLimitConeToConst (localizationTowerEval T hT)

/-- The `n`-th level of the tower of derived completions is the derived completion at `Tₙ`. -/
def derivedCompletionTowerEvalIso (n : ℕ) : derivedCompletionAt (T n) ≅
    derivedCompletionTower T hT ⋙
      ((evaluation ℕᵒᵖ (ModuleCat.{u} A)).obj (op n)).mapDerivedCategory :=
  derivedCompletionAtIsoOfMappingCone (T n)
    (toDerivedLimitCompletionTower T hT ≫ Functor.whiskerLeft _ (derivedLimitπNatTrans A n))
    -- The `n`-th level of `ihomTower` is `ihom (Tₙ⁻¹A)` by definition, on objects and on maps
    -- (`ihomTower_obj_obj`, `ihomTower_map_app`), so that the identities are an isomorphism of
    -- functors. It identifies `localizationTowerEval` with evaluation at `1`, by
    -- `localizationTowerEval_app_app`.
    fun J _ _ ↦ exists_Q_obj_mappingCone_iso_eval _ (localizationEvalComplex_f (T n) J)
      (NatIso.ofComponents fun _ ↦ Iso.refl _) fun Y ↦
        (localizationTowerEval_app_app T hT Y n).trans (Category.id_comp _).symm

/-- The unit of the derived completion at `Tₙ` is the map from `M` to the derived limit of its
derived completions, followed by the projection to the `n`-th level. -/
@[reassoc]
theorem derivedCompletionAtUnit_app_comp_derivedCompletionTowerEvalIso_hom_app (n : ℕ)
    (M : DerivedCategory (ModuleCat.{u} A)) :
    (derivedCompletionAtUnit (T n)).app M ≫ (derivedCompletionTowerEvalIso T hT n).hom.app M =
      (toDerivedLimitCompletionTower T hT).app M ≫ (derivedLimitπNatTrans A n).app _ :=
  derivedCompletionAtUnit_app_comp_derivedCompletionAtIsoOfMappingCone_hom_app ..

/-- The units of the derived completions at the `Tₙ` are compatible with the transitions of the
tower. By the universal property of the derived completion at `Tₙ₊₁`, this determines the
transitions. -/
@[reassoc]
theorem derivedCompletionAtUnit_app_comp_derivedCompletionTowerEvalIso_hom_app_comp_transition
    (n : ℕ) (M : DerivedCategory (ModuleCat.{u} A)) :
    (derivedCompletionAtUnit (T (n + 1))).app M ≫
      (derivedCompletionTowerEvalIso T hT (n + 1)).hom.app M ≫
        (NatTrans.mapDerivedCategory ((evaluation ℕᵒᵖ (ModuleCat.{u} A)).map
          (homOfLE (Nat.le_succ n)).op)).app ((derivedCompletionTower T hT).obj M) =
      (derivedCompletionAtUnit (T n)).app M ≫ (derivedCompletionTowerEvalIso T hT n).hom.app M := by
  rw [← Category.assoc, derivedCompletionAtUnit_app_comp_derivedCompletionTowerEvalIso_hom_app,
    derivedCompletionAtUnit_app_comp_derivedCompletionTowerEvalIso_hom_app, Category.assoc,
    derivedLimitπNatTrans_app_comp_transition]

variable (S : Submonoid A) (hS : ∀ n, T n ≤ S.saturation.toSubmonoid)
  (h : ∀ s ∈ S, ∃ n, s ∈ (T n).saturation)

/-- **Derived completion as a derived limit of derived completions.** Let `T₀, T₁, …` be
multiplicative subsets whose saturations increase. If every element of every `Tₙ` divides an element
of `S`, and every element of `S` divides an element of some `Tₙ`, then the derived completion of `M`
at `S` is the derived limit of the derived completions of `M` at the `Tₙ`, naturally in `M`. -/
def derivedCompletionAtIsoDerivedLimitTower :
    derivedCompletionAt S ≅ derivedCompletionTower T hT ⋙ derivedLimit A :=
  derivedCompletionAtIsoOfMappingCone S (toDerivedLimitCompletionTower T hT) fun J _ _ ↦
    exists_Q_obj_mappingCone_iso_derivedLimit _ (localizationEvalComplex_f S J)
      (fun i ↦ by
        have := Module.injective_module_of_injective_object A (J.X i)
        exact subsingleton_limOne_ihomTower _ _)
      (ihomIsoLim (localizationDiagramCoconeIsColimit T hT hS (Localization S) h))
      (localizationEval_app_comp_constLimIso_hom_app T hT hS h)

/-- Under `derivedCompletionAtIsoDerivedLimitTower`, the unit of the derived completion at `S` is
the natural map from `M` to the derived limit of its derived completions at the `Tₙ`. -/
@[reassoc (attr := simp)]
theorem derivedCompletionAtUnit_app_comp_derivedCompletionAtIsoDerivedLimitTower_hom_app
    (M : DerivedCategory (ModuleCat.{u} A)) :
    (derivedCompletionAtUnit S).app M ≫
        (derivedCompletionAtIsoDerivedLimitTower T hT S hS h).hom.app M =
      (toDerivedLimitCompletionTower T hT).app M :=
  derivedCompletionAtUnit_app_comp_derivedCompletionAtIsoOfMappingCone_hom_app ..

/-- The unit of the derived completion at `S`, followed by the projection from the derived limit to
the derived completion at `Tₙ`, is the unit of the derived completion at `Tₙ`. By the universal
property of the derived completion at `S`, this determines the projection. -/
@[reassoc]
theorem derivedCompletionAtUnit_app_comp_derivedLimitπNatTrans_app
    (M : DerivedCategory (ModuleCat.{u} A)) (n : ℕ) :
    (derivedCompletionAtUnit S).app M ≫
        (derivedCompletionAtIsoDerivedLimitTower T hT S hS h).hom.app M ≫
          (derivedLimitπNatTrans A n).app _ ≫ (derivedCompletionTowerEvalIso T hT n).inv.app M =
      (derivedCompletionAtUnit (T n)).app M := by
  rw [← Category.assoc,
    derivedCompletionAtUnit_app_comp_derivedCompletionAtIsoDerivedLimitTower_hom_app,
    ← Category.assoc, ← derivedCompletionAtUnit_app_comp_derivedCompletionTowerEvalIso_hom_app,
    Category.assoc, Iso.hom_inv_id_app]
  simp

include hS h in
/-- `M` is derived complete at `S` if and only if it is the derived limit of its derived completions
at the `Tₙ`. -/
theorem isIso_toDerivedLimitCompletionTower_app_iff (M : DerivedCategory (ModuleCat.{u} A)) :
    IsIso ((toDerivedLimitCompletionTower T hT).app M) ↔ derivedCompleteAt S M := by
  rw [← derivedCompletionAtUnit_app_comp_derivedCompletionAtIsoDerivedLimitTower_hom_app T hT S hS
    h M, isIso_comp_right_iff, isIso_derivedCompletionAtUnit_app_iff]

end Derived

end TauCeti
