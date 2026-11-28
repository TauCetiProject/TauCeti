/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Covering.BalancedProduct.RightTranslation
public import TauCeti.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Induction of group actions is left adjoint to restriction

Let `K` be a subgroup of a group `G`. For a `K`-set `Z`, the balanced product
`G ×_K Z = TauCeti.BalancedProduct K K.RightTranslation Z`, the quotient of `G × Z` by
`(g, z) ∼ (g h, h⁻¹ • z)`, is a `G`-set with `G` acting on the left factor,
`k • [g, z] = [k g, z]` (`TauCeti.BalancedProduct.smul_mk_toRightTranslation`).

This file makes induction a functor `Action (Type u) K ⥤ Action (Type u) G`
(`TauCeti.BalancedProduct.inductionFunctor`), left adjoint to Mathlib's restriction
`Action.res (Type u) K.subtype` (`TauCeti.BalancedProduct.inductionAdjunction`). The
hom-equivalence (`TauCeti.BalancedProduct.inductionHomEquiv`) sends a map of `G`-sets `f` out of
`G ×_K Z` to its restriction `z ↦ f [1, z]`, and a map of `K`-sets `ι` to `[g, z] ↦ g • ι z`. It is
the universal property of the balanced product, `TauCeti.BalancedProduct.liftEquivRightTranslation`,
read through the identifications of maps of `G`-sets and of maps into a restriction with
equivariant maps (`Action.homEquivMulActionHom`, `Action.resHomEquiv`). Mathlib's
`CategoryTheory.Adjunction.leftAdjointOfEquiv` and `CategoryTheory.Adjunction.adjunctionOfEquivLeft`
assemble the functor and the adjunction from it.

The unit is the inclusion `z ↦ [1, z]` (`TauCeti.BalancedProduct.inductionAdjunction_unit_app_hom`)
and the counit is the action map `[g, y] ↦ g • y`
(`TauCeti.BalancedProduct.inductionAdjunction_counit_app_hom_mk`). That restriction has some left
adjoint is already Mathlib's, by left Kan extension; the content here is that the balanced product
is that left adjoint.

## Main definitions

* `TauCeti.BalancedProduct.induced`: the induced `G`-set `G ×_K Z` of a `K`-set `Z`.
* `TauCeti.BalancedProduct.inductionHomEquiv`: the hom-equivalence of the adjunction.
* `TauCeti.BalancedProduct.inductionFunctor`: induction, as a functor.
* `TauCeti.BalancedProduct.inductionAdjunction`: **induction is left adjoint to restriction.**

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972,
  Section II.2 (twisted products `G ×_K A`).
-/

public section

universe u

open CategoryTheory

namespace TauCeti

namespace BalancedProduct

variable {G : Type u} [Group G] (K : Subgroup G)

/-! ### The induced `G`-set -/

/-- The **induced `G`-set** `G ×_K Z` of a `K`-set `Z`: the balanced product
`TauCeti.BalancedProduct K K.RightTranslation Z` with `G` acting on the left factor. -/
-- Exposed so that the points of `induced K Z` are the classes `[g, z]` by definition: the
-- statements of `induced_ρ_mk` and of the apply lemmas below need it.
@[expose]
def induced (Z : Action (Type u) K) : Action (Type u) G :=
  Action.ofMulAction G (BalancedProduct K K.RightTranslation Z.V)

/-- `k` acts on the class `[g, z]` of the induced `G`-set as `[k g, z]`. -/
@[simp]
theorem induced_ρ_mk (Z : Action (Type u) K) (k g : G) (z : Z.V) :
    (induced K Z).ρ k (mk K (K.toRightTranslation g) z) = mk K (K.toRightTranslation (k * g)) z :=
  (rfl)

/-! ### The hom-equivalence -/

variable {K}

/-- **The hom-equivalence of induction and restriction**: maps of `G`-sets out of `G ×_K Z` are
maps of `K`-sets into the restriction of `Y`, by restriction along `z ↦ [1, z]`, with inverse
`ι ↦ ([g, z] ↦ g • ι z)`. It is `TauCeti.BalancedProduct.liftEquivRightTranslation` read through
`Action.homEquivMulActionHom` and `Action.resHomEquiv`. -/
def inductionHomEquiv (Z : Action (Type u) K) (Y : Action (Type u) G) :
    (induced K Z ⟶ Y) ≃ (Z ⟶ (Action.res (Type u) K.subtype).obj Y) :=
  Action.homEquivMulActionHom.trans
    ((liftEquivRightTranslation K Z.V Y.V).symm.trans (Action.resHomEquiv (ψ := K.subtype)).symm)

variable {Z : Action (Type u) K} {Y : Action (Type u) G}

/-- The hom-equivalence restricts a map of `G`-sets along `z ↦ [1, z]`. -/
@[simp]
theorem inductionHomEquiv_apply_hom (f : induced K Z ⟶ Y) (z : Z.V) :
    (inductionHomEquiv Z Y f).hom z = f.hom (mk K (K.toRightTranslation 1) z) := by
  -- The chain of equivalences evaluates by definition, except for `liftEquivRightTranslation`,
  -- whose inverse evaluates by `liftEquivRightTranslation_symm_apply_apply`. It is applied as a
  -- term: `⇑K.subtype` and `Subtype.val` agree only up to unfolding, which blocks `rw`.
  exact liftEquivRightTranslation_symm_apply_apply (f := f.toMulActionHom) z

/-- The inverse hom-equivalence sends a map of `K`-sets `ι` to `[g, z] ↦ g • ι z`. -/
@[simp]
theorem inductionHomEquiv_symm_apply_hom_mk (ι : Z ⟶ (Action.res (Type u) K.subtype).obj Y)
    (g : G) (z : Z.V) :
    ((inductionHomEquiv Z Y).symm ι).hom (mk K (K.toRightTranslation g) z) = Y.ρ g (ι.hom z) := by
  -- As in `inductionHomEquiv_apply_hom`, through `liftEquivRightTranslation_apply_apply` and
  -- `liftRightTranslation_mk`, applied as terms.
  exact (liftEquivRightTranslation_apply_apply (ι := Action.resHomEquiv ι) _).trans
    (liftRightTranslation_mk (Action.resHomEquiv ι) g z)

/-- The hom-equivalence is natural in the `G`-set. -/
theorem inductionHomEquiv_naturality {Y' : Action (Type u) G} (g : Y ⟶ Y')
    (h : induced K Z ⟶ Y) :
    inductionHomEquiv Z Y' (h ≫ g) =
      inductionHomEquiv Z Y h ≫ (Action.res (Type u) K.subtype).map g :=
  Action.hom_ext _ _ (ConcreteCategory.hom_ext _ _ fun z ↦ by
    rw [inductionHomEquiv_apply_hom, Action.comp_hom]
    -- Both sides are `g (h [1, z])`, composites of maps of types evaluating by definition.
    exact (congrArg (fun y ↦ g.hom y) (inductionHomEquiv_apply_hom h z)).symm)

/-! ### The functor and the adjunction -/

variable (K) in
/-- **Induction of group actions**, as a functor from `K`-sets to `G`-sets: a `K`-set `Z` goes to
`G ×_K Z`, and a map of `K`-sets `φ` to `[g, z] ↦ [g, φ z]`. -/
-- Exposed so that the values of the functor are the induced `G`-sets by definition: the
-- statements of `inductionFunctor_obj` and the lemmas after it need it.
@[expose] def inductionFunctor : Action (Type u) K ⥤ Action (Type u) G :=
  Adjunction.leftAdjointOfEquiv (fun Z Y ↦ inductionHomEquiv Z Y)
    fun _ _ _ g h ↦ inductionHomEquiv_naturality g h

@[simp]
theorem inductionFunctor_obj (Z : Action (Type u) K) :
    (inductionFunctor K).obj Z = induced K Z :=
  (rfl)

/-- Induction sends a map of `K`-sets `φ` to `[g, z] ↦ [g, φ z]`. -/
@[simp]
theorem inductionFunctor_map_hom_mk {Z' : Action (Type u) K} (φ : Z ⟶ Z') (g : G) (z : Z.V) :
    ((inductionFunctor K).map φ).hom (mk K (K.toRightTranslation g) z) =
      mk K (K.toRightTranslation g) (φ.hom z) := by
  refine (inductionHomEquiv_symm_apply_hom_mk _ g z).trans ?_
  -- The restriction of `φ` followed by the unit sends `z` to `[1, φ z]`
  -- (`inductionHomEquiv_apply_hom`), on which `g` acts as `[g * 1, φ z]` (`induced_ρ_mk`).
  have h1 : (φ ≫ inductionHomEquiv Z' (induced K Z') (𝟙 _)).hom z =
      mk K (K.toRightTranslation 1) (φ.hom z) := by
    rw [Action.comp_hom]
    exact inductionHomEquiv_apply_hom (𝟙 _) (φ.hom z)
  refine (congrArg (fun y ↦ (induced K Z').ρ g y) h1).trans ?_
  rw [induced_ρ_mk, mul_one]

variable (K) in
/-- **Induction is left adjoint to restriction**: the balanced product functor is left adjoint to
Mathlib's restriction `Action.res (Type u) K.subtype`, with hom-equivalence
`TauCeti.BalancedProduct.inductionHomEquiv`. -/
def inductionAdjunction : inductionFunctor K ⊣ Action.res (Type u) K.subtype :=
  Adjunction.adjunctionOfEquivLeft _ _

@[simp]
theorem inductionAdjunction_homEquiv (Z : Action (Type u) K) (Y : Action (Type u) G) :
    (inductionAdjunction K).homEquiv Z Y = inductionHomEquiv Z Y :=
  congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) _) _

/-- The unit of the adjunction is the inclusion `z ↦ [1, z]`. Not `@[simp]`: `simp` first unfolds
the unit through Mathlib's `Adjunction.adjunctionOfEquivLeft` lemmas. -/
theorem inductionAdjunction_unit_app_hom (Z : Action (Type u) K) (z : Z.V) :
    ((inductionAdjunction K).unit.app Z).hom z = mk K (K.toRightTranslation 1) z :=
  inductionHomEquiv_apply_hom (𝟙 _) z

/-- The counit of the adjunction is the action map `[g, y] ↦ g • y`. Not `@[simp]`, for the same
reason as `inductionAdjunction_unit_app_hom`. -/
theorem inductionAdjunction_counit_app_hom_mk (Y : Action (Type u) G) (g : G) (y : Y.V) :
    ((inductionAdjunction K).counit.app Y).hom (mk K (K.toRightTranslation g) y) = g • y :=
  -- `g • y` is `Y.ρ g y` by definition of `Action.instMulActionV`.
  inductionHomEquiv_symm_apply_hom_mk (𝟙 _) g y

end BalancedProduct

end TauCeti
