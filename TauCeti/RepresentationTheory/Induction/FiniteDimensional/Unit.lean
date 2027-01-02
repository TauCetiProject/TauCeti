/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction

/-!
# The unit map into an induced representation

For a finite-index subgroup `S` of a group `G`, every finite-dimensional representation `A` of
`S` maps naturally into the restriction of `Ind_S^G A`.  This map is the image of the identity
under `FDRep.indResFDRepHomEquiv`.  On Mathlib's induced carrier it sends `a` to `⟦1 ⊗ a⟧`,
even when the scalar field and the group lie in different universes.

The map is natural in `A` and injective.  Injectivity is the representation-theoretic statement
that the identity coset supplies a distinguished copy of `A` inside the restriction of its induced
representation.  It is used in Clifford theory to show that induction preserves the property of
lying over a constituent.

## Main definitions

* `FDRep.indFDRepUnit`: the canonical map `A ⟶ Res_S (Ind_S^G A)`.
* `FDRep.indFDRepUnitLinearMap`: its underlying linear map `A →ₗ[k] Ind_S^G A`.

## Main statements

* `FDRep.indFDRepUnit_apply`: the map on the induced-representation model.
* `FDRep.indResFDRepHomEquiv_eq_indFDRepUnit_comp`: the adjoint of a map out of `indFDRep A`
  is the unit followed by the restriction of that map.
* `FDRep.indFDRepUnit_naturality`: the unit commutes with induction of intertwiners.
* `FDRep.indFDRepUnit_injective`: the unit map is injective.
* `FDRep.indFDRepForgetEquiv_indFDRepUnitLinearMap`: the values of the linear map, on the
  induced-representation model.
* `FDRep.indFDRepMap_indFDRepUnitLinearMap`: naturality of the unit, on vectors.
* `FDRep.indFDRep_hom_ext`: maps out of an induced representation that agree after the unit are
  equal.
* `FDRep.indFDRep_ρ_indFDRepUnitLinearMap`: the unit is equivariant, on vectors.
* `FDRep.forget₂_map_indFDRepUnit`: when the field and group share a universe, forgetting
  finite-dimensionality gives Mathlib's adjunction unit followed by the small-carrier comparison.
-/

public section

open CategoryTheory

universe u v

namespace FDRep

open TauCeti

section

variable {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G} [S.FiniteIndex]

/-- The unit of induction--restriction on finite-dimensional representations is the adjoint
of the identity on the induced object. -/
noncomputable def indFDRepUnit (A : FDRep k S) : A ⟶ Subgroup.resFDRep S (indFDRep A) :=
  indResFDRepHomEquiv A (indFDRep A) (𝟙 _)

/-- Frobenius reciprocity sends a map out of `indFDRep A` to its restriction precomposed
with the unit. -/
theorem indResFDRepHomEquiv_eq_indFDRepUnit_comp (A : FDRep k S) (B : FDRep k G)
    (f : indFDRep A ⟶ B) :
    indResFDRepHomEquiv A B f =
      indFDRepUnit A ≫ (Action.res (FGModuleCat k) S.subtype).map f := by
  simp only [indFDRepUnit, indResFDRepHomEquiv_apply, Category.comp_id]
  exact indResFDRepAdjunction.homEquiv_naturality_right _ f

/-- On Mathlib's induced carrier, `indFDRepUnit` is the generator map `a ↦ ⟦1 ⊗ a⟧`. -/
@[simp↓]
theorem indFDRepUnit_apply (A : FDRep k S) (a : A) :
    indFDRepForgetEquiv A (indFDRepUnit A a) =
      Representation.IndV.mk S.subtype
        ((forget₂ (FDRep k S) (Rep k S)).obj A).ρ 1 a := by
  -- The target of the unit and the source of the comparison present the same carrier
  -- through restriction and forgetting respectively, so the rewrites need `erw`.
  erw [indFDRepUnit, indResFDRepHomEquiv_apply_apply, CategoryTheory.id_apply,
    Representation.Equiv.apply_symm_apply]

/-- **Naturality of the unit**: for an intertwiner `f : A ⟶ B`, following `indFDRepUnit A` by the
restriction of `indFDRepMap f` is the same as following `f` by `indFDRepUnit B`. -/
theorem indFDRepUnit_naturality {A B : FDRep k S} (f : A ⟶ B) :
    indFDRepUnit A ≫ (Action.res (FGModuleCat k) S.subtype).map (indFDRepMap f) =
      f ≫ indFDRepUnit B := by
  have hmap : indFDRepFunctor.map f ≫ eqToHom (indFDRepFunctor_obj B) =
      eqToHom (indFDRepFunctor_obj A) ≫ indFDRepMap f := by
    simp [indFDRepFunctor_map]
  rw [← indResFDRepHomEquiv_eq_indFDRepUnit_comp, indFDRepUnit]
  simp only [indResFDRepHomEquiv_apply, Category.comp_id, Adjunction.homEquiv_apply,
    ← hmap, Functor.map_comp]
  exact indResFDRepAdjunction.unit_naturality_assoc f _

/-- The linear map underlying the unit, with values in the induced representation instead of its
restriction. The two have the same underlying space. -/
noncomputable def indFDRepUnitLinearMap (A : FDRep k S) : A →ₗ[k] indFDRep A :=
  (indFDRepUnit A).hom.hom.hom

/-- The linear map agrees with the unit `FDRep.indFDRepUnit`. -/
theorem indFDRepUnitLinearMap_apply (A : FDRep k S) (v : A) :
    indFDRepUnitLinearMap A v = indFDRepUnit A v := (rfl)

/-- On Mathlib's induced carrier, `indFDRepUnitLinearMap` is the generator map `v ↦ ⟦1 ⊗ v⟧`. -/
@[simp]
theorem indFDRepForgetEquiv_indFDRepUnitLinearMap (A : FDRep k S) (v : A) :
    indFDRepForgetEquiv A (indFDRepUnitLinearMap A v) = Representation.IndV.mk S.subtype A.ρ 1 v :=
  (congrArg (indFDRepForgetEquiv A) (indFDRepUnitLinearMap_apply A v)).trans
    (indFDRepUnit_apply A v)

/-- Naturality of the unit, on vectors. -/
@[simp]
theorem indFDRepMap_indFDRepUnitLinearMap {A B : FDRep k S} (f : A ⟶ B) (v : A) :
    (indFDRepMap f).hom.hom.hom (indFDRepUnitLinearMap A v) =
      indFDRepUnitLinearMap B (f.hom.hom.hom v) :=
  congrArg (fun h ↦ h.hom.hom.hom v) (indFDRepUnit_naturality f)

/-- The unit is equivariant for the subgroup, on vectors. -/
@[simp]
theorem indFDRep_ρ_indFDRepUnitLinearMap (A : FDRep k S) (g : S) (v : A) :
    (indFDRep A).ρ g (indFDRepUnitLinearMap A v) =
      indFDRepUnitLinearMap A (A.ρ g v) :=
  (LinearMap.congr_fun (hom_hom_hom_comm (indFDRepUnit A) g) v).symm

/-- Maps out of an induced representation are equal if they agree on the image of the unit. -/
theorem indFDRep_hom_ext {A : FDRep k S} {B : FDRep k G} {f f' : indFDRep A ⟶ B}
    (h : ∀ v, f.hom.hom.hom (indFDRepUnitLinearMap A v) =
      f'.hom.hom.hom (indFDRepUnitLinearMap A v)) : f = f' := by
  apply (indResFDRepHomEquiv A B).injective
  rw [indResFDRepHomEquiv_eq_indFDRepUnit_comp, indResFDRepHomEquiv_eq_indFDRepUnit_comp]
  ext v
  exact h v

/-- The unit map from a representation to the restriction of its induction is injective. -/
theorem indFDRepUnit_injective (A : FDRep k S) : Function.Injective (indFDRepUnit A) := by
  intro a b hab
  have h := congrArg (indFDRepForgetEquiv A) hab
  rw [indFDRepUnit_apply, indFDRepUnit_apply] at h
  exact Representation.IndV.mk_injective S.subtype_injective
    ((forget₂ (FDRep k S) (Rep k S)).obj A).ρ 1 h

end

/-- When the field and group share a universe, forgetting finite-dimensionality takes
`indFDRepUnit` to Mathlib's adjunction unit followed by the restricted small-carrier comparison. -/
theorem forget₂_map_indFDRepUnit {k G : Type u} [Field k] [Group G] {S : Subgroup G}
    [S.FiniteIndex] (A : FDRep k S) :
    (forget₂ (FDRep k S) (Rep k S)).map (indFDRepUnit A) =
      (Rep.indResAdjunction.{u} k S.subtype).unit.app ((forget₂ (FDRep k S) (Rep k S)).obj A) ≫
        (Rep.resFunctor S.subtype).map (indFDRepForgetIso A).inv := by
  let A' := (forget₂ (FDRep k S) (Rep k S)).obj A
  refine ConcreteCategory.hom_ext _ _ fun a ↦ ?_
  -- Restriction leaves the underlying function of the inverse comparison unchanged.
  apply EquivLike.injective (indFDRepForgetEquiv A)
  calc
    _ = Representation.IndV.mk S.subtype A'.ρ 1 a := indFDRepUnit_apply A a
    _ = ((Rep.indResAdjunction.{u} k S.subtype).unit.app A').hom a :=
      (TauCeti.Rep.indResAdjunction_unit_app_hom_apply.{u, u, u, u} S.subtype A' a).symm
    _ = _ := (Rep.hom_inv_apply _ _ (indFDRepForgetIso A) _).symm.trans
      (indFDRepForgetIso_hom_hom_apply A _)

end FDRep
