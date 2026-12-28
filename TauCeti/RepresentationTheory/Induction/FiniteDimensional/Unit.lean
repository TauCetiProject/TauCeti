/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
public import TauCeti.RepresentationTheory.Induction.Restriction

-- The comparison proof needs the unexported definition of `indFDRepForgetIso` as `Rep.mkIso`.
import all TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic

/-!
# The unit map into an induced representation

For a finite-index subgroup `S` of a group `G`, every finite-dimensional representation `A` of
`S` maps naturally into the restriction of `Ind_S^G A`.  On Mathlib's induced carrier this is the
map `a ↦ ⟦1 ⊗ a⟧`.  Transporting this generator along `TauCeti.indFDRepForgetEquiv` to the small
carrier of `TauCeti.indFDRep` allows the scalar field and the group to lie in separate universes.

The map is natural in `A` and injective.  Injectivity is the representation-theoretic statement
that the identity coset supplies a distinguished copy of `A` inside the restriction of its induced
representation.  It is used in Clifford theory to show that induction preserves the property of
lying over a constituent.

## Main definitions

* `FDRep.indFDRepUnit`: the canonical map `A ⟶ Res_S (Ind_S^G A)`.

## Main statements

* `FDRep.indFDRepUnit_apply`: the map on the induced-representation model.
* `FDRep.indFDRepUnit_naturality`: the unit commutes with induction of intertwiners.
* `FDRep.indFDRepUnit_injective`: the unit map is injective.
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

/-- The unit of induction--restriction on finite-dimensional representations, sending `a` to
the generator `⟦1 ⊗ a⟧` transported to the small carrier of `indFDRep`. -/
noncomputable def indFDRepUnit (A : FDRep k S) : A ⟶ Subgroup.resFDRep S (indFDRep A) := by
  let A' := (forget₂ (FDRep k S) (Rep k S)).obj A
  let η : A'.ρ.IntertwiningMap ((Rep.ind S.subtype A').ρ.comp S.subtype) :=
    ⟨Representation.IndV.mk S.subtype A'.ρ 1, fun s ↦
      LinearMap.ext fun a ↦ (Representation.ind_apply_map_mk_one S.subtype A'.ρ s a).symm⟩
  exact forget₂HomLinearEquiv _ _ <| Rep.ofHom
    (((indFDRepForgetEquiv A).symm.toIntertwiningMap.res S.subtype).comp η)

/-- On Mathlib's induced carrier, `indFDRepUnit` is the generator map `a ↦ ⟦1 ⊗ a⟧`. -/
theorem indFDRepUnit_apply (A : FDRep k S) (a : A) :
    indFDRepForgetEquiv A (indFDRepUnit A a) =
      Representation.IndV.mk S.subtype
        ((forget₂ (FDRep k S) (Rep k S)).obj A).ρ 1 a := by
  let e := indFDRepForgetEquiv A
  let x := Representation.IndV.mk S.subtype ((forget₂ (FDRep k S) (Rep k S)).obj A).ρ 1 a
  -- `forget₂HomLinearEquiv` and `Rep.ofHom` retain the underlying function. Expose the
  -- restricted intertwiner to evaluate it with `coe_res`.
  change e (e.symm.toIntertwiningMap.res S.subtype x) = x
  rw [Representation.IntertwiningMap.coe_res, Representation.Equiv.coe_toIntertwiningMap,
    Representation.Equiv.apply_symm_apply]

/-- **Naturality of the unit**: for an intertwiner `f : A ⟶ B`, following `indFDRepUnit A` by the
restriction of `indFDRepMap f` is the same as following `f` by `indFDRepUnit B`. -/
theorem indFDRepUnit_naturality {A B : FDRep k S} (f : A ⟶ B) :
    indFDRepUnit A ≫ (Action.res (FGModuleCat k) S.subtype).map (indFDRepMap f) =
      f ≫ indFDRepUnit B := by
  refine ConcreteCategory.hom_ext _ _ fun a ↦ ?_
  -- Restriction and forgetting preserve the underlying function. The unit lands in
  -- `S.resFDRep (indFDRep A)`, whose carrier matches the forgotten `G`-representation
  -- in the induced-map formula only at the default transparency of `erw`.
  change ((forget₂ (FDRep k G) (Rep k G)).map (indFDRepMap f)).hom (indFDRepUnit A a) =
    indFDRepUnit B (f a)
  apply EquivLike.injective (indFDRepForgetEquiv B)
  erw [forget₂_map_indFDRepMap_apply f (indFDRepUnit A a), Representation.Equiv.apply_symm_apply,
    indFDRepUnit_apply A a, indFDRepUnit_apply B (f a)]
  exact Rep.indMap_hom_mk S.subtype ((forget₂ (FDRep k S) (Rep k S)).map f) 1 a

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
  -- The comparison iso bundles `indFDRepForgetEquiv`, and restriction keeps its inverse's
  -- underlying function, so the last step cancels the two maps in `Rep k G`.
  apply EquivLike.injective (indFDRepForgetEquiv A)
  calc
    _ = Representation.IndV.mk S.subtype A'.ρ 1 a := indFDRepUnit_apply A a
    _ = ((Rep.indResAdjunction.{u} k S.subtype).unit.app A').hom a :=
      (TauCeti.Rep.indResAdjunction_unit_app_hom_apply.{u, u, u, u} S.subtype A' a).symm
    _ = _ := (Rep.hom_inv_apply _ _ (indFDRepForgetIso A) _).symm

end FDRep
