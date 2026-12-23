/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive

/-!
# Functoriality of Tate–Shafarevich groups in the coefficients

Mathlib's `ContinuousCohomology.tateShafarevich L X n` is the joint kernel of the restriction maps
`Hⁿ(G_K, X) → Hⁿ(G_{L v}, X)` along a family of field extensions `L v` of `K`. A morphism
`f : X ⟶ Y` of Galois modules induces a map on cohomology which commutes with every one of these
restrictions, so it carries `tateShafarevich L X n` into `tateShafarevich L Y n`. This file records
that fact and bundles the resulting map of Tate–Shafarevich groups, which is functorial and
additive in `f`.

For the Galois module of geometric points of an abelian variety this is the push-forward on the
Tate–Shafarevich group along homomorphisms of abelian varieties, through which bounds on the
periods of Tate–Shafarevich groups move from one variety to an isogenous one.

## Main definitions

* `TauCeti.ContinuousCohomology.tateShafarevichMap`: the map of Tate–Shafarevich groups induced by
  a morphism of coefficients.

## Main results

* `TauCeti.ContinuousCohomology.coeffMap_mem_tateShafarevich`: coefficient maps preserve the
  Tate–Shafarevich group.
* `TauCeti.ContinuousCohomology.tateShafarevichMap_id`,
  `TauCeti.ContinuousCohomology.tateShafarevichMap_comp`,
  `TauCeti.ContinuousCohomology.tateShafarevichMap_add` and
  `TauCeti.ContinuousCohomology.tateShafarevichMap_zsmul`: functoriality and additivity.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, second edition (2006), Chapter I, §6.
-/

public section

open CategoryTheory

namespace TauCeti.ContinuousCohomology

open _root_.ContinuousCohomology

universe u v

variable {K : Type u} {V : Type v} [Field K] (L : V → Type u) [∀ v, Field (L v)]
  [∀ v, Algebra K (L v)] {X Y Z : TopRep ℤ (Field.absoluteGaloisGroup K)} (n : ℕ)

/-- The map on cohomology induced by a morphism of Galois modules carries the Tate–Shafarevich
group of the source into that of the target: it commutes with restriction to every `G_{L v}`. -/
theorem coeffMap_mem_tateShafarevich (f : X ⟶ Y) {x : continuousCohomology n X}
    (hx : x ∈ tateShafarevich L X n) :
    ((continuousCohomologyFunctor ℤ (Field.absoluteGaloisGroup K) n).map f).hom x ∈
      tateShafarevich L Y n := by
  rw [mem_tateShafarevich] at hx ⊢
  intro v
  have hsq := map_comp_coeffMap (Field.absoluteGaloisGroup.map (algebraMap K (L v)))
    (𝟙 _) (𝟙 _) f ((TopRep.resFunctor _).map f) (by rw [Category.comp_id, Category.id_comp]) n
  have h := congrArg (fun F ↦ F.hom x) hsq
  simp only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply, hx v] at h
  exact h.symm.trans (_root_.map_zero _)

/-- The map of Tate–Shafarevich groups induced by a morphism `f : X ⟶ Y` of Galois modules: the
restriction of the map on cohomology, which preserves Tate–Shafarevich groups by
`coeffMap_mem_tateShafarevich`. -/
noncomputable def tateShafarevichMap (f : X ⟶ Y) :
    tateShafarevich L X n →+ tateShafarevich L Y n where
  toFun x := ⟨((continuousCohomologyFunctor ℤ (Field.absoluteGaloisGroup K) n).map f).hom
      (x : continuousCohomology n X), coeffMap_mem_tateShafarevich L n f x.property⟩
  map_zero' := Subtype.ext (_root_.map_zero _)
  map_add' _ _ := Subtype.ext (_root_.map_add _ _ _)

/-- The map of Tate–Shafarevich groups is the map on cohomology. -/
@[simp]
theorem coe_tateShafarevichMap_apply (f : X ⟶ Y) (x : tateShafarevich L X n) :
    (tateShafarevichMap L n f x : continuousCohomology n Y) =
      ((continuousCohomologyFunctor ℤ (Field.absoluteGaloisGroup K) n).map f).hom
        (x : continuousCohomology n X) :=
  (rfl)

/-- The identity of the coefficients induces the identity of Tate–Shafarevich groups. -/
@[simp]
theorem tateShafarevichMap_id :
    tateShafarevichMap L n (𝟙 X) = AddMonoidHom.id (tateShafarevich L X n) :=
  AddMonoidHom.ext fun x ↦ Subtype.ext <| by
    rw [coe_tateShafarevichMap_apply, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply,
      AddMonoidHom.id_apply]

/-- The map of Tate–Shafarevich groups is functorial in the coefficients. -/
@[simp]
theorem tateShafarevichMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    tateShafarevichMap L n (f ≫ g) = (tateShafarevichMap L n g).comp (tateShafarevichMap L n f) :=
  AddMonoidHom.ext fun x ↦ Subtype.ext <| by
    rw [coe_tateShafarevichMap_apply, CategoryTheory.Functor.map_comp, TopModuleCat.hom_comp,
      ContinuousLinearMap.comp_apply, AddMonoidHom.comp_apply, coe_tateShafarevichMap_apply,
      coe_tateShafarevichMap_apply]

/-- The map of Tate–Shafarevich groups is additive in the coefficient morphism. -/
@[simp]
theorem tateShafarevichMap_add (f g : X ⟶ Y) :
    tateShafarevichMap L n (f + g) = tateShafarevichMap L n f + tateShafarevichMap L n g :=
  AddMonoidHom.ext fun x ↦ Subtype.ext <| by
    rw [coe_tateShafarevichMap_apply, CategoryTheory.Functor.map_add, TopModuleCat.hom_add,
      add_apply, add_apply, AddSubgroup.coe_add, coe_tateShafarevichMap_apply,
      coe_tateShafarevichMap_apply]

/-- The zero morphism of coefficients induces the zero map of Tate–Shafarevich groups. -/
@[simp]
theorem tateShafarevichMap_zero :
    tateShafarevichMap L n (0 : X ⟶ Y) = 0 :=
  AddMonoidHom.ext fun x ↦ Subtype.ext <| by
    rw [coe_tateShafarevichMap_apply, CategoryTheory.Functor.map_zero, TopModuleCat.hom_zero,
      zero_apply, zero_apply, AddSubgroup.coe_zero]

/-- An integer multiple of a coefficient morphism induces the same multiple of its map of
Tate–Shafarevich groups. -/
@[simp]
theorem tateShafarevichMap_zsmul (k : ℤ) (f : X ⟶ Y) :
    tateShafarevichMap L n (k • f) = k • tateShafarevichMap L n f :=
  map_zsmul (AddMonoidHom.mk' (tateShafarevichMap L n (X := X) (Y := Y))
    (tateShafarevichMap_add L n)) k f

end TauCeti.ContinuousCohomology
