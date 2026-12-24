/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha
import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive

/-!
# Functoriality of Tate–Shafarevich groups of Galois modules

Let `K` be a field, `f v` a family of field extensions of `K` and `A` a topological representation
of the absolute Galois group of `K`. Mathlib's `ContinuousCohomology.tateShafarevich f A n` consists
of the classes in `Hⁿ(K, A)` whose restriction to `Hⁿ(f v, A)` vanishes for every `v`.
Restriction is natural in the coefficients, so a morphism `A ⟶ B` of representations induces a map
of these groups, functorially and additively in the morphism.

## Main definitions

* `TauCeti.ContinuousCohomology.tateShafarevichMap`: the map of Tate–Shafarevich groups of a
  morphism of representations.

## Main results

* `TauCeti.ContinuousCohomology.map_mem_tateShafarevich`: a morphism of representations preserves
  the everywhere locally trivial classes.
* `TauCeti.ContinuousCohomology.tateShafarevichMap_id`,
  `TauCeti.ContinuousCohomology.tateShafarevichMap_comp`,
  `TauCeti.ContinuousCohomology.tateShafarevichMap_add` and
  `TauCeti.ContinuousCohomology.tateShafarevichMap_zsmul`: functoriality and additivity.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, second edition (2006), Chapter I, §6.
-/

public section

open CategoryTheory _root_.ContinuousCohomology

universe u v

namespace TauCeti.ContinuousCohomology

variable {K : Type u} {V : Type v} [Field K] (f : V → Type u) [∀ v, Field (f v)]
  [∀ v, Algebra K (f v)] {A B C : TopRep ℤ (Field.absoluteGaloisGroup K)} (n : ℕ)

/-- **A morphism of representations preserves the everywhere locally trivial classes.** -/
theorem map_mem_tateShafarevich (φ : A ⟶ B) {x : continuousCohomology n A}
    (hx : x ∈ tateShafarevich f A n) :
    ((continuousCohomologyFunctor _ _ n).map φ).hom x ∈ tateShafarevich f B n := by
  rw [mem_tateShafarevich] at hx ⊢
  intro v
  have h := (resNatTrans ℤ (Field.absoluteGaloisGroup.map (algebraMap K (f v))) n).naturality φ
  rw [resNatTrans_app_eq_resMap, resNatTrans_app_eq_resMap] at h
  -- Evaluate the naturality square at `x`, whose restriction vanishes.
  have hx' := congr(($h).hom x)
  rw [TopModuleCat.hom_comp, TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hx v, _root_.map_zero] at hx'
  exact hx'

/-- **Vanishing of the Tate–Shafarevich group transports along an isomorphism** of
representations. -/
theorem tateShafarevich_eq_bot_of_iso (φ : A ≅ B) (h : tateShafarevich f B n = ⊥) :
    tateShafarevich f A n = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun x hx ↦ ?_
  have hy : ((continuousCohomologyFunctor _ _ n).map φ.hom).hom x = 0 :=
    (AddSubgroup.eq_bot_iff_forall _).1 h _ (map_mem_tateShafarevich f n φ.hom hx)
  have hid := congr(($(((continuousCohomologyFunctor _ _ n).mapIso φ).hom_inv_id)).hom x)
  rw [Functor.mapIso_hom, Functor.mapIso_inv, TopModuleCat.hom_comp,
    ContinuousLinearMap.comp_apply, hy, _root_.map_zero] at hid
  exact hid.symm

/-- **The map of Tate–Shafarevich groups** of a morphism of representations. -/
noncomputable def tateShafarevichMap (φ : A ⟶ B) :
    tateShafarevich f A n →+ tateShafarevich f B n :=
  (((continuousCohomologyFunctor _ _ n).map φ).hom.toAddMonoidHom.comp
    (tateShafarevich f A n).subtype).codRestrict _ fun x ↦
      map_mem_tateShafarevich f n φ x.property

/-- `tateShafarevichMap f φ n` is the restriction of the map induced by `φ` on cohomology. -/
@[simp]
theorem coe_tateShafarevichMap (φ : A ⟶ B) (x : tateShafarevich f A n) :
    (tateShafarevichMap f n φ x : continuousCohomology n B) =
      ((continuousCohomologyFunctor _ _ n).map φ).hom (x : continuousCohomology n A) :=
  (rfl)

variable (A) in
@[simp]
theorem tateShafarevichMap_id : tateShafarevichMap f n (𝟙 A) = .id _ :=
  AddMonoidHom.ext fun x ↦ Subtype.ext <| by
    rw [coe_tateShafarevichMap, CategoryTheory.Functor.map_id, AddMonoidHom.id_apply]
    exact ConcreteCategory.id_apply _

/-- The map of Tate–Shafarevich groups is functorial in the representation. -/
@[simp]
theorem tateShafarevichMap_comp (φ : A ⟶ B) (ψ : B ⟶ C) :
    tateShafarevichMap f n (φ ≫ ψ) = (tateShafarevichMap f n ψ).comp (tateShafarevichMap f n φ) :=
  AddMonoidHom.ext fun x ↦ Subtype.ext <| by
    rw [AddMonoidHom.comp_apply, coe_tateShafarevichMap, coe_tateShafarevichMap,
      coe_tateShafarevichMap, CategoryTheory.Functor.map_comp, TopModuleCat.hom_comp,
      ContinuousLinearMap.comp_apply]

/-- The map of Tate–Shafarevich groups is additive in the morphism of representations. -/
@[simp]
theorem tateShafarevichMap_add (φ ψ : A ⟶ B) :
    tateShafarevichMap f n (φ + ψ) = tateShafarevichMap f n φ + tateShafarevichMap f n ψ :=
  AddMonoidHom.ext fun x ↦ Subtype.ext <| by
    rw [add_apply, AddSubgroup.coe_add, coe_tateShafarevichMap, coe_tateShafarevichMap,
      coe_tateShafarevichMap, Functor.map_add, TopModuleCat.hom_add, add_apply]

/-- The zero morphism of representations induces the zero map of Tate–Shafarevich groups. -/
@[simp]
theorem tateShafarevichMap_zero : tateShafarevichMap f n (0 : A ⟶ B) = 0 :=
  AddMonoidHom.ext fun x ↦ Subtype.ext <| by
    rw [zero_apply, AddSubgroup.coe_zero, coe_tateShafarevichMap, Functor.map_zero,
      TopModuleCat.hom_zero_apply]

/-- An integer multiple of a morphism of representations induces the same multiple of its map of
Tate–Shafarevich groups. -/
@[simp]
theorem tateShafarevichMap_zsmul (k : ℤ) (φ : A ⟶ B) :
    tateShafarevichMap f n (k • φ) = k • tateShafarevichMap f n φ :=
  map_zsmul (AddMonoidHom.mk' (tateShafarevichMap f n (A := A) (B := B))
    (tateShafarevichMap_add f n)) k φ

end TauCeti.ContinuousCohomology
