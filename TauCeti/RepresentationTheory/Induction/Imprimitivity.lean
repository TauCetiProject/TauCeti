/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.RepresentationTheory.Induction.Basic

/-!
# The representation induced from a stable submodule

Let `H` be a subgroup of a group `G`, let `ρ` be a representation of `G` on a module `V` over a
commutative ring, and let `W` be an `H`-stable submodule of `V`. The inclusion `W ⊆ V` is adjoint to
an intertwining map `Ind_H^G W → V`, `Subrepresentation.indLift`, whose image is the span of the
translates `ρ g W`. When `V` is the direct sum of the translates over `G ⧸ H`, this map is an
isomorphism, so `ρ` is induced from `W`.

This file constructs the map and proves the last statement for `H` of index two, where it suffices
that `W` is complementary to one of its translates. For finite-dimensional representations over a
field, `TauCeti.RepresentationTheory.Induction.FiniteDimensional.Imprimitivity` has a criterion for
any subgroup of finite index, by dimension count.

## Main definitions

* `Subrepresentation.indLift`: the map `Ind_H^G W → V` adjoint to the inclusion.

## Main statements

* `Subrepresentation.indLift_surjective`: the map is onto when the translates of `W` span `V`.
* `Subrepresentation.nonempty_equiv_ind_of_isCompl_map`: for `H` of index two, `ρ` is induced
  from `W` as soon as `W` is complementary to one of its translates.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, §3.3 (definition of induced
  representations through the decomposition `V = ⊕_{gH} ρ(g) W`).
-/

public section

open Representation

namespace Subrepresentation

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V} {H : Subgroup G}

/-- **The map `Ind_H^G W → V` adjoint to the inclusion** of an `H`-stable submodule `W` of a
representation `V` of `G`, as an intertwining map; it sends `⟦g ⊗ w⟧` to `ρ g⁻¹ w`. -/
noncomputable def indLift (W : Subrepresentation (ρ.comp H.subtype)) :
    IntertwiningMap (ind H.subtype W.toRepresentation) ρ where
  toLinearMap := IndV.lift H.subtype W.toSubmodule.subtype fun _ ↦ LinearMap.ext fun _ ↦ rfl
  isIntertwining' :=
    IndV.lift_comp_ind H.subtype W.toSubmodule.subtype fun _ ↦ LinearMap.ext fun _ ↦ rfl

/-- The map `Ind_H^G W → V` sends the generator `⟦g ⊗ w⟧` to `ρ g⁻¹ w`. Not a `simp` lemma:
`Representation.IndV.mk` is a reducible abbreviation which `simp` unfolds, so this is applied by
`rw`, like `Representation.IndV.lift_mk`. -/
theorem indLift_mk (W : Subrepresentation (ρ.comp H.subtype)) (g : G) (w : W.toSubmodule) :
    indLift W (IndV.mk H.subtype W.toRepresentation g w) = ρ g⁻¹ w := by
  simpa only [indLift, IntertwiningMap.coe_mk, Submodule.subtype_apply] using
    IndV.lift_mk (ρ := W.toRepresentation) (τ := ρ) H.subtype W.toSubmodule.subtype
      (fun _ ↦ LinearMap.ext fun _ ↦ rfl) g w

/-- The map `Ind_H^G W → V` is onto as soon as the translates of `W` span `V`. -/
theorem indLift_surjective (W : Subrepresentation (ρ.comp H.subtype))
    (hW : ⨆ g, W.toSubmodule.map (ρ g) = ⊤) : Function.Surjective (indLift W) := by
  refine LinearMap.range_eq_top.1 (eq_top_iff.2 (hW ▸ iSup_le fun g ↦ ?_))
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨_, (indLift_mk W g⁻¹ ⟨w, hw⟩).trans (by rw [inv_inv])⟩

/-- **Induction from a subgroup of index two.** If `H` has index two and an `H`-stable submodule
`W` is complementary to one of its translates `ρ g W`, then `ρ` is induced from the representation
of `H` on `W`. -/
theorem nonempty_equiv_ind_of_isCompl_map (hH : H.index = 2)
    (W : Subrepresentation (ρ.comp H.subtype)) {g : G}
    (hW : IsCompl W.toSubmodule (W.toSubmodule.map (ρ g))) :
    Nonempty (ρ.Equiv (ind H.subtype W.toRepresentation)) := by
  have hsurj : Function.Surjective (indLift W) := by
    refine indLift_surjective W (eq_top_iff.mpr (hW.sup_eq_top ▸ sup_le ?_ ?_))
    · simpa [Module.End.one_eq_id] using le_iSup (fun g ↦ W.toSubmodule.map (ρ g)) 1
    · exact le_iSup (fun g ↦ W.toSubmodule.map (ρ g)) g
  have hzero {w₁ w₂ : W.toSubmodule} (h : (w₁ : V) + ρ g w₂ = 0) : w₁ = 0 ∧ w₂ = 0 := by
    have h₁ : (w₁ : V) = 0 := Submodule.disjoint_def.mp hW.disjoint _ w₁.property
      (eq_neg_of_add_eq_zero_left h ▸ neg_mem (Submodule.mem_map_of_mem w₂.property))
    rw [h₁, zero_add] at h
    exact ⟨Subtype.ext h₁, Subtype.ext ((map_eq_zero_iff _ (ρ.apply_bijective g).injective).mp h)⟩
  -- every element of `Ind W` is `⟦1 ⊗ w₁⟧ + ⟦g⁻¹ ⊗ w₂⟧`
  have hform (x : IndV H.subtype W.toRepresentation) : ∃ w₁ w₂,
      x = IndV.mk H.subtype W.toRepresentation 1 w₁ +
        IndV.mk H.subtype W.toRepresentation g⁻¹ w₂ := by
    induction x using IndV.induction_on with
    | add x y hx hy =>
      obtain ⟨⟨w₁, w₂, rfl⟩, ⟨w₁', w₂', rfl⟩⟩ := And.intro hx hy
      exact ⟨w₁ + w₁', w₂ + w₂', by rw [map_add, map_add, add_add_add_comm]⟩
    | mk s w =>
      by_cases hs : s ∈ H
      · refine ⟨W.toRepresentation ⟨s, hs⟩⁻¹ w, 0, ?_⟩
        rw [map_zero, add_zero, ← IndV.mk_map_mul, mul_one, Subgroup.subtype_apply]
      by_cases hg : g ∈ H
      · -- then `ρ g W ≤ W`, so `W` vanishes
        obtain rfl : w = 0 :=
          (hzero (w₁ := -⟨ρ g w, W.apply_mem_toSubmodule ⟨g, hg⟩ w.property⟩) (by simp)).2
        exact ⟨0, 0, by simp only [map_zero, add_zero]⟩
      · have hsg : s * g ∈ H := (Subgroup.mul_mem_iff_of_index_two hH).mpr (iff_of_false hs hg)
        refine ⟨0, W.toRepresentation ⟨s * g, hsg⟩⁻¹ w, ?_⟩
        rw [map_zero, zero_add, ← IndV.mk_map_mul, Subgroup.subtype_apply, mul_inv_cancel_right]
  refine ⟨((indLift W).ofBijective ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, hsurj⟩).symm⟩
  obtain ⟨w₁, w₂, rfl⟩ := hform x
  rw [map_add, indLift_mk, indLift_mk, inv_one, inv_inv, map_one, one_apply_eq_self] at hx
  obtain ⟨rfl, rfl⟩ := hzero hx
  simp only [map_zero, add_zero]

end Subrepresentation
