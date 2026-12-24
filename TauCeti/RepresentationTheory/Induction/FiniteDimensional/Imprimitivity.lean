/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic

/-!
# Recognising a finite-dimensional induced representation

Let `H` be a subgroup of finite index of a group `G`, let `ρ` be a finite-dimensional
representation of `G` over a field `k`, and let `W` be an `H`-stable subspace of its space `V`.
The translates `ρ g W` depend only on the coset `gH`, so when they span `V` there are at most
`[G : H]` of them and `dim V ≤ [G : H] · dim W`. Equality is exactly the condition that the
translates form a direct sum, that is, that `W` is a system of imprimitivity for `ρ`: then the
map `Ind_H^G W → V` adjoint to the inclusion `W ⊆ V` is an isomorphism.

This file proves that criterion and its converse, which together describe the representations
induced from `H` intrinsically, as data inside `V`: `ρ ≅ Ind_H^G σ` for some representation
`σ` of `H` if and only if some `H`-stable subspace `W` has spanning translates and
`[G : H] · dim W ≤ dim V`. The intrinsic form is what makes induction comparable across groups
with the same image in `GL(V)`, where the induced representations themselves live on different
spaces.

For `H` of index two the criterion needs neither a field nor finiteness: over any commutative ring,
`ρ` is induced from an `H`-stable submodule `W` complementary to one of its translates.

## Main statements

* `Subrepresentation.finrank_le_index_mul_finrank_of_iSup_map_eq_top`: if the translates of an
  `H`-stable subspace `W` span `V`, then `dim V ≤ [G : H] · dim W`.
* `Subrepresentation.nonempty_equiv_ind_of_iSup_map_eq_top`: if moreover
  `[G : H] · dim W ≤ dim V`, then `ρ` is induced from the representation of `H` on `W`.
* `Subrepresentation.nonempty_equiv_ind_of_isCompl_map`: for `H` of index two, `ρ` is induced
  from `W` as soon as `W` is complementary to one of its translates.
* `Representation.Equiv.exists_iSup_map_eq_top`: conversely, a representation induced from `H`
  has an `H`-stable subspace with spanning translates and `dim V = [G : H] · dim W`.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, §3.3 (definition of induced
  representations through the decomposition `V = ⊕_{gH} ρ(g) W`).
-/

public section

open Module Representation

namespace Subrepresentation

section CommRing

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V} {H : Subgroup G}

/-- The map `Ind_H^G W → V` adjoint to the inclusion of an `H`-stable subspace `W`, as an
intertwining map; it sends `⟦g ⊗ w⟧` to `ρ g⁻¹ w`. -/
private noncomputable def indLift (W : Subrepresentation (ρ.comp H.subtype)) :
    IntertwiningMap (ind H.subtype W.toRepresentation) ρ where
  toLinearMap := IndV.lift H.subtype W.toSubmodule.subtype fun _ ↦ LinearMap.ext fun _ ↦ rfl
  isIntertwining' :=
    IndV.lift_comp_ind H.subtype W.toSubmodule.subtype fun _ ↦ LinearMap.ext fun _ ↦ rfl

private theorem indLift_mk_inv (W : Subrepresentation (ρ.comp H.subtype)) (g : G)
    (w : W.toSubmodule) :
    indLift W (IndV.mk H.subtype W.toRepresentation g⁻¹ w) = ρ g w := by
  simpa only [indLift, IntertwiningMap.coe_mk, Submodule.subtype_apply, inv_inv] using
    IndV.lift_mk (ρ := W.toRepresentation) (τ := ρ) H.subtype W.toSubmodule.subtype
      (fun _ ↦ LinearMap.ext fun _ ↦ rfl) g⁻¹ w

/-- The map `Ind_H^G W → V` is onto as soon as the translates of `W` span `V`. -/
private theorem surjective_indLift (W : Subrepresentation (ρ.comp H.subtype))
    (hW : ⨆ g, W.toSubmodule.map (ρ g) = ⊤) : Function.Surjective (indLift W) := by
  refine LinearMap.range_eq_top.1 (eq_top_iff.2 (hW ▸ iSup_le fun g ↦ ?_))
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨_, indLift_mk_inv W g ⟨w, hw⟩⟩

/-- **Induction from a subgroup of index two.** If `H` has index two and an `H`-stable submodule
`W` is complementary to one of its translates `ρ g W`, then `ρ` is induced from the representation
of `H` on `W`. The coefficients may be any commutative ring, and `V` need not be finite. -/
theorem nonempty_equiv_ind_of_isCompl_map (hH : H.index = 2)
    (W : Subrepresentation (ρ.comp H.subtype)) {g : G}
    (hW : IsCompl W.toSubmodule (W.toSubmodule.map (ρ g))) :
    Nonempty (ρ.Equiv (ind H.subtype W.toRepresentation)) := by
  have hone (w : W.toSubmodule) :
      indLift W (IndV.mk H.subtype W.toRepresentation 1 w) = w := by
    simpa using indLift_mk_inv W 1 w
  have hsurj : Function.Surjective (indLift W) := by
    refine surjective_indLift W (eq_top_iff.mpr (hW.sup_eq_top ▸ sup_le ?_ ?_))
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
  rw [map_add, hone, indLift_mk_inv] at hx
  obtain ⟨rfl, rfl⟩ := hzero hx
  simp only [map_zero, add_zero]

end CommRing

section Field

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V} {H : Subgroup G}

/-- **Spanning translates bound the dimension.** If the translates `ρ g W` of an `H`-stable
subspace `W` span `V`, then `dim V ≤ [G : H] · dim W`. -/
theorem finrank_le_index_mul_finrank_of_iSup_map_eq_top [H.FiniteIndex]
    (W : Subrepresentation (ρ.comp H.subtype)) (hW : ⨆ g, W.toSubmodule.map (ρ g) = ⊤) :
    finrank k V ≤ H.index * finrank k W.toSubmodule := by
  by_cases hV : FiniteDimensional k V
  · rw [← finrank_indV W.toRepresentation]
    exact LinearMap.finrank_le_finrank_of_surjective (f := (indLift W).toLinearMap)
      (surjective_indLift W hW)
  · rw [finrank_of_not_finite hV]
    exact Nat.zero_le _

/-- **Imprimitivity criterion.** If the translates `ρ g W` of an `H`-stable subspace `W` span
`V` and `[G : H] · dim W ≤ dim V`, then `ρ` is induced from the representation of `H` on `W`. -/
theorem nonempty_equiv_ind_of_iSup_map_eq_top [H.FiniteIndex] [FiniteDimensional k V]
    (W : Subrepresentation (ρ.comp H.subtype)) (hW : ⨆ g, W.toSubmodule.map (ρ g) = ⊤)
    (hdim : H.index * finrank k W.toSubmodule ≤ finrank k V) :
    Nonempty (ρ.Equiv (ind H.subtype W.toRepresentation)) := by
  have hsurj := surjective_indLift W hW
  have hfin : finrank k (IndV H.subtype W.toRepresentation) = finrank k V := by
    rw [finrank_indV]
    exact le_antisymm hdim (finrank_le_index_mul_finrank_of_iSup_map_eq_top W hW)
  exact ⟨((indLift W).ofBijective
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).2 hsurj, hsurj⟩).symm⟩

end Field

end Subrepresentation

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V} {H : Subgroup G}

/-- **Induced representations carry a system of imprimitivity.** If `ρ` is induced from a
representation of a finite-index subgroup `H`, then `V` has an `H`-stable subspace `W`, the image
of the inducing representation, whose translates span `V` and with `dim V = [G : H] · dim W`. -/
theorem Equiv.exists_iSup_map_eq_top [H.FiniteIndex] {U : Type*} [AddCommGroup U]
    [Module k U] {σ : Representation k H U} (e : ρ.Equiv (Representation.ind H.subtype σ)) :
    ∃ W : Subrepresentation (ρ.comp H.subtype), ⨆ g, W.toSubmodule.map (ρ g) = ⊤ ∧
      finrank k V = H.index * finrank k W.toSubmodule := by
  -- `W` is the image in `V` of the generators `⟦1 ⊗ u⟧` of the induced representation.
  let f : U →ₗ[k] V := e.symm.toLinearMap ∘ₗ IndV.mk H.subtype σ 1
  have hf : Function.Injective f :=
    e.symm.injective.comp (IndV.mk_one_injective H.subtype_injective σ)
  -- The translate of `⟦1 ⊗ u⟧` by `g` is the generator `⟦g⁻¹ ⊗ u⟧`.
  have hρf (g : G) (u : U) : ρ g (f u) = e.symm (IndV.mk H.subtype σ g⁻¹ u) := by
    have := e.symm.toIntertwiningMap.isIntertwining (g := g) (v := IndV.mk H.subtype σ 1 u)
    rw [Representation.ind_mk, one_mul] at this
    simpa only [f, LinearMap.comp_apply, Equiv.coe_toLinearMap,
      Equiv.coe_toIntertwiningMap] using this.symm
  let W : Subrepresentation (ρ.comp H.subtype) :=
    ⟨LinearMap.range f, by
      rintro h _ ⟨u, rfl⟩
      refine ⟨σ h u, ?_⟩
      have := e.symm.toIntertwiningMap.isIntertwining (g := H.subtype h)
        (v := IndV.mk H.subtype σ 1 u)
      rw [Representation.ind_apply_map_mk_one] at this
      simpa only [f, LinearMap.comp_apply, Equiv.coe_toLinearMap,
        Equiv.coe_toIntertwiningMap, MonoidHom.comp_apply, Subgroup.subtype_apply] using this⟩
  refine ⟨W, eq_top_iff.2 fun v _ ↦ ?_, ?_⟩
  · -- The generators span the induced representation, so their images span `V`.
    obtain ⟨x, rfl⟩ := e.symm.toLinearEquiv.surjective v
    have hx : e.symm.toLinearEquiv x ∈
        (⨆ s : G, LinearMap.range (IndV.mk H.subtype σ s)).map e.symm.toLinearEquiv.toLinearMap :=
      Submodule.mem_map_of_mem (by simp [iSup_range_indV_mk_eq_top])
    rw [Submodule.map_iSup] at hx
    refine le_iff_mem_imp_mem.mp (iSup_le fun s ↦ le_iSup_of_le s⁻¹ ?_) hx
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    refine ⟨f u, ⟨u, rfl⟩, ?_⟩
    rw [hρf, inv_inv, LinearEquiv.coe_toLinearMap, Equiv.toLinearEquiv_apply,
      Equiv.coe_toIntertwiningMap]
  · rw [e.toLinearEquiv.finrank_eq, finrank_indV, LinearMap.finrank_range_of_inj hf]

end Representation
