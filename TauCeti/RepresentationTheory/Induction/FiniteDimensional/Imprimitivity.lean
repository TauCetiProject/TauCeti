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

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V} {H : Subgroup G}

namespace Subrepresentation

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

/-- **Induction from a subgroup of index two.** If `H` has index two and an `H`-stable subspace
`W` is complementary to one of its translates `ρ g W`, then `ρ` is induced from the representation
of `H` on `W`: the two translates span `V`, and `dim V = 2 · dim W`. -/
theorem nonempty_equiv_ind_of_isCompl_map [FiniteDimensional k V] (hH : H.index = 2)
    (W : Subrepresentation (ρ.comp H.subtype)) {g : G}
    (hW : IsCompl W.toSubmodule (W.toSubmodule.map (ρ g))) :
    Nonempty (ρ.Equiv (ind H.subtype W.toRepresentation)) := by
  have : H.FiniteIndex := ⟨by rw [hH]; exact two_ne_zero⟩
  have hinj : Function.Injective (ρ g) := fun x y hxy ↦ by
    simpa only [inv_self_apply] using congrArg (ρ g⁻¹) hxy
  refine nonempty_equiv_ind_of_iSup_map_eq_top W (eq_top_iff.mpr ?_) ?_
  · rw [← hW.sup_eq_top]
    refine sup_le ?_ (le_iSup (fun g ↦ W.toSubmodule.map (ρ g)) g)
    simpa [Module.End.one_eq_id] using le_iSup (fun g ↦ W.toSubmodule.map (ρ g)) 1
  · rw [hH, ← Submodule.finrank_add_eq_of_isCompl hW, two_mul,
      (Submodule.equivMapOfInjective _ hinj W.toSubmodule).finrank_eq]

end Subrepresentation

namespace Representation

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
