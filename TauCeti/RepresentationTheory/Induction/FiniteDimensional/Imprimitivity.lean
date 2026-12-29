/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
-- Proof-only: the map from the representation induced from a stable submodule.
import TauCeti.RepresentationTheory.Induction.Imprimitivity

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

The map `Ind_H^G W → V`, the criterion that `V` is the direct sum of the translates of `W` over
`G ⧸ H`, for any subgroup and over any commutative ring, and its case of index two are in
`TauCeti.RepresentationTheory.Induction.Imprimitivity`.

## Main statements

* `Subrepresentation.finrank_le_index_mul_finrank_of_iSup_map_eq_top`: if the translates of an
  `H`-stable subspace `W` span `V`, then `dim V ≤ [G : H] · dim W`.
* `Subrepresentation.nonempty_equiv_ind_of_iSup_map_eq_top`: if moreover
  `[G : H] · dim W ≤ dim V`, then `ρ` is induced from the representation of `H` on `W`.
* `Representation.Equiv.exists_iSup_map_eq_top`: a representation induced from a free module
  over a nontrivial commutative ring has an `H`-stable submodule with spanning translates and
  `finrank k V = H.index * finrank k W`, without any finiteness assumptions.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, §3.3 (definition of induced
  representations through the decomposition `V = ⊕_{gH} ρ(g) W`).
-/

public section

open Module Representation

namespace Subrepresentation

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
      (indLift_surjective W hW)
  · rw [finrank_of_not_finite hV]
    exact Nat.zero_le _

/-- **Imprimitivity criterion.** If the translates `ρ g W` of an `H`-stable subspace `W` span
`V` and `[G : H] · dim W ≤ dim V`, then `ρ` is induced from the representation of `H` on `W`. -/
theorem nonempty_equiv_ind_of_iSup_map_eq_top [H.FiniteIndex] [FiniteDimensional k V]
    (W : Subrepresentation (ρ.comp H.subtype)) (hW : ⨆ g, W.toSubmodule.map (ρ g) = ⊤)
    (hdim : H.index * finrank k W.toSubmodule ≤ finrank k V) :
    Nonempty (ρ.Equiv (ind H.subtype W.toRepresentation)) := by
  have hsurj := indLift_surjective W hW
  have hfin : finrank k (IndV H.subtype W.toRepresentation) = finrank k V := by
    rw [finrank_indV]
    exact le_antisymm hdim (finrank_le_index_mul_finrank_of_iSup_map_eq_top W hW)
  exact ⟨((indLift W).ofBijective
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).2 hsurj, hsurj⟩).symm⟩

end Subrepresentation

namespace Representation

variable {k G V : Type*} [CommRing k] [Nontrivial k] [Group G] [AddCommMonoid V] [Module k V]
  {ρ : Representation k G V} {H : Subgroup G}

/-- **Induced representations carry a system of imprimitivity.** If `ρ` is induced from a
representation of `H` on a free module, its image `W` in `V` is `H`-stable, its translates span
`V`, and `finrank k V = H.index * finrank k W` even at infinite index. -/
theorem Equiv.exists_iSup_map_eq_top {U : Type*} [AddCommGroup U] [Module k U] [Module.Free k U]
    {σ : Representation k H U} (e : ρ.Equiv (Representation.ind H.subtype σ)) :
    ∃ W : Subrepresentation (ρ.comp H.subtype), ⨆ g, W.toSubmodule.map (ρ g) = ⊤ ∧
      finrank k V = H.index * finrank k W.toSubmodule := by
  -- `W` is the image in `V` of the generators `⟦1 ⊗ u⟧` of the induced representation.
  let f : U →ₗ[k] V := e.symm.toLinearMap ∘ₗ IndV.mk H.subtype σ 1
  have hf : Function.Injective f :=
    e.symm.injective.comp (IndV.mk_injective H.subtype_injective σ 1)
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
