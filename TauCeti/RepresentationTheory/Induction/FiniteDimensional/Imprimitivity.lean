/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
public import TauCeti.RepresentationTheory.Induction.Imprimitivity

/-!
# Recognising a finite-dimensional induced representation

Let `H` be a subgroup of finite index of a group `G`, let `ρ` be a finite-dimensional
representation of `G` over a field `k`, and let `W` be an `H`-stable subspace of its space `V`.
The translates `ρ g W` depend only on the coset `gH`, so when they span `V` there are at most
`[G : H]` of them and `dim V ≤ [G : H] · dim W`. Equality is exactly the condition that the
translates form a direct sum, that is, that `W` is a system of imprimitivity for `ρ`: then the
map `Ind_H^G W → V` adjoint to the inclusion `W ⊆ V` is an isomorphism.

This criterion and its converse `Representation.Equiv.exists_iSup_map_eq_top` from
`TauCeti.RepresentationTheory.Induction.Imprimitivity` describe the representations induced
from `H` intrinsically, as data inside `V`: `ρ ≅ Ind_H^G σ` for some representation `σ` of `H`
if and only if some `H`-stable subspace `W` has spanning translates and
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
  · have h := W.lift_rank_le_mk_quotient_mul_rank_of_iSup_map_eq_top hW
    rw [← finrank_eq_rank, ← finrank_eq_rank, ← Nat.cast_card, ← H.index_eq_card] at h
    simp only [Cardinal.lift_natCast] at h
    exact_mod_cast h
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
