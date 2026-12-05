/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Subrepresentation.Eigenvector

/-!
# Irreducible representations whose generators act by scalars

If every element of a generating set of a group `G` acts by a scalar, then every element of `G`
does: the elements acting by scalars are the preimage, under `Representation.asGroupHom`, of the
subgroup of invertible scalars. A nonzero vector is then a common eigenvector, so an irreducible
representation in which the generators act by scalars is a line
(`Representation.IsIrreducible.finrank_eq_one_of_forall_exists_apply_eq_smul`).

This is how the dihedral group is handled in
`TauCeti.RepresentationTheory.Dihedral.Reflection`: if one reflection acts by a scalar in an
irreducible representation, so does the adjacent one, and the two generate the group.

## Main results

* `Representation.IsIrreducible.finrank_eq_one_of_closure_eq_top`: an irreducible representation in
  which the elements of a generating set act by scalars is one-dimensional.
-/

public section

open Module

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- **An irreducible representation in which the generators act by scalars is a line.** If every
element of a generating set `S` of `G` acts on `V` by a scalar, then so does every element of `G`,
since the elements acting by invertible scalars form a subgroup; so every nonzero vector is a
common eigenvector. -/
theorem IsIrreducible.finrank_eq_one_of_closure_eq_top {ρ : Representation k G V}
    (h : ρ.IsIrreducible) {S : Set G} (hS : Subgroup.closure S = ⊤)
    (hρ : ∀ s ∈ S, ∃ c : k, ρ s = c • 1) : finrank k V = 1 := by
  have := h.nontrivial
  let ι : kˣ →* (Module.End k V)ˣ := Units.map (algebraMap k (Module.End k V)).toMonoidHom
  have hle : Subgroup.closure S ≤ ι.range.comap ρ.asGroupHom :=
    (Subgroup.closure_le _).2 fun s hs ↦ by
      obtain ⟨c, hc⟩ := hρ s hs
      -- `c` is invertible, since `ρ s` is
      have hc0 : c ≠ 0 := by
        rintro rfl
        have h1 := congrArg Units.val (mul_inv_cancel (ρ.asGroupHom s))
        rw [Units.val_mul, asGroupHom_apply, hc, zero_smul, zero_mul, Units.val_one] at h1
        exact zero_ne_one h1
      exact ⟨Units.mk0 c hc0, Units.ext <| by
        simp [ι, hc, asGroupHom_apply, Algebra.algebraMap_eq_smul_one]⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine h.finrank_eq_one_of_forall_exists_apply_eq_smul hv fun g ↦ ?_
  obtain ⟨u, hu⟩ := hle (hS ▸ Subgroup.mem_top g)
  refine ⟨u, ?_⟩
  rw [← asGroupHom_apply, ← hu]
  simp [ι, Algebra.algebraMap_eq_smul_one]

end Representation
