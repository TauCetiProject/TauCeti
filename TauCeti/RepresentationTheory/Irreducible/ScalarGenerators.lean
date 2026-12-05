/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Subrepresentation.Eigenvector

/-!
# Irreducible representations whose generators act by scalars

If every element of a generating set of a monoid `G` acts by a scalar, then every element of `G`
does: the elements acting by scalars are the preimage under `ρ` of the image of `k`, a submonoid.
A nonzero vector is then a common eigenvector, so an irreducible representation in which the
generators act by scalars is a line
(`Representation.IsIrreducible.finrank_eq_one_of_forall_exists_apply_eq_smul`). For a group it
suffices that the generators of `G` as a group act by scalars, since the inverse of a scalar
operator is again one.

This is how the dihedral group is handled in
`TauCeti.RepresentationTheory.Dihedral.Reflection`: if one reflection acts by a scalar in an
irreducible representation, so does the adjacent one, and the two generate the group.

## Main results

* `Representation.IsIrreducible.finrank_eq_one_of_mclosure_eq_top`: an irreducible representation
  of a monoid in which the elements of a generating set act by scalars is one-dimensional.
* `Representation.IsIrreducible.finrank_eq_one_of_closure_eq_top`: the same for a group and a
  generating set of it as a group.
-/

public section

open Module

namespace Representation

variable {k G V : Type*} [Field k] [AddCommGroup V] [Module k V]

section Monoid

variable [Monoid G]

/-- **An irreducible representation in which the generators act by scalars is a line.** If every
element of a set `S` generating the monoid `G` acts on `V` by a scalar, then so does every element
of `G`, since the elements acting by scalars form a submonoid; so every nonzero vector is a common
eigenvector. -/
theorem IsIrreducible.finrank_eq_one_of_mclosure_eq_top {ρ : Representation k G V}
    (h : ρ.IsIrreducible) {S : Set G} (hS : Submonoid.closure S = ⊤)
    (hρ : ∀ s ∈ S, ∃ c : k, ρ s = c • 1) : finrank k V = 1 := by
  have := h.nontrivial
  have hle : Submonoid.closure S ≤
      (MonoidHom.mrange (algebraMap k (Module.End k V)).toMonoidHom).comap ρ :=
    Submonoid.closure_le.2 fun s hs ↦ by
      obtain ⟨c, hc⟩ := hρ s hs
      exact ⟨c, by simp [hc, Algebra.algebraMap_eq_smul_one]⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine h.finrank_eq_one_of_forall_exists_apply_eq_smul hv fun g ↦ ?_
  obtain ⟨c, hc⟩ := hle (hS ▸ Submonoid.mem_top g)
  refine ⟨c, ?_⟩
  rw [← hc]
  simp [Algebra.algebraMap_eq_smul_one]

end Monoid

section Group

open scoped Pointwise

variable [Group G]

/-- **An irreducible representation in which the group generators act by scalars is a line.** If
every element of a set `S` generating the group `G` acts on `V` by a scalar, then so does the
inverse of every element of `S`, and `S ∪ S⁻¹` generates `G` as a monoid
(`Representation.IsIrreducible.finrank_eq_one_of_mclosure_eq_top`). -/
theorem IsIrreducible.finrank_eq_one_of_closure_eq_top {ρ : Representation k G V}
    (h : ρ.IsIrreducible) {S : Set G} (hS : Subgroup.closure S = ⊤)
    (hρ : ∀ s ∈ S, ∃ c : k, ρ s = c • 1) : finrank k V = 1 := by
  have := h.nontrivial
  refine h.finrank_eq_one_of_mclosure_eq_top (S := S ∪ S⁻¹) ?_ ?_
  · rw [← Subgroup.closure_toSubmonoid, hS, Subgroup.top_toSubmonoid]
  rintro s (hs | hs)
  · exact hρ s hs
  -- `ρ s` is the inverse of the scalar `ρ s⁻¹`
  obtain ⟨c, hc⟩ := hρ s⁻¹ hs
  have h1 : c • ρ s = 1 := by
    rw [← smul_one_mul, ← hc, ← map_mul, inv_mul_cancel, map_one]
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h1
    exact zero_ne_one h1
  exact ⟨c⁻¹, by rw [← h1, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩

end Group

end Representation
