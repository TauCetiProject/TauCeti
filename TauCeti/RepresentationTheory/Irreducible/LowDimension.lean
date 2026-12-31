/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.LinearCharacter.Basic
import TauCeti.RepresentationTheory.Subrepresentation.Quotient

/-!
# Irreducible representations of dimension two and three

A proper nonzero invariant subspace of a representation of dimension two or three is a line or has
codimension one. So the representation is reducible exactly when it has a line, given by a linear
character, as a subrepresentation or as a quotient.

## Main results

* `Representation.isIrreducible_iff_of_finrank_le_three`: a representation of dimension `2` or `3`
  is irreducible exactly when it has no nonzero intertwining map from or to a line.
-/

public section

open Module

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V}

/-- **Irreducibility in dimensions two and three.** A representation of dimension `2` or `3` is
irreducible exactly when it has no nonzero intertwining map from a line and none to a line. Indeed a
proper nonzero invariant subspace is then a line or has codimension one. -/
theorem isIrreducible_iff_of_finrank_le_three (h1 : 1 < finrank k V) (h3 : finrank k V ≤ 3) :
    ρ.IsIrreducible ↔ ∀ ψ : G →* kˣ, Subsingleton (IntertwiningMap (ofLinearCharacter ψ) ρ) ∧
      Subsingleton (IntertwiningMap ρ (ofLinearCharacter ψ)) := by
  have : Module.Finite k V := Module.finite_of_finrank_pos (by lia)
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k) (by lia)
  refine ⟨fun h ψ ↦ ⟨subsingleton_of_forall_eq 0 fun f ↦ of_not_not fun hf ↦ ?_,
    subsingleton_of_forall_eq 0 fun f ↦ of_not_not fun hf ↦ ?_⟩, fun h ↦ ?_⟩
  · obtain ⟨e⟩ := IsIrreducible.nonempty_equiv_of_ne_zero f hf
    simp [← e.toLinearEquiv.finrank_eq] at h1
  · obtain ⟨e⟩ := IsIrreducible.nonempty_equiv_of_ne_zero f hf
    simp [e.toLinearEquiv.finrank_eq] at h1
  refine ⟨fun σ ↦ or_iff_not_imp_left.2 fun hbot ↦ of_not_not fun htop ↦ ?_⟩
  -- A proper nonzero invariant subspace of a space of dimension at most three is a line or has
  -- codimension one.
  have hpos : finrank k σ.toSubmodule ≠ 0 := fun h0 ↦
    hbot (Subrepresentation.toSubmodule_injective (Submodule.finrank_eq_zero.1 h0))
  have hlt : finrank k σ.toSubmodule < finrank k V := Submodule.finrank_lt fun h ↦
    htop (Subrepresentation.toSubmodule_injective h)
  have hadd := σ.toSubmodule.finrank_quotient_add_finrank
  obtain h' | h' : finrank k σ.toSubmodule = 1 ∨ finrank k (V ⧸ σ.toSubmodule) = 1 := by lia
  · obtain ⟨ψ, ⟨e⟩⟩ := exists_equiv_ofLinearCharacter_of_finrank_eq_one σ.toRepresentation h'
    have := (h ψ).1
    have h0 := DFunLike.congr_fun
      (Subsingleton.elim (σ.subtype.comp e.symm.toIntertwiningMap) 0) 1
    simp at h0
  · obtain ⟨ψ, ⟨e⟩⟩ := exists_equiv_ofLinearCharacter_of_finrank_eq_one σ.quotient h'
    have := (h ψ).2
    obtain ⟨v, hv⟩ := (e.surjective.comp σ.mkQ_surjective) 1
    have h0 := DFunLike.congr_fun (Subsingleton.elim (e.toIntertwiningMap.comp σ.mkQ) 0) v
    exact one_ne_zero (α := k) (hv.symm.trans (by simpa using h0))

end Representation
