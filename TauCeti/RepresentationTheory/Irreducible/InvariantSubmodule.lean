/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Irreducible

/-!
# Irreducibility of the restriction to an invariant submodule

Let `ρ` be a representation of a monoid `G` on a vector space `V` and let `W` be a subspace of `V`
that every `ρ g` maps into itself. Mathlib's `Representation.subrepresentation` is the
representation of `G` on `W` obtained by restriction. This file gives a criterion for this
restriction to be irreducible that is stated with submodules of `V` only: `W` is not zero, and
a submodule of `W` that every `ρ g` maps into itself is zero or `W`.

The criterion is `Representation.isIrreducible_toRepresentation_of_isAtom` for the
subrepresentation with carrier `W`, with the condition that it is an atom of the lattice of
subrepresentations spelled out. It applies when the invariant submodules of `V` are known, for
instance from a computation of the commutant of `ρ`.

## Main results

* `Representation.isIrreducible_subrepresentation_of_forall_eq_bot_or_eq`: the criterion.
-/

public section

namespace Representation

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V} {W : Submodule k V}

/-- **Irreducibility of the restriction to an invariant submodule.** Let `W` be a nonzero
submodule that every `ρ g` maps into itself. If every submodule of `W` that every `ρ g` maps into
itself is zero or `W`, then the restriction of `ρ` to `W` is irreducible. -/
theorem isIrreducible_subrepresentation_of_forall_eq_bot_or_eq (hW : ∀ g, W ≤ W.comap (ρ g))
    (hne : W ≠ ⊥)
    (h : ∀ U : Submodule k V, U ≤ W → (∀ g, U ≤ U.comap (ρ g)) → U = ⊥ ∨ U = W) :
    (ρ.subrepresentation W hW).IsIrreducible := by
  let S : Subrepresentation ρ := ⟨W, fun g _ hx ↦ hW g hx⟩
  refine isIrreducible_toRepresentation_of_isAtom (σ := S) ⟨fun hS ↦ hne ?_, fun T hT ↦ ?_⟩
  · simpa [S] using congrArg Subrepresentation.toSubmodule hS
  · have hTW : T.toSubmodule < W := Subrepresentation.toSubmodule_lt_toSubmodule.mpr hT
    refine Subrepresentation.toSubmodule_injective ?_
    rw [Subrepresentation.toSubmodule_bot]
    exact (h T.toSubmodule hTW.le fun g _ hx ↦ T.apply_mem_toSubmodule g hx).resolve_right hTW.ne

end Representation
