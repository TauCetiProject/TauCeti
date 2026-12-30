/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Irreducible.CentralIdempotent
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Separation by irreducible representations

For a finite group whose order is nonzero in the coefficient field,
`TauCeti.exists_isIrreducible_apply_ne_one` detects any nonidentity element by an irreducible
representation on a coordinate space, independently of the universe of the group.
-/

public section

namespace TauCeti

variable {G : Type*} [Group G]

/-- Over a field in which the group order is nonzero, the irreducible representations of
a finite group separate every nonidentity element from the identity. -/
theorem exists_isIrreducible_apply_ne_one (k : Type*) [Field k]
    [NeZero (Nat.card G : k)] {g : G} (hg : g ≠ 1) :
    ∃ (n : ℕ) (ρ : Representation k G (Fin n → k)), ρ.IsIrreducible ∧ ρ g ≠ 1 := by
  have : Finite G := finite_of_natCast_card_ne_zero (NeZero.ne (Nat.card G : k))
  by_contra! h
  apply hg
  apply MonoidAlgebra.of_injective (R := k)
  refine MonoidAlgebra.eq_of_forall_asAlgebraHom_eq fun n ρ hρ ↦ ?_
  rw [Representation.asAlgebraHom_of, Representation.asAlgebraHom_of, map_one, h n ρ hρ]

end TauCeti
