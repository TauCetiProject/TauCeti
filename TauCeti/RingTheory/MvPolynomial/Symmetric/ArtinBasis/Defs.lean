/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Pi

/-!
# Artin exponents

The bounded exponent tuples indexing the Artin monomial basis.
-/

public section

namespace TauCeti

variable (n : ℕ)

/-- The exponent tuples of the Artin monomials, with `0 ≤ a i < n - i`. -/
abbrev ArtinExponent (n : ℕ) := (i : Fin n) → Fin (n - i.val)

/-- The zero exponent tuple is an Artin exponent for every strand count. -/
instance : Nonempty (ArtinExponent n) :=
  ⟨fun i => ⟨0, Nat.sub_pos_of_lt i.isLt⟩⟩

end TauCeti
