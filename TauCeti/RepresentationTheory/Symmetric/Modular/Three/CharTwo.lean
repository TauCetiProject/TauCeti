/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Standard
import TauCeti.RepresentationTheory.Symmetric.Three.Irreducible

/-!
# Simple representations of S₃ in characteristic two

Over every field of characteristic two, an irreducible representation of S₃ is equivalent to
its trivial line or its two-dimensional standard representation. No algebraic closure or
finite-dimensionality hypothesis is needed. These are the simple-module representatives for
the integral composition-multiplicity coordinates of the exact Grothendieck group.

This is the classification in characteristic other than three
(`Representation.IsIrreducible.nonempty_equiv_trivial_or_sign_or_standard_perm_fin_three`), since
the sign character is trivial in characteristic two.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Part III, §14.
-/

public section

namespace TauCeti

open Representation

universe u v

variable {k : Type u} [Field k] [CharP k 2]
  {V : Type v} [AddCommGroup V] [Module k V]

/-- Every irreducible S₃ representation in characteristic two is equivalent to the trivial
line or the standard representation. The coefficient field need not be algebraically closed,
and the representation need not be assumed finite-dimensional. -/
theorem _root_.Representation.IsIrreducible.nonempty_equiv_trivial_or_standard_perm_fin_three
    {ρ : Representation k (Equiv.Perm (Fin 3)) V} (hρ : ρ.IsIrreducible) :
    Nonempty (ρ.Equiv (trivial k (Equiv.Perm (Fin 3)) k)) ∨
      Nonempty (ρ.Equiv (standardRepresentation k (Fin 3))) := by
  have h := hρ.nonempty_equiv_trivial_or_sign_or_standard_perm_fin_three
    (CharP.cast_ne_zero_of_ne_of_prime k Nat.prime_three (by decide : 2 ≠ 3))
  rw [signLinearCharacter_eq_one, ofLinearCharacter_one] at h
  tauto

end TauCeti
