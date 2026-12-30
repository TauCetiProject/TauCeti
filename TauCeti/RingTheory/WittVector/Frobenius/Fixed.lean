/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CharP.Frobenius.Fixed
public import Mathlib.RingTheory.WittVector.Basic

/-!
# The residue detects the action on Witt vectors of Frobenius-fixed constants

An endomorphism of a characteristic-`p` domain that is trivial after a residue map to a nontrivial
ring fixes the Witt vectors of each Frobenius-fixed field of constants. This is the coordinatewise
form of `TauCeti.map_eq_of_mem_frobeniusFixedSubring_of_residue_comp_eq`.

The Witt vectors of these finite fields are the scalars that occur as ratios of crystalline periods.
A group element acting trivially on the residue ring therefore fixes those scalars, which is what
makes the operators it induces on periods linear over them.

Adapted from the scalar-fixing step of New.Period.IsWeilPair.smul_eq_of_fixed_nearOne in the
community Riemann Hypothesis repository at bc0e48a9c6 (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace WittVector

open TauCeti

variable (p : ℕ) [Fact p.Prime] {A k : Type*} [CommRing A] [IsDomain A] [CharP A p]
  [CommRing k] [Nontrivial k]

/-- An endomorphism acting trivially after a residue map fixes the Witt vectors of every
Frobenius-fixed field of constants in the domain. -/
theorem map_frobeniusFixedSubring_eq_of_residue_comp_eq (r : A →+* k) (f : A →+* A)
    (hr : r.comp f = r) {d : ℕ} (hd : d ≠ 0)
    (w : WittVector p (frobeniusFixedSubring A p d)) :
    map f (map (frobeniusFixedSubring A p d).subtype w) =
      map (frobeniusFixedSubring A p d).subtype w := by
  ext i
  simpa only [map_coeff, Subring.subtype_apply] using
    map_eq_of_mem_frobeniusFixedSubring_of_residue_comp_eq r f hr hd (w.coeff i).property

end WittVector
