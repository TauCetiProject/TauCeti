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

An endomorphism of a characteristic-`p` domain that fixes the image under a residue map to a
nontrivial ring fixes each Frobenius-fixed field of constants and its Witt vectors.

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
  let S := frobeniusFixedSubring A p d
  let : Field S := (isField_frobeniusFixedSubring (A := A) (p := p) hd).toField
  have hfixed (a : S) : f (a : A) = (a : A) := by
    have hfa : f (a : A) ∈ S := by
      apply mem_frobeniusFixedSubring.2
      rw [← map_pow, mem_frobeniusFixedSubring.1 a.property]
    let b : S := ⟨f a, hfa⟩
    have heq : b = a := (r.comp S.subtype).injective <|
      DFunLike.congr_fun hr (a : A)
    exact congrArg Subtype.val heq
  ext i
  simpa only [map_coeff, Subring.subtype_apply] using hfixed (w.coeff i)

end WittVector
