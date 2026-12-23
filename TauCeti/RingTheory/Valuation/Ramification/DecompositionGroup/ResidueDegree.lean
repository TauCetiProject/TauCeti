/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots

/-!
# Comparing Frobenius degrees on residue fields

Adapted from the Frobenius multiplication in `New.GaloisRep.Attached.local_global_of_eigencharacter`
in `src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open Polynomial

namespace TauCeti

variable {A k : Type*} [CommRing A] [Field k] (res : A →+* k)

/-- Two power maps on the image of a surjection to an infinite field agree only if their
exponents agree. -/
theorem eq_of_residue_pow_eq [Infinite k] (hres : Function.Surjective res) {a b : ℕ}
    (h : ∀ x, res x ^ a = res x ^ b) : a = b := by
  have hp : (Polynomial.X : k[X]) ^ a = Polynomial.X ^ b := by
    apply Polynomial.funext
    intro y
    obtain ⟨x, rfl⟩ := hres y
    simpa using h x
  simpa using congrArg Polynomial.natDegree hp

end TauCeti
