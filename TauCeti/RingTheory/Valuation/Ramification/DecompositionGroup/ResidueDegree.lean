/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Ring.Action.Basic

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

variable {G A k : Type*} [Group G] [CommRing A] [Field k] [MulSemiringAction G A]
    (res : A →+* k)

/-- If `s⁻¹` acts on reductions by the `a`-power map and `t⁻¹` by the `b`-power map, then
`(s * t ^ n)⁻¹` acts by the `a * b ^ n`-power map. -/
theorem residue_inv_mul_pow_eq {s t : G} {a b : ℕ}
    (hs : ∀ x, res (s⁻¹ • x) = res x ^ a) (ht : ∀ x, res (t⁻¹ • x) = res x ^ b)
    (n : ℕ) (x : A) : res ((s * t ^ n)⁻¹ • x) = res x ^ (a * b ^ n) := by
  have hp (m : ℕ) (y : A) : res (t⁻¹ ^ m • y) = res y ^ (b ^ m) := by
    induction m generalizing y with
    | zero => simp
    | succ m ih => rw [pow_succ, mul_smul, ih, ht, ← pow_mul, pow_succ, mul_comm b]
  rw [mul_inv_rev, ← inv_pow, mul_smul, hp, hs, ← pow_mul]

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
