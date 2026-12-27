/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Basic

/-!
# Derivations vanish on idempotents

Every derivation of a commutative semiring into a cancellative additive commutative monoid
kills its idempotents: differentiating `e = e²` gives `D e = e • D e + e • D e`, and
multiplying by `e` then shows `e • D e = 0`.

For a commutative ring, an idempotent is locally constant on the spectrum, so its differential
vanishes. For an affine group, this says that a tangent vector at the identity does not see the
other connected components.
-/

public section

namespace Derivation

variable {R A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
variable [AddCancelCommMonoid M] [Module A M] [Module R M]

/-- A derivation vanishes on every idempotent. This is not a `simp` lemma: its left-hand side
matches the value of every derivation, and `simp` would try to prove each argument idempotent. -/
theorem apply_eq_zero_of_isIdempotentElem (D : Derivation R A M) {e : A}
    (he : IsIdempotentElem e) : D e = 0 := by
  have := D.leibniz e e
  grind [smul_add, smul_smul, he.eq]

end Derivation
