/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Maps

/-!
# Principal ideals and their preimages

For a ring homomorphism `f` into a commutative semiring, the principal ideal `(a)` lies in the
preimage of the principal ideal `(b)` exactly when `b ∣ f a`
(`Ideal.span_singleton_le_comap_span_singleton_iff`). This inclusion is the hypothesis of
`Ideal.quotientMap`, so `f` induces a map `R ⧸ (a) → S ⧸ (b)` whenever `b ∣ f a`. For instance, a
field extension `F → F'` applied to coefficients induces `F[t]/(p) → F'[t]/(q)` for every factor
`q` of the image of `p`.

For `b = f a` the inclusion holds over any semiring `S`
(`Ideal.span_singleton_le_comap_span_singleton`).
-/

public section

namespace Ideal

/-- The principal ideal `(a)` lies in the preimage of the principal ideal `(b)` under a ring
homomorphism `f` into a commutative semiring exactly when `b ∣ f a`. This is the inclusion needed
to form `Ideal.quotientMap (span {b}) f`, inducing `R ⧸ (a) → S ⧸ (b)`. -/
theorem span_singleton_le_comap_span_singleton_iff {R S F : Type*} [Semiring R] [CommSemiring S]
    [FunLike F R S] [RingHomClass F R S] {f : F} {a : R} {b : S} :
    span {a} ≤ (span {b}).comap f ↔ b ∣ f a := by
  rw [span_singleton_le_iff_mem, mem_comap, mem_span_singleton]

end Ideal
