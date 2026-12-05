/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.RingTheory.DeltaRing.Basic

import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-!
# Frobenius lifts on polynomial rings

Let `σ` be a Frobenius lift on a commutative ring `A`, that is `σ a ≡ a ^ p` modulo `p`, and let
`g ∈ A[X]` with `g ≡ X ^ p` modulo `p`. Then the ring endomorphism of `A[X]` that applies `σ` to
the coefficients and substitutes `g` for `X` is again a Frobenius lift
(`TauCeti.DeltaRing.IsFrobeniusLift.polynomial`). The standard choice is `g = X ^ p`; over
`W(k)` with the Witt-vector Frobenius it is the Frobenius lift of the affine line whose
compatible points are the Teichmüller representatives. Other choices such as `g = X ^ p + p` give
Frobenius lifts with different compatible points.

Since both sides of the congruence `φ f ≡ f ^ p` modulo `p` are additive and multiplicative modulo
`p` in `f`, it suffices to check it on the constants and on `X`, which generate `A[X]` as a ring.
-/

public section

open Polynomial

namespace TauCeti.DeltaRing

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]

/-- If `σ` is a Frobenius lift on `A` and `g ≡ X ^ p` modulo `p`, then `∑ aₙ Xⁿ ↦ ∑ σ(aₙ) gⁿ` is a
Frobenius lift on `A[X]`. -/
theorem IsFrobeniusLift.polynomial {σ : A →+* A} (hσ : IsFrobeniusLift p σ) {g : A[X]}
    (hg : (p : A[X]) ∣ g - X ^ p) : IsFrobeniusLift p (eval₂RingHom (C.comp σ) g) := by
  refine isFrobeniusLift_of_closure_eq_top (s := Set.range C ∪ {X}) ?_ _ ?_
  · rw [← algebraMap_eq (R := A), ← Algebra.adjoin_eq_ring_closure, adjoin_X]
    exact Algebra.top_toSubring
  · rintro _ (⟨a, rfl⟩ | rfl)
    · rw [coe_eval₂RingHom, eval₂_C, RingHom.comp_apply]
      simpa only [map_natCast, map_sub, map_pow] using map_dvd C (hσ.dvd_sub_pow a)
    · simpa using hg

end TauCeti.DeltaRing
