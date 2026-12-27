/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Finite quotients pass to quotient rings

A commutative ring `R` has finite quotients (`Ring.HasFiniteQuotients R`) when `R ⧸ I` is finite
for every nonzero ideal `I`. This property passes along surjective ring homomorphisms `R → S`: a
nonzero ideal `I` of `S` pulls back to an ideal of `R` strictly containing the kernel, hence
nonzero, and `S ⧸ I` is a quotient of `R` by that pullback. In particular it is invariant under
ring isomorphisms, which transports it, for instance, from the power series ring `𝔽_q⟦X⟧` to the
completed group algebra `𝔽_q[[ℤ_p]]`.

## Main results

* `Ring.HasFiniteQuotients.of_surjective`: finite quotients pass along a surjective ring
  homomorphism.
-/

public section

namespace Ring.HasFiniteQuotients

/-- **Finite quotients pass to quotient rings.** If `R` has finite quotients and `f : R →+* S` is
surjective, then `S` has finite quotients. -/
theorem of_surjective {R S : Type*} [CommRing R] [CommRing S] [Ring.HasFiniteQuotients R]
    (f : R →+* S) (hf : Function.Surjective f) : Ring.HasFiniteQuotients S where
  finiteQuotient {I} hI := by
    have hI' : I.comap f ≠ ⊥ := (Ideal.eq_bot_of_comap_eq_bot' hf).mt hI
    have := finiteQuotient hI'
    exact Finite.of_surjective _ (Ideal.quotientMap_surjective (H := le_rfl) hf)

end Ring.HasFiniteQuotients
