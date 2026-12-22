/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.Ideal.Quotient.PowTransition

/-!
# When reduction between ideal quotients reflects units

The Jacobson radical of an ideal is the preimage of the Jacobson radical of its quotient ring.
Thus the reduction map between two ideal quotients is local precisely when the larger ideal
lies in the Jacobson radical of the smaller one. This can be used to count invertible
matrices under reduction without separately describing their inverses. Unlike a nilpotent-kernel
criterion, it also applies to the residue map of a local domain with nonzero maximal ideal.
-/

public section

/-- The preimage of the Jacobson radical of `R ⧸ J` is the Jacobson radical of `J`. -/
theorem Ideal.comap_ringJacobson_quotient_mk {R : Type*} [Ring R] (J : Ideal R) [J.IsTwoSided] :
    (Ring.jacobson (R ⧸ J)).comap (Quotient.mk J) = J.jacobson := by
  rw [← Ideal.jacobson_bot, Ideal.comap_jacobson_of_surjective Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, mk_ker]

namespace Ideal.Quotient

/-- Reduction from `R/J` to `R/I` reflects units exactly when `I` is contained in the
Jacobson radical of `J`. -/
theorem isLocalHom_factor_iff {R : Type*} [CommRing R] {I J : Ideal R} (h : J ≤ I) :
    IsLocalHom (factor h) ↔ I ≤ J.jacobson := by
  rw [RingHom.isLocalHom_iff_ker_le_jacobson (factor_surjective h), factor_ker,
    Ideal.map_le_iff_le_comap, Ideal.comap_ringJacobson_quotient_mk]

end Ideal.Quotient
