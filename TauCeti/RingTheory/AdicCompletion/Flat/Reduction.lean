/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# Flatness of the finite reductions of a completed algebra

Let `I` be a finitely generated ideal of `A` and `T` an `A`-algebra. The reductions of `T` and of
its completion along `I T` modulo each power of `I` agree, so one is flat over `A ⧸ I ^ n` when the
other is.

## Main results

* `Ideal.FG.flat_quotient_of_flat_quotient`: completion preserves flatness modulo `I ^ n`.
-/

public section

open scoped TensorProduct

variable {A T : Type*} [CommRing A] [CommRing T] [Algebra A T]

/-- Completing along a finitely generated ideal preserves flatness of the reductions
modulo its powers, since these reductions do not change. -/
theorem Ideal.FG.flat_quotient_of_flat_quotient {I : Ideal A} (hI : I.FG)
    {n : ℕ} (hflat : Module.Flat (A ⧸ I ^ n) ((A ⧸ I ^ n) ⊗[A] T)) :
    Module.Flat (A ⧸ I ^ n)
      ((A ⧸ I ^ n) ⊗[A] AdicCompletion (I.map (algebraMap A T)) T) := by
  exact Module.Flat.of_linearEquiv (LinearEquiv.extendScalarsOfSurjective
    (Ideal.Quotient.mk_surjective (I := I ^ n))
    ((TensorProduct.quotTensorEquivQuotSMul _ _).trans
      ((AdicCompletion.quotientPowSMulTopEquiv hI n).trans
        (TensorProduct.quotTensorEquivQuotSMul T _).symm)))
