/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Finiteness.Ideal
import TauCeti.RingTheory.Ideal.IsPrincipal

/-!
# Finite products of Bézout rings

A finite product of Bézout rings is a Bézout ring, as for principal ideal rings in Mathlib. It is a
domain only when at most one factor is nonzero, so this is a source of Bézout rings with zero
divisors, such as the product `O × O` for a valuation ring `O`.

## Main results

* `Pi.isBezout`: a finite product of Bézout rings is a Bézout ring.
-/

public section

/-- **A finite product of Bézout rings is a Bézout ring.** -/
instance Pi.isBezout {ι : Type*} [Finite ι] {R : ι → Type*} [∀ i, Semiring (R i)]
    [∀ i, IsBezout (R i)] : IsBezout (∀ i, R i) where
  isPrincipal_of_FG I hI := by
    -- `I` is the product of its images in the factors, which are finitely generated
    rw [← Ideal.piOrderIso.symm_apply_apply I]
    exact Ideal.isPrincipal_pi_iff.2 fun i ↦ IsBezout.isPrincipal_of_FG _ (hI.map _)
