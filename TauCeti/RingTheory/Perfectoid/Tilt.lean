/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Perfection
public import TauCeti.FieldTheory.Perfect

/-!
# Mathlib's tilt of a valued field is a perfect fraction field

For a field `K` with a valuation `v : K → ℝ≥0`, ring of integers `O` and `v p ≠ 1`, Mathlib's tilt
`Tilt K v O hv p` is defined as the fraction field `FractionRing (PreTilt O p)` of the perfection
`PreTilt O p` of `O ⧸ p`, but only its `Field` structure is exported. This file records the
structure the definition carries: `Tilt K v O hv p` is a `PreTilt O p`-algebra and a fraction field
of `PreTilt O p`. Since `PreTilt O p` is perfect of characteristic `p`, so is its fraction field.

These instances let Mathlib's tilt be compared with other models of the tilt through the universal
property of fraction fields (`IsFractionRing.ringEquivOfRingEquiv`), and give the `p`-power roots
`(frobeniusEquiv (Tilt K v O hv p) p).symm^[n] x` of its elements.

Both `Fact (v p ≠ 1)`, which Mathlib's `Tilt` takes, and `Fact ¬IsUnit (p : O)`, which the ring
structure of `PreTilt O p` takes, are assumed; each follows from the other given `hv`.

## Main results

* `Tilt.instAlgebra`, `Tilt.instIsFractionRing`: `Tilt K v O hv p` is a fraction field of
  `PreTilt O p`.
* `Tilt.instCharP`, `Tilt.instPerfectRing`: `Tilt K v O hv p` is perfect of characteristic `p`.

## References

* P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012), Lemma 3.4.
-/

public section

open scoped NNReal

namespace Tilt

variable (K : Type*) [Field K] (v : Valuation K ℝ≥0) (O : Type*) [CommRing O] [Algebra O K]
  (hv : v.Integers O) (p : ℕ) [Fact p.Prime] [Fact (v p ≠ 1)] [Fact ¬IsUnit (p : O)]

/-- Mathlib's tilt `Tilt K v O hv p` is, by definition, the fraction field of `PreTilt O p`; this is
the algebra structure of the fraction field. -/
noncomputable instance instAlgebra : Algebra (PreTilt O p) (Tilt K v O hv p) :=
  inferInstanceAs (Algebra (PreTilt O p) (FractionRing (PreTilt O p)))

/-- Mathlib's tilt `Tilt K v O hv p` is a fraction field of `PreTilt O p`. -/
instance instIsFractionRing : IsFractionRing (PreTilt O p) (Tilt K v O hv p) :=
  inferInstanceAs (IsFractionRing (PreTilt O p) (FractionRing (PreTilt O p)))

/-- Mathlib's tilt has characteristic `p`, as `PreTilt O p` embeds in it. -/
instance instCharP : CharP (Tilt K v O hv p) p :=
  IsFractionRing.charP_of_isFractionRing (PreTilt O p) p

/-- **Mathlib's tilt is perfect**, as the fraction field of the perfect ring `PreTilt O p`. -/
instance instPerfectRing : PerfectRing (Tilt K v O hv p) p :=
  IsFractionRing.perfectRing (PreTilt O p) p

end Tilt
