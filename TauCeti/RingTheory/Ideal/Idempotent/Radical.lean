/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.KrullDimension.Basic

import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalProperties.Reduced
import TauCeti.RingTheory.Ideal.Idempotent.FG

/-!
# Idempotence of radical ideals

In a commutative ring `R` that is integrally closed in an algebraically closed field `K`, every
element has a square root in `R`: its square root in `K` is integral over `R` and therefore
descends to `R`. By `Ideal.IsRadical.isIdempotentElem_of_exists_pow_eq` (with `n = 2`), every
radical ideal of `R` is idempotent.

In particular, the maximal ideal of a valuation domain whose fraction field is algebraically closed
is idempotent.

In a reduced ring of dimension zero, every ideal is radical and idempotent, because the local rings
are fields.

## Main results

* `Ideal.IsRadical.isIdempotentElem_of_isAlgClosed`: every radical ideal of a ring integrally
  closed in an algebraically closed field is idempotent.
* `Ideal.isIdempotentElem_of_isReduced_of_krullDimLE_zero`: every ideal of a reduced ring of
  dimension zero is idempotent.
-/

public section

/-- In a reduced ring of dimension zero, every ideal is idempotent. This can be checked at the
maximal ideals, where the local rings are fields. -/
theorem Ideal.isIdempotentElem_of_isReduced_of_krullDimLE_zero {R : Type*} [CommRing R]
    [IsReduced R] [Ring.KrullDimLE 0 R] (I : Ideal R) : IsIdempotentElem I := by
  refine le_antisymm Ideal.mul_le_left (Ideal.le_of_localization_maximal fun P _ ↦ ?_)
  have : Ring.KrullDimLE 0 (Localization.AtPrime P) :=
    .of_isLocalization P P.mem_minimalPrimes_of_krullDimLE_zero _
  let := (Ring.KrullDimLE.isField_of_isReduced (R := Localization.AtPrime P)).toField
  rw [Ideal.map_mul]
  obtain h | h := Ideal.eq_bot_or_top (I.map (algebraMap R (Localization.AtPrime P))) <;> simp [h]

namespace Ideal.IsRadical

/-- In a ring that is integrally closed in an algebraically closed field `K`, every radical ideal
is idempotent: each of its elements is the square of an element of the ideal. This covers the
maximal ideal of a valuation ring whose fraction field is algebraically closed. -/
theorem isIdempotentElem_of_isAlgClosed {R : Type*} [CommRing R] {I : Ideal R} (hI : I.IsRadical)
    (K : Type*) [Field K] [Algebra R K] [IsIntegrallyClosedIn R K] [IsAlgClosed K] :
    IsIdempotentElem I := by
  refine hI.isIdempotentElem_of_exists_pow_eq (n := 2) le_rfl fun x _ ↦ ?_
  -- A square root of `x` in `K` is integral over `R`, so it is the image of some `c ∈ R`.
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap R K x) two_pos
  obtain ⟨c, rfl⟩ := IsIntegrallyClosedIn.exists_algebraMap_eq_of_isIntegral_pow (R := R) two_pos
    (hy ▸ isIntegral_algebraMap)
  exact ⟨c, IsIntegralClosure.algebraMap_injective R R K (by simpa using hy)⟩

end Ideal.IsRadical
