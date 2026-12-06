/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.HopkinsLevitzki

/-!
# Artinian quotients of a noetherian ring

A noetherian ring is Artinian exactly when it has Krull dimension zero. So, for an ideal `I` of a
noetherian ring `A`, the quotient `A ⧸ I` is an Artinian ring exactly when every minimal prime over
`I` is maximal, which depends only on the radical of `I`
(`Ideal.isArtinianRing_quotient_iff_of_radical_eq`). In particular, if `A ⧸ I` is Artinian, then
so is `A ⧸ I ^ n` for every `n` (`Ideal.isArtinianRing_quotient_pow`); with
`TauCeti.isFiniteLength_of_isTorsionBySet`, a finitely generated `A`-module killed by a power of
`I` then has finite length.

## Main results

* `Ideal.isArtinianRing_quotient_iff_of_radical_eq`: over a noetherian ring, whether the quotient
  by an ideal is Artinian depends only on the radical of the ideal.

## Main instances

* `Ideal.isArtinianRing_quotient_pow`: over a noetherian ring, if `A ⧸ I` is Artinian, then so is
  `A ⧸ I ^ n`.

## References

* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Addison-Wesley, 1969,
  Theorem 8.5.
-/

public section

namespace Ideal

variable {A : Type*} [CommRing A] [IsNoetherianRing A]

/-- Over a noetherian ring, whether the quotient by an ideal is an Artinian ring depends only on
the radical of the ideal: either way it says that every minimal prime over the ideal is maximal. -/
theorem isArtinianRing_quotient_iff_of_radical_eq {I J : Ideal A} (h : I.radical = J.radical) :
    IsArtinianRing (A ⧸ I) ↔ IsArtinianRing (A ⧸ J) := by
  rw [isArtinianRing_iff_krullDimLE_zero, isArtinianRing_iff_krullDimLE_zero,
    krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal,
    krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal, ← radical_minimalPrimes, h,
    radical_minimalPrimes]

/-- Over a noetherian ring, if `A ⧸ I` is an Artinian ring, then so is `A ⧸ I ^ n` for every `n`. -/
instance isArtinianRing_quotient_pow (I : Ideal A) [IsArtinianRing (A ⧸ I)] (n : ℕ) :
    IsArtinianRing (A ⧸ I ^ n) := by
  obtain rfl | hn := eq_or_ne n 0
  · rw [pow_zero, one_eq_top]
    exact Ring.isArtinian_of_zero_eq_one (Subsingleton.elim _ _)
  exact (isArtinianRing_quotient_iff_of_radical_eq (radical_pow I hn).symm).mp ‹_›

end Ideal
