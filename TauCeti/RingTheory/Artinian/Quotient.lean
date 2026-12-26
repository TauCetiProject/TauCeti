/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Artinian.Ring

/-!
# Artinian quotients of a noetherian ring

A noetherian ring is Artinian exactly when it has Krull dimension zero. So, for an ideal `I` of a
noetherian ring `A`, the quotient `A ⧸ I` is an Artinian ring exactly when every minimal prime over
`I` is maximal, which depends only on the radical of `I`
(`Ideal.isArtinianRing_quotient_iff_of_radical_eq`). In particular, if `A ⧸ I` is Artinian, then
so is `A ⧸ I ^ n` for every `n` (`Ideal.isArtinianRing_quotient_pow`); with
`TauCeti.isFiniteLength_of_isTorsionBySet`, a finitely generated `A`-module killed by a power of
`I` then has finite length.

Over any commutative ring, if `A ⧸ I` is Artinian, its Jacobson radical is nilpotent, so some power
of the Jacobson radical of `I` lies in `I`
(`Ideal.exists_jacobson_pow_le_of_isArtinianRing_quotient`). For a local ring and a proper ideal
`I`, this is Mathlib's `IsLocalRing.exists_maximalIdeal_pow_le_of_isArtinianRing_quotient`.

Every prime containing `I` is then minimal over `I`, since primes of a zero-dimensional ring,
such as an Artinian ring, are both minimal and maximal
(`Ideal.mem_minimalPrimes_of_krullDimLE_zero_quotient`).

## Main results

* `Ideal.isArtinianRing_quotient_iff_of_radical_eq`: over a noetherian ring, whether the quotient
  by an ideal is Artinian depends only on the radical of the ideal.
* `Ideal.exists_jacobson_pow_le_of_isArtinianRing_quotient`: if `A ⧸ I` is Artinian, some power of
  the Jacobson radical of `I` lies in `I`.

## Main instances

* `Ideal.isArtinianRing_quotient_pow`: over a noetherian ring, if `A ⧸ I` is Artinian, then so is
  `A ⧸ I ^ n`.

## References

* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Addison-Wesley, 1969,
  Theorem 8.5.
-/

public section

namespace Ideal

variable {A : Type*} [CommRing A]

/-- If `A ⧸ I` has Krull dimension zero, for instance if it is Artinian, every prime containing
`I` is minimal over `I`. -/
theorem mem_minimalPrimes_of_krullDimLE_zero_quotient {I p : Ideal A}
    [Ring.KrullDimLE 0 (A ⧸ I)] [p.IsPrime] (hIp : I ≤ p) : p ∈ I.minimalPrimes := by
  have : (p.map (Quotient.mk I)).IsPrime := isPrime_map_quotientMk_of_isPrime hIp
  rw [minimalPrimes_eq_comap]
  exact ⟨p.map (Quotient.mk I), mem_minimalPrimes_of_krullDimLE_zero _, comap_map_mk hIp⟩

/-- If `A ⧸ I` is an Artinian ring, then some power of the Jacobson radical of `I` lies in `I`: the
Jacobson radical of an Artinian ring is nilpotent. -/
theorem exists_jacobson_pow_le_of_isArtinianRing_quotient (I : Ideal A) [IsArtinianRing (A ⧸ I)] :
    ∃ n : ℕ, I.jacobson ^ n ≤ I := by
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson (A ⧸ I)
  refine ⟨n, ?_⟩
  -- The Jacobson radical of `I` maps onto the Jacobson radical of `A ⧸ I`.
  have hmap : I.jacobson.map (Quotient.mk I) = Ring.jacobson (A ⧸ I) := by
    rw [map_jacobson_of_surjective Quotient.mk_surjective (by rw [mk_ker]), map_quotient_self,
      jacobson_bot]
  have h0 : (I.jacobson ^ n).map (Quotient.mk I) = ⊥ := by
    rw [Ideal.map_pow, hmap, ← zero_eq_bot, hn]
  rwa [map_eq_bot_iff_le_ker, mk_ker] at h0

variable [IsNoetherianRing A]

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
