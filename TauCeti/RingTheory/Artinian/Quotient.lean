/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Artinian.Ring
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.RingTheory.Length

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

Every prime containing `I` is then minimal over `I`, since `A ⧸ I` has Krull dimension zero
(`Ideal.mem_minimalPrimes_of_krullDimLE_zero_quotient`).

## Main results

* `Ideal.isArtinianRing_quotient_iff_of_radical_eq`: over a noetherian ring, whether the quotient
  by an ideal is Artinian depends only on the radical of the ideal.
* `Ideal.isArtinianRing_quotient_pow_of_fg`: over any commutative ring, if `I` is finitely generated
  and `A ⧸ I` is Artinian, then so is `A ⧸ I ^ n`.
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

/-- Over any commutative ring, if `I` is finitely generated and `A ⧸ I` is an Artinian ring, then so
is `A ⧸ I ^ n` for every `n`: each `I ^ n ⧸ I ^ (n + 1)` is a finitely generated module over
`A ⧸ I`. Over a noetherian ring this is the instance `Ideal.isArtinianRing_quotient_pow`. -/
theorem isArtinianRing_quotient_pow_of_fg {A : Type*} [CommRing A] {I : Ideal A} (hI : I.FG)
    [IsArtinianRing (A ⧸ I)] (n : ℕ) : IsArtinianRing (A ⧸ I ^ n) := by
  have hfin : IsFiniteLength A (A ⧸ I ^ n) := by
    induction n with
    | zero =>
      rw [pow_zero, one_eq_top]
      exact .of_subsingleton
    | succ n ih =>
      let P : Submodule A ↥(I ^ n) := Submodule.comap (Submodule.subtype (I ^ n)) (I ^ (n + 1))
      have : Module.Finite A ↥(I ^ n) := Module.Finite.iff_fg.2 hI.pow
      have hP : IsFiniteLength A (↥(I ^ n) ⧸ P) :=
        TauCeti.isFiniteLength_of_isTorsionBySet (I := I) fun x a ↦ by
          obtain ⟨x, rfl⟩ := P.mkQ_surjective x
          rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          rw [Submodule.mem_comap, pow_succ']
          exact mul_mem_mul a.property x.property
      rw [← Module.length_ne_top_iff] at hP ih ⊢
      rw [TauCeti.length_quotient_eq_length_quotient_comap_subtype_add
        (pow_le_pow_right n.le_succ)]
      exact WithTop.add_ne_top.2 ⟨hP, ih⟩
  have := (isFiniteLength_iff_isNoetherian_isArtinian.1 hfin).2
  exact isArtinian_of_tower A inferInstance

/-- Over a noetherian ring, if `A ⧸ I` is an Artinian ring, then so is `A ⧸ I ^ n` for every `n`. -/
instance isArtinianRing_quotient_pow (I : Ideal A) [IsArtinianRing (A ⧸ I)] (n : ℕ) :
    IsArtinianRing (A ⧸ I ^ n) := by
  obtain rfl | hn := eq_or_ne n 0
  · rw [pow_zero, one_eq_top]
    exact Ring.isArtinian_of_zero_eq_one (Subsingleton.elim _ _)
  exact (isArtinianRing_quotient_iff_of_radical_eq (radical_pow I hn).symm).mp ‹_›

end Ideal
