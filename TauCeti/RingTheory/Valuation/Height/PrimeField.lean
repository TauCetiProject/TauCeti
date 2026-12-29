/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.FieldTheory.KroneckerDimension
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.KrullDimension.Field
import TauCeti.FieldTheory.PrimeField
import TauCeti.RingTheory.DedekindDomain.Prufer
import TauCeti.RingTheory.Valuation.Abhyankar

/-!
# Valuations on fields of finite transcendence degree over the prime field

A valuation on a prime field has height at most one: a valuation subring of `ℚ` contains `ℤ`,
whose localizations at primes are valuation rings of `ℚ` of height at most one, and a valuation
subring of `ZMod p` is everything, since every element is an integer multiple of one, so it has
height zero. Combined with the height bound `ht W ≤ ht (W ∩ k) + trdeg(K / k)` of the Abhyankar
inequality (`ValuationSubring.ringKrullDim_le_ringKrullDim_comap_add`), applied to the prime field
`k` of `K`, this bounds the height of every valuation subring `W` of `K` by the Kronecker dimension
`TauCeti.kroneckerDimension K`, which is `trdeg(K / k)` plus one in characteristic zero. So a
valuation on a field of finite transcendence degree over its prime field has finite height, and so
does a valuation on an extension of finite transcendence degree of such a field, for instance an
algebraic one. Here the prime field of `K` is its smallest subfield `⊥ : Subfield K`, which is (the
image of) `ℚ` or `ZMod p` (`Subfield.bot_eq_of_charZero`, `Subfield.bot_eq_of_zmod_algebra`).

Finite height makes arguments by induction on the height, along the chain of coarsenings,
available for valued fields of finite transcendence degree over their prime field.

## Main results

* `ValuationSubring.ringKrullDim_le_one_rat`: a valuation subring of `ℚ` has height at most one.
* `ValuationSubring.ringKrullDim_le_one_add_toENat_trdeg_rat`: for a field `K` of characteristic
  zero, the height of a valuation subring of `K` is at most `1 + trdeg(K / ℚ)`.
* `ValuationSubring.ringKrullDim_le_one_of_isAlgebraic_rat`: a valuation on an algebraic
  extension of `ℚ` has height at most one.
* `ValuationSubring.ringKrullDim_subfield_bot_le`: a valuation on the prime field of `K` has
  height at most one in characteristic zero and height zero in characteristic `p`.
* `ValuationSubring.ringKrullDim_le_toENat_kroneckerDimension`: the height of a valuation subring
  of `K` is at most the Kronecker dimension of `K`.
* `ValuationSubring.finiteRingKrullDim`: if `K` has finite transcendence degree over its prime
  field, then every valuation subring of `K` has finite height.
* `ValuationSubring.finiteRingKrullDim_of_finTrdeg`: the same holds for every valuation subring of
  an extension `L` of such a field `K` with `L / K` of finite transcendence degree, for instance
  algebraic.

## References

* M. Temkin, *Tame distillation and desingularization by p-alterations*, Ann. of Math. 186
  (2017), 97–126, proof of Theorem 2.6.6.
-/

public section

namespace ValuationSubring

variable {K : Type*} [Field K]

/-- **Valuations on `ℚ` have height at most one.** A valuation subring of `ℚ` contains `ℤ`, so it
is `ℚ` or the localization of `ℤ` at a prime number. -/
theorem ringKrullDim_le_one_rat (A : ValuationSubring ℚ) : ringKrullDim A ≤ 1 :=
  A.ringKrullDim_le_one_of_isDedekindDomain (R := ℤ) fun n ↦ by simp

/-- **The height bound in characteristic zero.** The height of a valuation subring of a field `K`
of characteristic zero is at most `1 + trdeg(K / ℚ)`. -/
theorem ringKrullDim_le_one_add_toENat_trdeg_rat [Algebra ℚ K] (W : ValuationSubring K) :
    ringKrullDim W ≤ 1 + (Algebra.trdeg ℚ K).toENat :=
  W.ringKrullDim_le_ringKrullDim_comap_add.trans (add_le_add_left (ringKrullDim_le_one_rat _) _)

/-- **Valuations on algebraic extensions of `ℚ` have height at most one**, for instance on number
fields and on an algebraic closure of `ℚ`. -/
theorem ringKrullDim_le_one_of_isAlgebraic_rat [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
    (W : ValuationSubring K) : ringKrullDim W ≤ 1 := by
  simpa [trdeg_eq_zero] using W.ringKrullDim_le_one_add_toENat_trdeg_rat

/-- **Valuations on the prime field.** A valuation on the prime field `⊥ : Subfield K` has
height at most one in characteristic zero, where the prime field is (the image of) `ℚ`, and height
zero in characteristic `p`, where it consists of integer multiples of one, so its only valuation
subring is the whole field. -/
theorem ringKrullDim_subfield_bot_le (A : ValuationSubring (⊥ : Subfield K)) :
    ringKrullDim A ≤ if ringChar K = 0 then 1 else 0 := by
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | hp
  · -- In characteristic `p`, every element of the prime field is the image of an integer.
    have := Fact.mk hp
    have hA : A = ⊤ := _root_.eq_top_iff.mpr fun x _ ↦ by
      obtain ⟨n, hn⟩ := (mem_bot_iff_intCast (ringChar K) K).mp x.property
      have hx : x = (n : (⊥ : Subfield K)) := Subtype.ext <| by simp [hn]
      exact hx ▸ intCast_mem A n
    rw [ite_eq_right hp.ne_zero, hA, ringKrullDim_eq_zero_of_field]
  · -- In characteristic zero, the prime field is algebraic over `ℚ`, being its image.
    have := (CharP.ringChar_zero_iff_CharZero K).mp hp
    have : Algebra.IsIntegral ℚ (⊥ : Subfield K) :=
      Algebra.isIntegral_of_surjective (TauCeti.algebraMap_rat_bot_surjective K)
    have : Algebra.IsAlgebraic ℚ (⊥ : Subfield K) := Algebra.IsIntegral.isAlgebraic
    rw [ite_eq_left hp]
    exact A.ringKrullDim_le_one_of_isAlgebraic_rat

/-- **The height bound over the prime field.** The height of a valuation subring of `K` is at most
the Kronecker dimension of `K`, that is, `trdeg(K / k)` plus one in characteristic zero, where
`k = ⊥ : Subfield K` is the prime field of `K`. -/
theorem ringKrullDim_le_toENat_kroneckerDimension (W : ValuationSubring K) :
    ringKrullDim W ≤ (TauCeti.kroneckerDimension K).toENat := by
  refine (W.ringKrullDim_le_ringKrullDim_comap_add (K := (⊥ : Subfield K))).trans ?_
  rw [TauCeti.kroneckerDimension_def, map_add, add_comm, WithBot.coe_add]
  gcongr
  refine (ringKrullDim_subfield_bot_le _).trans_eq ?_
  split_ifs <;> simp

/-- A valuation subring of a field of finite Kronecker dimension has finite height, at most the
Kronecker dimension (`ValuationSubring.ringKrullDim_le_toENat_kroneckerDimension`). -/
theorem finiteRingKrullDim_of_kroneckerDimension_lt_aleph0
    (h : TauCeti.kroneckerDimension K < Cardinal.aleph0) (W : ValuationSubring K) :
    FiniteRingKrullDim W :=
  finiteRingKrullDim_iff_ne_bot_and_top.mpr
    ⟨ne_bot_of_le_ne_bot WithBot.zero_ne_bot ringKrullDim_nonneg_of_nontrivial,
      ne_top_of_le_ne_top (WithBot.coe_eq_top.not.mpr (Cardinal.toENat_ne_top.mpr h))
        W.ringKrullDim_le_toENat_kroneckerDimension⟩

variable (K) in
/-- A field of finite transcendence degree over its prime field has finite Kronecker dimension. -/
private theorem kroneckerDimension_lt_aleph0 [FinTrdeg (⊥ : Subfield K) K] :
    TauCeti.kroneckerDimension K < Cardinal.aleph0 := by
  rw [TauCeti.kroneckerDimension_def]
  exact Cardinal.add_lt_aleph0 (trdeg_lt_aleph0 _ _)
    (by split_ifs <;> simp [Cardinal.one_lt_aleph0, Cardinal.aleph0_pos])

/-- **Valuations of finite height.** If `K` has finite transcendence degree over its prime field,
then every valuation subring of `K` has finite height, at most the Kronecker dimension of `K`
(`ValuationSubring.ringKrullDim_le_toENat_kroneckerDimension`). -/
instance finiteRingKrullDim [FinTrdeg (⊥ : Subfield K) K] (W : ValuationSubring K) :
    FiniteRingKrullDim W :=
  finiteRingKrullDim_of_kroneckerDimension_lt_aleph0 (kroneckerDimension_lt_aleph0 K) W

variable (K) in
/-- **Valuations of finite height on extensions.** If `K` has finite transcendence degree over its
prime field and `L / K` has finite transcendence degree, for instance if `L / K` is algebraic,
then every valuation subring of `L` has finite height. This is not an instance, since `K` cannot be
inferred from the goal. -/
theorem finiteRingKrullDim_of_finTrdeg {L : Type*} [Field L] [Algebra K L]
    [FinTrdeg (⊥ : Subfield K) K] [FinTrdeg K L] (W : ValuationSubring L) :
    FiniteRingKrullDim W := by
  refine finiteRingKrullDim_of_kroneckerDimension_lt_aleph0 ?_ W
  rw [← Cardinal.lift_lt_aleph0, ← TauCeti.lift_kroneckerDimension_add_lift_trdeg K L]
  exact Cardinal.add_lt_aleph0 (Cardinal.lift_lt_aleph0.mpr (kroneckerDimension_lt_aleph0 K))
    (Cardinal.lift_lt_aleph0.mpr (trdeg_lt_aleph0 _ _))

end ValuationSubring
