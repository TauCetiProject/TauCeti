/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.FieldTheory.PrimeField
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.KrullDimension.Field
import TauCeti.RingTheory.DedekindDomain.Prufer
import TauCeti.RingTheory.Valuation.Abhyankar

/-!
# Valuations on fields of finite transcendence degree over the prime field

A valuation on a prime field has height at most one: a valuation subring of `ℚ` contains `ℤ`,
whose localizations at primes are valuation rings of `ℚ` of height at most one, and a valuation
subring of `ZMod p` is everything, since every element is a sum of ones. Combined with the height
bound `ht W ≤ ht (W ∩ k) + trdeg(K / k)` of the Abhyankar inequality
(`ValuationSubring.ringKrullDim_le_ringKrullDim_comap_add`), applied to the prime field `k` of `K`,
this bounds the height of every valuation subring `W` of `K` by `1 + trdeg(K / k)`. So a valuation
on a field of finite transcendence degree over its prime field has finite height, and so does a
valuation on an algebraic extension of such a field, which has the same transcendence degree.
Here the prime field of `K` is its smallest subfield `⊥ : Subfield K`, which is (the image of) `ℚ`
or `ZMod p` (`Subfield.bot_eq_of_charZero`, `Subfield.bot_eq_of_zmod_algebra`).

Finite height makes arguments by induction on the height, along the chain of coarsenings,
available for valued fields of finite transcendence degree over their prime field.

## Main results

* `ValuationSubring.ringKrullDim_le_one_rat`: a valuation subring of `ℚ` has height at most one.
* `ValuationSubring.ringKrullDim_le_one_add_toENat_trdeg_rat`: for a field `K` of characteristic
  zero, the height of a valuation subring of `K` is at most `1 + trdeg(K / ℚ)`.
* `ValuationSubring.ringKrullDim_le_one_of_isAlgebraic_rat`: a valuation on an algebraic
  extension of `ℚ` has height at most one.
* `ValuationSubring.ringKrullDim_le_one_subfield_bot`: a valuation on the prime field of `K` has
  height at most one.
* `ValuationSubring.ringKrullDim_le_one_add_toENat_trdeg`: the height of a valuation subring of `K`
  is at most `1 + trdeg(K / k)` for the prime field `k` of `K`.
* `ValuationSubring.finiteRingKrullDim`: if `K` has finite transcendence degree over its prime
  field, then every valuation subring of `K` has finite height.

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

/-- **Valuations on the prime field have height at most one.** In characteristic zero the prime
field `⊥ : Subfield K` is (the image of) `ℚ`; in characteristic `p` it consists of sums of ones,
so its only valuation subring is the whole field, of height zero. -/
theorem ringKrullDim_le_one_subfield_bot (A : ValuationSubring (⊥ : Subfield K)) :
    ringKrullDim A ≤ 1 := by
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | hp
  · -- In characteristic `p`, every element of the prime field is the image of a natural number.
    have := Fact.mk hp
    let := ZMod.algebra K (ringChar K)
    have hA : A = ⊤ := _root_.eq_top_iff.mpr fun x _ ↦ by
      obtain ⟨z, hz⟩ := (Subfield.bot_eq_of_zmod_algebra (ringChar K)).le x.property
      obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective z
      have hx : x = (n : (⊥ : Subfield K)) := Subtype.ext <| by simp [← hz]
      exact hx ▸ natCast_mem A _
    rw [hA, ringKrullDim_eq_zero_of_field]
    exact zero_le_one
  · -- In characteristic zero, the prime field is algebraic over `ℚ`, being its image.
    have := (CharP.ringChar_zero_iff_CharZero K).mp hp
    have : Algebra.IsAlgebraic ℚ (⊥ : Subfield K) := ⟨fun x ↦ by
      obtain ⟨q, hq⟩ := Subfield.bot_eq_of_charZero.le x.property
      have hx : x = algebraMap ℚ (⊥ : Subfield K) q := Subtype.ext <| by simp [← hq]
      exact hx ▸ isAlgebraic_algebraMap q⟩
    exact A.ringKrullDim_le_one_of_isAlgebraic_rat

/-- **The height bound over the prime field.** The height of a valuation subring of `K` is at most
`1 + trdeg(K / k)`, where `k = ⊥ : Subfield K` is the prime field of `K`. -/
theorem ringKrullDim_le_one_add_toENat_trdeg (W : ValuationSubring K) :
    ringKrullDim W ≤ 1 + (Algebra.trdeg (⊥ : Subfield K) K).toENat :=
  W.ringKrullDim_le_ringKrullDim_comap_add.trans
    (add_le_add_left (ringKrullDim_le_one_subfield_bot _) _)

/-- **Valuations of finite height.** If `K` has finite transcendence degree over its prime field,
then every valuation subring of `K` has finite height, at most `1 + trdeg(K / k)`
(`ValuationSubring.ringKrullDim_le_one_add_toENat_trdeg`). An algebraic extension of such a field
again has finite transcendence degree over its prime field. -/
instance finiteRingKrullDim [FinTrdeg (⊥ : Subfield K) K] (W : ValuationSubring K) :
    FiniteRingKrullDim W := by
  have htop : ((1 + (Algebra.trdeg (⊥ : Subfield K) K).toENat : ℕ∞) : WithBot ℕ∞) ≠ ⊤ :=
    WithBot.coe_eq_top.not.mpr <| WithTop.add_ne_top.mpr
      ⟨ENat.one_ne_top, (Cardinal.toENat_lt_top.mpr (finTrdeg_iff_trdeg.mp ‹_›)).ne⟩
  exact finiteRingKrullDim_iff_ne_bot_and_top.mpr
    ⟨ne_bot_of_le_ne_bot WithBot.zero_ne_bot ringKrullDim_nonneg_of_nontrivial,
      ne_top_of_le_ne_top (by exact_mod_cast htop) W.ringKrullDim_le_one_add_toENat_trdeg⟩

end ValuationSubring
