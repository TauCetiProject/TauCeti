/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.Field
public import TauCeti.RepresentationTheory.Species.RankTwo.Period
public import TauCeti.RingTheory.Length.Free
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Rank-two certificates over a common field

For a bimodule of finite length over a common central ring, each right dual preserves
that length and interchanges the endpoint division rings. The left ranks
therefore alternate between the target and source entries of the valuation.
Combined with the reflection and periodicity theorems, this gives a numerical
test for the full semilinear certificate of an arrow of a field species.

## Reference

P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
representation type*, LNM 832 (1980), Proposition 1, p. 233.
-/

public section

open Module

namespace TauCeti

namespace Species.Arrow

/-- For an arrow of finite length over a common central ring, the left ranks
of its successive right duals alternate between its left and right dimensions. -/
theorem finiteLeft_and_finrank_rightDualIterate (M : Arrow) (k : Type*) [CommRing k]
    [Algebra k M.left] [Algebra k M.right] [Module k M.carrier]
    [IsScalarTower k M.left M.carrier] [IsScalarTower k M.rightᵐᵒᵖ M.carrier]
    (hf : IsFiniteLength k M.carrier) (n : ℕ) :
    (rightDual^[n] M).FiniteLeft ∧
      finrank (rightDual^[n] M).left (rightDual^[n] M).carrier =
        if Even n then finrank M.left M.carrier else finrank M.rightᵐᵒᵖ M.carrier := by
  induction n generalizing M with
  | zero =>
    have := (isFiniteLength_iff_isNoetherian_isArtinian.mp hf).1
    rw [Function.iterate_zero_apply]
    exact ⟨M.finiteLeft_def.mpr (Module.Finite.of_restrictScalars_finite k _ _), by simp⟩
  | succ n ih =>
    have := (isFiniteLength_iff_isNoetherian_isArtinian.mp hf).1
    let := M.rightDual.rightModule
    have := Module.Finite.of_restrictScalars_finite k M.rightᵐᵒᵖ M.carrier
    have := OppositeDual.rightDualModule_isScalarTower M.left M.right M.carrier k
    have hleft : finrank M.rightDual.left M.rightDual.carrier =
        finrank M.rightᵐᵒᵖ M.carrier :=
      finrank_linearMap_self M.rightᵐᵒᵖ M.right M.carrier
    -- Compare lengths over the ground ring via the source division ring.
    have hdim : (Module.length k M.rightDual.carrier).toNat =
        (Module.length k M.carrier).toNat := by
      rw [toNat_length_eq_finrank_mul_of_free k M.rightDual.left M.rightDual.carrier, hleft,
        toNat_length_eq_finrank_mul_of_free k M.rightᵐᵒᵖ M.carrier,
        ← (MulOpposite.opLinearEquiv k (M := M.right)).length_eq]
    obtain ⟨hf', hright⟩ : IsFiniteLength k M.rightDual.carrier ∧
        finrank M.rightDual.rightᵐᵒᵖ M.rightDual.carrier = finrank M.left M.carrier := by
      rcases subsingleton_or_nontrivial M.carrier with h | h
      · exact ⟨.of_subsingleton, by simp [finrank_eq_zero_of_subsingleton]⟩
      have hp := ENat.toNat_pos Module.length_pos.ne' (Module.length_ne_top_iff.mpr hf)
      refine ⟨Module.length_ne_top_iff.mp ?_, ?_⟩
      · intro he
        exact hp.ne' (by rw [← hdim, he, ENat.toNat_top])
      -- A nonzero arrow forces the endpoint weight to be positive, so we can cancel it.
      rw [toNat_length_eq_finrank_mul_of_free k M.left M.carrier] at hp hdim
      apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mul_pos_left hp)
      rw [toNat_length_eq_finrank_mul_of_free k M.leftᵐᵒᵖ M.rightDual.carrier,
        ← (MulOpposite.opLinearEquiv k (M := M.left)).length_eq] at hdim
      exact hdim
    rw [Function.iterate_succ_apply]
    simpa only [Nat.even_add_one, ite_not, hleft, hright] using ih M.rightDual hf'

end Species.Arrow

/-- A rank-two certificate for an arrow of a field species is exactly a dimension
sequence alternating the two ranks, starting with the target rank. -/
theorem FieldSpecies.isRankTwoCertificate_op_iff {k ι : Type*} [Field k] (S : FieldSpecies k ι)
    (i j : ι) (l : List ℕ) :
    (S.arrowAt i j).op.IsRankTwoCertificate l ↔ DimensionSequence.IsDimensionSequence l ∧
      ∀ (n : ℕ) (hn : n < l.length),
        l[n] = if Even n then (S.valuation i j).2 else (S.valuation i j).1 := by
  have ranks := (S.arrowAt i j).finiteLeft_and_finrank_rightDualIterate k
    (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)
  simp only [Species.valuation_fst, Species.valuation_snd]
  constructor
  · intro hc
    obtain ⟨hl, _, hd⟩ := (Species.Arrow.isRankTwoCertificate_op_iff _ _).mp hc
    exact ⟨hl, fun n hn ↦ (hd n hn).2.trans (ranks n).2⟩
  · rintro ⟨hl, hd⟩
    exact Species.Arrow.isRankTwoCertificate_op_of_isDimensionSequence hl fun n hn ↦
      ⟨(ranks n).1, (hd n hn).trans (ranks n).2.symm⟩

end TauCeti
