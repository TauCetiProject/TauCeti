/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.Field
public import TauCeti.RepresentationTheory.Species.RankTwo.Period

/-!
# Rank-two certificates over a common field

For an arrow of a field species, `Species.Arrow.finiteLeft_and_finrank_rightDualIterate`
computes the left ranks of its successive right duals. Combining that alternation with
reflection and periodicity gives a numerical test for a full semilinear certificate.

## Reference

P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
representation type*, LNM 832 (1980), Proposition 1, p. 233.
-/

public section

namespace TauCeti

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
