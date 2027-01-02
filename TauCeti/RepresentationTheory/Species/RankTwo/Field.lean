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

For the opposite of an arrow of a field species, a full semilinear certificate
can be tested using the valuation of the original arrow. The sequence starts
at the target and alternates the target and source ranks.

## Reference

P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
representation type*, LNM 832 (1980), Proposition 1, p. 233.
-/

public section

namespace TauCeti

/-- A rank-two certificate for the opposite of a field-species arrow is exactly a
dimension sequence alternating the original arrow's ranks, starting with its left
rank at the target. -/
theorem FieldSpecies.isRankTwoCertificate_op_iff {k ι : Type*} [Field k] (S : FieldSpecies k ι)
    (i j : ι) (l : List ℕ) :
    (S.arrowAt i j).op.IsRankTwoCertificate l ↔ DimensionSequence.IsDimensionSequence l ∧
      ∀ (n : ℕ) (hn : n < l.length),
        l[n] = if Even n then (S.valuation i j).2 else (S.valuation i j).1 := by
  simp only [Species.valuation_fst, Species.valuation_snd]
  exact (S.arrowAt i j).isRankTwoCertificate_op_iff_of_isFiniteLength k
    (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩) l

end TauCeti
