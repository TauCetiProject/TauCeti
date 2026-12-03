/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.GradedPair.PathRank
public import TauCeti.LinearAlgebra.End.Nilpotent.Basic

/-!
# Finite tables of graded path ranks

For every raising or lowering pair on a fixed coordinate graded space `S`, all path ranks are
determined by the source degrees `S.degree i` and the powers strictly below `S.n`. A source
degree absent from the coordinates has zero rank, and every power at least `S.n` is zero by
nilpotence. The same finite index set therefore works for an entire family of pairs, including
the zero-dimensional space.

`TauCeti.GradedPair.pathRankTable` records these finitely many ranks with values in
`Fin (S.n + 1)`. Its pointwise order and equality characterize the order and equality of the
entire path-rank functions. In particular, there are only finitely many path-rank functions on
a fixed graded space. This reduces simultaneous rank maximization to a finite collection of
rank conditions, and reduces a full rank-type locus to finitely many equalities.

## References

* A. Zelevinsky, *Multisegment duality, canonical bases and total positivity*, Doc. Math. Extra
  Vol. ICM 1998, III, 409–417, §2.
* H. Atobe, S. Kondo, S. Yasuda, *Local newforms for the general linear groups over a
  non-archimedean local field*, Forum of Mathematics, Pi 10 (2022), e24, §3.1.
-/

public noncomputable section

open Module

namespace TauCeti.GradedPair

variable {S : GradedCoordSpace} {d : StepDirection}

/-- A path rank with zero source grade is zero, including the path of length zero. -/
theorem pathRank_eq_zero_of_grade_eq_bot (P : GradedPair S d) {a : ℤ}
    (ha : S.grade a = ⊥) (k : ℕ) : P.pathRank a k = 0 := by
  rw [pathRank_def, ha, Submodule.map_bot, finrank_bot]

/-- Every path of length at least the total dimension has zero rank, uniformly in the pair. -/
theorem pathRank_eq_zero_of_n_le (P : GradedPair S d) (a : ℤ) {k : ℕ} (hk : S.n ≤ k) :
    P.pathRank a k = 0 := by
  have hdim : finrank ℂ S.Carrier ≤ k := by simpa using hk
  rw [pathRank_def, P.operator.pow_eq_zero_of_finrank_le P.isNilpotent hdim,
    Submodule.map_zero, finrank_bot]

/-- The finite path-rank table of a pair. Rows use coordinate degrees, with repetitions retained;
columns use powers strictly below the total dimension. The entries are bounded by that dimension.
For a zero-dimensional space the table has no entries. -/
def pathRankTable (P : GradedPair S d) : Fin S.n → Fin S.n → Fin (S.n + 1) :=
  fun i k ↦ ⟨P.pathRank (S.degree i) k,
    lt_of_le_of_lt ((P.pathRank_le _ _).trans (by
      simpa using (S.grade (S.degree i)).finrank_le)) (Nat.lt_succ_self S.n)⟩

/-- An entry of the finite table is the corresponding graded path rank. -/
@[simp]
theorem pathRankTable_apply (P : GradedPair S d) (i k : Fin S.n) :
    (P.pathRankTable i k : ℕ) = P.pathRank (S.degree i) k :=
  (rfl)

/-- Pointwise comparison of finite path-rank tables is equivalent to comparison at every integer
degree and every natural power. -/
theorem pathRankTable_le_iff {P Q : GradedPair S d} :
    P.pathRankTable ≤ Q.pathRankTable ↔ ∀ a k, P.pathRank a k ≤ Q.pathRank a k := by
  constructor
  · intro h a k
    by_cases hk : k < S.n
    · by_cases ha : ∃ i, S.degree i = a
      · obtain ⟨i, rfl⟩ := ha
        exact h i ⟨k, hk⟩
      · have hbot : S.grade a = ⊥ := (S.grade_eq_bot_iff a).2 (by simpa using ha)
        rw [P.pathRank_eq_zero_of_grade_eq_bot hbot k]
        exact Nat.zero_le _
    · rw [P.pathRank_eq_zero_of_n_le a (Nat.le_of_not_gt hk)]
      exact Nat.zero_le _
  · intro h i k
    exact h (S.degree i) k

/-- Equality of finite tables is equivalent to equality of all graded path ranks. -/
theorem pathRankTable_eq_iff {P Q : GradedPair S d} :
    P.pathRankTable = Q.pathRankTable ↔ P.pathRank = Q.pathRank := by
  constructor
  · intro h
    funext a k
    exact le_antisymm (pathRankTable_le_iff.mp h.le a k)
      (pathRankTable_le_iff.mp h.ge a k)
  · intro h
    ext i k
    simp only [pathRankTable_apply, h]

/-- The path-rank functions of all pairs on a fixed graded space form a finite set. -/
theorem finite_range_pathRank (S : GradedCoordSpace) (d : StepDirection) :
    (Set.range fun P : GradedPair S d ↦ P.pathRank).Finite := by
  have h : Function.FactorsThrough (fun P : GradedPair S d ↦ P.pathRank) pathRankTable :=
    fun _ _ hPQ ↦ pathRankTable_eq_iff.mp hPQ
  obtain ⟨f, hf⟩ := (Function.factorsThrough_iff _).mp h
  rw [hf]
  exact (Set.finite_range f).subset (Set.range_comp_subset_range _ _)

end TauCeti.GradedPair
