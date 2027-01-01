/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.GradedPair.Centralizer
public import TauCeti.RepresentationTheory.Quiver.GradedPair.RankTable
public import TauCeti.LinearAlgebra.End.GenericRank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.CharZero.Infinite

/-!
# Generic path ranks in opposite-degree centralizers

The commuting opposite operators of a graded pair simultaneously maximize all their graded
path ranks on a polynomial Zariski open dense locus. Although paths are indexed by every
integer degree and every natural power, the finite rank table gives a uniform finite set of
conditions, including when the underlying graded space is zero.

`TauCeti.GradedPair.rankMaximalLocus` is the full locus of simultaneous maximizers, and
`TauCeti.GradedPair.genericPathRank` records their common ranks. Membership in the locus is
equivalent to equality of the entire path-rank function with these generic ranks. In fact this
is the unique path-rank function whose full equality locus is open dense. These ranks are the
invariants used to identify the generic interval type of a commuting opposite operator.

The proof uses `LinearMap.dense_modulePolynomialTopology_forall_finrank_map_pow_le` for the
linear family given by the inclusion of the centralizer into the endomorphism space.
No assertion about independent coefficients in powers of that operator is needed.

## References

* A. Zelevinsky, *Multisegment duality, canonical bases and total positivity*, Doc. Math.
  Extra Vol. ICM 1998, III, 409–417, §2.
* H. Atobe, S. Kondo, S. Yasuda, *Local newforms for the general linear groups over a
  non-archimedean local field*, Forum of Mathematics, Pi 10 (2022), e24, §3.1.
-/

public noncomputable section

open Module Topology

namespace TauCeti.GradedPair

variable {S : GradedCoordSpace} {d : StepDirection}

/-- The opposite operators that simultaneously maximize every graded path rank among the
elements of the opposite-degree centralizer. -/
def rankMaximalLocus (P : GradedPair S d) : Set P.centralizer :=
  {L | ∀ a k L', (P.oppositePair L').pathRank a k ≤ (P.oppositePair L).pathRank a k}

/-- The defining rank inequalities for the simultaneous maximal-rank locus. -/
theorem mem_rankMaximalLocus_iff (P : GradedPair S d) (L : P.centralizer) :
    L ∈ P.rankMaximalLocus ↔
      ∀ a k L', (P.oppositePair L').pathRank a k ≤ (P.oppositePair L).pathRank a k :=
  Iff.rfl

/-- The infinitely many path-rank inequalities reduce to comparison of the finite rank tables.
The table has no entries when the graded space is zero. -/
theorem mem_rankMaximalLocus_iff_pathRankTable (P : GradedPair S d) (L : P.centralizer) :
    L ∈ P.rankMaximalLocus ↔
      ∀ L', (P.oppositePair L').pathRankTable ≤ (P.oppositePair L).pathRankTable := by
  simp only [mem_rankMaximalLocus_iff, pathRankTable_le_iff]
  exact ⟨fun h L' a k ↦ h a k L', fun h a k L' ↦ h L' a k⟩

/-- A finite-subspace presentation of the maximal-rank locus, suitable for polynomial rank
theorems. Repeated coordinate degrees impose the same rank condition. -/
private theorem rankMaximalLocus_eq (P : GradedPair S d) :
    P.rankMaximalLocus =
      {L : P.centralizer | ∀ (i : Fin S.n × Fin S.n) (L' : P.centralizer),
        finrank ℂ ((S.grade (S.degree i.1)).map (P.centralizer.subtype L' ^ (i.2 : ℕ))) ≤
          finrank ℂ ((S.grade (S.degree i.1)).map
            (P.centralizer.subtype L ^ (i.2 : ℕ)))} := by
  ext L
  rw [mem_rankMaximalLocus_iff_pathRankTable]
  simp only [Set.mem_ofPred_eq, Pi.le_def, Fin.le_iff_val_le_val, pathRankTable_apply,
    pathRank_def, Submodule.subtype_apply]
  constructor
  · intro h i L'
    have h' := h L' i.1 i.2
    rwa [operator_oppositePair, operator_oppositePair] at h'
  · intro h L' i k
    rw [operator_oppositePair, operator_oppositePair]
    exact h (i, k) L'

/-- Simultaneous maximality of every path rank is polynomial Zariski open in the centralizer. -/
theorem isOpen_rankMaximalLocus (P : GradedPair S d) :
    IsOpen[modulePolynomialTopology ℂ P.centralizer] P.rankMaximalLocus := by
  rw [rankMaximalLocus_eq]
  -- Elaborate independently: applying this theorem directly exceeds the heartbeat limit.
  have h := LinearMap.isOpen_modulePolynomialTopology_forall_finrank_map_pow_le
    (K := ℂ) (V := P.centralizer) (M := S.Carrier) (ι := Fin S.n × Fin S.n)
    P.centralizer.subtype (fun i ↦ S.grade (S.degree i.1)) (fun i ↦ (i.2 : ℕ))
  exact h

/-- Simultaneous maximality of every path rank is polynomial Zariski dense in the centralizer. -/
theorem dense_rankMaximalLocus (P : GradedPair S d) :
    @Dense P.centralizer (modulePolynomialTopology ℂ P.centralizer) P.rankMaximalLocus := by
  rw [rankMaximalLocus_eq]
  -- Elaborate independently: applying this theorem directly exceeds the heartbeat limit.
  have h := LinearMap.dense_modulePolynomialTopology_forall_finrank_map_pow_le
    (K := ℂ) (V := P.centralizer) (M := S.Carrier) (ι := Fin S.n × Fin S.n)
    P.centralizer.subtype (fun i ↦ S.grade (S.degree i.1)) (fun i ↦ (i.2 : ℕ))
  exact h

/-- There is a single opposite operator maximizing all path ranks, including in dimension zero.
-/
theorem rankMaximalLocus_nonempty (P : GradedPair S d) : P.rankMaximalLocus.Nonempty := by
  let := modulePolynomialTopology ℂ P.centralizer
  exact P.dense_rankMaximalLocus.nonempty

/-- All simultaneous maximizers have the same full path-rank function. -/
theorem pathRank_eq_of_mem_rankMaximalLocus {P : GradedPair S d} {L L' : P.centralizer}
    (hL : L ∈ P.rankMaximalLocus) (hL' : L' ∈ P.rankMaximalLocus) :
    (P.oppositePair L).pathRank = (P.oppositePair L').pathRank := by
  funext a k
  exact le_antisymm (hL' a k L) (hL a k L')

/-- The generic path ranks of the commuting opposite operators: the common path-rank function
of any simultaneous maximizer. The characterization by attained upper bounds makes this
independent of the chosen maximizer. -/
def genericPathRank (P : GradedPair S d) : ℤ → ℕ → ℕ :=
  (P.oppositePair (Classical.choose P.rankMaximalLocus_nonempty)).pathRank

/-- Every commuting opposite operator has path ranks bounded by the generic ranks. -/
theorem pathRank_le_genericPathRank (P : GradedPair S d) (L : P.centralizer) (a : ℤ) (k : ℕ) :
    (P.oppositePair L).pathRank a k ≤ P.genericPathRank a k :=
  Classical.choose_spec P.rankMaximalLocus_nonempty a k L

/-- An opposite operator lies in the maximal-rank locus exactly when its full path-rank
function is the generic one. -/
@[simp]
theorem mem_rankMaximalLocus_iff_pathRank_eq (P : GradedPair S d) (L : P.centralizer) :
    L ∈ P.rankMaximalLocus ↔ (P.oppositePair L).pathRank = P.genericPathRank := by
  refine ⟨fun h ↦ pathRank_eq_of_mem_rankMaximalLocus h
    (Classical.choose_spec P.rankMaximalLocus_nonempty), ?_⟩
  intro h a k L'
  rw [h]
  exact P.pathRank_le_genericPathRank L' a k

/-- The generic path-rank function is attained by a single commuting opposite operator. -/
theorem exists_pathRank_eq_genericPathRank (P : GradedPair S d) :
    ∃ L : P.centralizer, (P.oppositePair L).pathRank = P.genericPathRank :=
  ⟨_, rfl⟩

/-- A number bounds a generic path rank exactly when it bounds that path rank for every
commuting opposite operator. -/
theorem genericPathRank_le_iff (P : GradedPair S d) (a : ℤ) (k r : ℕ) :
    P.genericPathRank a k ≤ r ↔ ∀ L : P.centralizer, (P.oppositePair L).pathRank a k ≤ r := by
  refine ⟨fun h L ↦ (P.pathRank_le_genericPathRank L a k).trans h, fun h ↦ ?_⟩
  obtain ⟨L, hL⟩ := P.exists_pathRank_eq_genericPathRank
  simpa only [hL] using h L

/-- The generic rank of a path of length zero is the dimension of its source grade. -/
@[simp]
theorem genericPathRank_zero (P : GradedPair S d) (a : ℤ) :
    P.genericPathRank a 0 = finrank ℂ (S.grade a) := by
  obtain ⟨L, hL⟩ := P.exists_pathRank_eq_genericPathRank
  rw [← hL, pathRank_zero]

/-- If the centralizer is zero, every generic path rank of positive length vanishes. -/
theorem genericPathRank_eq_zero_of_centralizer_eq_bot {P : GradedPair S d}
    (h : P.centralizer = ⊥) (a : ℤ) {k : ℕ} (hk : k ≠ 0) :
    P.genericPathRank a k = 0 := by
  obtain ⟨L, hL⟩ := P.exists_pathRank_eq_genericPathRank
  have hL0 : (L : Module.End ℂ S.Carrier) = 0 := by
    simpa [h] using L.property
  rw [← hL, pathRank_def, operator_oppositePair, hL0, zero_pow hk, Submodule.map_zero,
    finrank_bot]

/-- The full equality locus of the generic path ranks is polynomial Zariski open. -/
theorem isOpen_setOf_pathRank_eq_genericPathRank (P : GradedPair S d) :
    IsOpen[modulePolynomialTopology ℂ P.centralizer]
      {L | (P.oppositePair L).pathRank = P.genericPathRank} := by
  simpa only [← mem_rankMaximalLocus_iff_pathRank_eq, Set.ofPred_mem_eq] using
    P.isOpen_rankMaximalLocus

/-- The full equality locus of the generic path ranks is polynomial Zariski dense. -/
theorem dense_setOf_pathRank_eq_genericPathRank (P : GradedPair S d) :
    @Dense P.centralizer (modulePolynomialTopology ℂ P.centralizer)
      {L | (P.oppositePair L).pathRank = P.genericPathRank} := by
  simpa only [← mem_rankMaximalLocus_iff_pathRank_eq, Set.ofPred_mem_eq] using
    P.dense_rankMaximalLocus

/-- If a path-rank function occurs throughout a nonempty open subset of the centralizer, it is
the generic path-rank function. Thus any open dense rank stratum selects the same ranks. -/
theorem eq_genericPathRank_of_isOpen {P : GradedPair S d} {U : Set P.centralizer}
    (hU : IsOpen[modulePolynomialTopology ℂ P.centralizer] U) (hne : U.Nonempty)
    {r : ℤ → ℕ → ℕ} (hr : ∀ L ∈ U, (P.oppositePair L).pathRank = r) :
    r = P.genericPathRank := by
  let := modulePolynomialTopology ℂ P.centralizer
  obtain ⟨L, hLU, hL⟩ := P.dense_rankMaximalLocus.inter_open_nonempty U hU hne
  exact (hr L hLU).symm.trans ((P.mem_rankMaximalLocus_iff_pathRank_eq L).1 hL)

end TauCeti.GradedPair
