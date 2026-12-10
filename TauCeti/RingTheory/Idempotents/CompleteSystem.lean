/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.Idempotents

/-!
# Complete systems of idempotents in non-associative rings

A *complete system* in a possibly non-associative semiring `R` is a finite family `e : ι → R` of
nonzero, pairwise orthogonal idempotents with sum `1` (`TauCeti.IsCompleteSystem`). Jordan algebras
are the motivating example: the spectral resolution of an element of a Euclidean Jordan algebra and
its Jordan frames are complete systems. Mathlib's `CompleteOrthogonalIdempotents` needs an
associative semiring and allows zero members; in an associative semiring a complete system is
exactly a complete orthogonal family of nonzero idempotents (`TauCeti.isCompleteSystem_iff`).

Linear combinations of the members of a complete system multiply coordinatewise,
`(∑ i, a i • e i) * (∑ i, b i • e i) = ∑ i, (a i * b i) • e i`
(`TauCeti.IsCompleteSystem.sum_smul_mul_sum_smul`), so the span of the members is a copy of the
product ring `ι → K`, whatever the associativity of `R`. Over a field the members are linearly
independent (`TauCeti.IsCompleteSystem.linearIndependent`).

## References

* Faraut and Korányi, *Analysis on Symmetric Cones*, Section III.1.
-/

public section

namespace TauCeti

variable {R ι : Type*} [NonAssocSemiring R] [Fintype ι]

/-- A complete system of idempotents in a possibly non-associative semiring: a finite family of
nonzero idempotents, pairwise orthogonal, with sum `1`. In an associative semiring this is
Mathlib's `CompleteOrthogonalIdempotents` with nonzero members (`TauCeti.isCompleteSystem_iff`). -/
structure IsCompleteSystem (e : ι → R) : Prop where
  /-- Every member is idempotent. -/
  idem : ∀ i, IsIdempotentElem (e i)
  /-- Distinct members are orthogonal. -/
  ortho : Pairwise (e · * e · = 0)
  /-- The members sum to `1`. -/
  complete : ∑ i, e i = 1
  /-- Every member is nonzero. -/
  ne_zero : ∀ i, e i ≠ 0

/-- In an associative semiring a complete system is a complete orthogonal family of nonzero
idempotents. -/
theorem isCompleteSystem_iff {S : Type*} [Semiring S] {e : ι → S} :
    IsCompleteSystem e ↔ CompleteOrthogonalIdempotents e ∧ ∀ i, e i ≠ 0 :=
  ⟨fun h => ⟨⟨⟨h.idem, h.ortho⟩, h.complete⟩, h.ne_zero⟩,
    fun h => ⟨h.1.idem, h.1.ortho, h.1.complete, h.2⟩⟩

namespace IsCompleteSystem

variable {e : ι → R}

/-- The product of two members of a complete system is the member itself or `0`. -/
theorem mul_eq [DecidableEq ι] (he : IsCompleteSystem e) (i j : ι) :
    e i * e j = if i = j then e i else 0 := by
  split_ifs with hij
  · rw [hij, (he.idem j).eq]
  · exact he.ortho hij

section Module

variable {K : Type*} [Semiring K] [Module K R] [SMulCommClass K R R]

/-- Multiplying a combination of a complete system by one of its members extracts the
corresponding coefficient. -/
theorem mul_sum_smul (he : IsCompleteSystem e) (a : ι → K) (j : ι) :
    e j * ∑ i, a i • e i = a j • e j := by
  classical
  simp [Finset.mul_sum, mul_smul_comm, he.mul_eq]

/-- Combinations of the members of a complete system multiply coordinatewise. -/
theorem sum_smul_mul_sum_smul [IsScalarTower K R R] (he : IsCompleteSystem e) (a b : ι → K) :
    (∑ i, a i • e i) * ∑ i, b i • e i = ∑ i, (a i * b i) • e i := by
  simp [Finset.sum_mul, smul_mul_assoc, he.mul_sum_smul, mul_smul]

end Module

/-- Over a field, the members of a complete system are linearly independent. -/
theorem linearIndependent {A K : Type*} [NonAssocRing A] [DivisionRing K] [Module K A]
    [SMulCommClass K A A] {e : ι → A} (he : IsCompleteSystem e) : LinearIndependent K e := by
  refine Fintype.linearIndependent_iff.mpr fun a ha j => ?_
  have h := he.mul_sum_smul a j
  rw [ha, mul_zero] at h
  by_contra hj
  exact he.ne_zero j <| by rw [← inv_smul_smul₀ hj (e j), ← h, smul_zero]

end IsCompleteSystem

end TauCeti
