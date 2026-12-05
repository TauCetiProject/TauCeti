/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.BasedTopologicalSpace.PairQuotient
public import TauCeti.Topology.Category.BasedTopologicalSpace.ReducedSuspension
public import TauCeti.Topology.Category.BasedTopologicalSpace.WedgeSum
public import TauCeti.Topology.CWComplex.Classical.PairQuotient
public import TauCeti.Topology.CWComplex.Classical.ReducedSuspension
public import TauCeti.Topology.CWComplex.Classical.WedgeSum.Basic
public import TauCeti.Topology.CWComplex.Comparison

/-!
# Pointed CW complexes

A based space is a **pointed CW complex** (`TauCeti.BasedTopologicalSpace.isPointedCW`) when it is
Hausdorff and admits a CW structure on the whole space with its basepoint a `0`-cell. This file
records the existence of such a structure and proves closure under arbitrary wedge sums, reduced
suspension, quotients by subcomplexes, and subcomplexes containing the basepoint.

These constructions supply the objects of the pointed CW homotopy category in
`TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.CWComplex`, on which reduced cohomology
theories are defined.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0 (operations on
  CW complexes).
-/

public section

noncomputable section

universe u

open CategoryTheory Set Topology Topology.RelCWComplex

namespace TauCeti

namespace BasedTopologicalSpace

/-- A based space is a **pointed CW complex** if it is Hausdorff and admits a CW structure on the
whole space in which the basepoint is a `0`-cell. -/
def isPointedCW : ObjectProperty BasedTopologicalSpace.{u} := fun X ↦
  ∃ (_ : T2Space X.carrier) (_ : CWComplex (univ : Set X.carrier)),
    X.basepoint ∈ skeletonLT (univ : Set X.carrier) 1

lemma isPointedCW_iff (X : BasedTopologicalSpace.{u}) :
    isPointedCW X ↔ ∃ (_ : T2Space X.carrier) (_ : CWComplex (univ : Set X.carrier)),
      X.basepoint ∈ skeletonLT (univ : Set X.carrier) 1 :=
  Iff.rfl

/-- A Hausdorff CW complex based at a `0`-cell is a pointed CW complex. -/
lemma isPointedCW_of_cwComplex (X : BasedTopologicalSpace.{u}) [T2Space X.carrier]
    [CWComplex (univ : Set X.carrier)] (hX : X.basepoint ∈ skeletonLT (univ : Set X.carrier) 1) :
    isPointedCW X :=
  ⟨‹_›, ‹_›, hX⟩

/-- A wedge sum of pointed CW complexes is a pointed CW complex. -/
lemma isPointedCW_wedgeSum {ι : Type u} {X : ι → BasedTopologicalSpace.{u}}
    (hX : ∀ i, isPointedCW (X i)) : isPointedCW (wedgeSum X) := by
  choose t2 cw hcw using hX
  have : ∀ i, Fact ((X i).basepoint ∈ skeletonLT (univ : Set (X i).carrier) 1) := fun i ↦ ⟨hcw i⟩
  exact ⟨inferInstanceAs (T2Space (WedgeSum fun i ↦ (X i).basepoint)), WedgeSum.cwComplex,
    WedgeSum.base_mem_skeletonLT_one⟩

/-- The reduced suspension of a pointed CW complex is a pointed CW complex. -/
lemma isPointedCW_reducedSuspension {X : BasedTopologicalSpace.{u}} (hX : isPointedCW X) :
    isPointedCW (reducedSuspension.obj X) := by
  obtain ⟨_, _, h⟩ := hX
  have : Fact (X.basepoint ∈ skeletonLT (univ : Set X.carrier) 1) := ⟨h⟩
  exact ⟨inferInstanceAs (T2Space (ReducedSuspension X.carrier X.basepoint)),
    ReducedSuspension.cwComplex, ReducedSuspension.basepoint_mem_skeletonLT_one⟩

section Pair

variable (X : BasedTopologicalSpace.{u}) [T2Space X.carrier] [CWComplex (univ : Set X.carrier)]

/-- The quotient `X/A` of a Hausdorff CW complex by a subcomplex is a pointed CW complex. -/
lemma isPointedCW_pairQuotient (A : CWComplex.Subcomplex (univ : Set X.carrier)) :
    isPointedCW (pairQuotient X A) :=
  ⟨inferInstanceAs (T2Space (TopPair.ofSubset (X := TopCat.of X.carrier) A).ordinaryPairQuotient),
    inferInstanceAs (CWComplex
      (univ : Set (TopPair.ofSubset (X := TopCat.of X.carrier) A).ordinaryPairQuotient)),
    A.instFactBasepointMemSkeletonLTOneOrdinaryPairQuotient.out⟩

/-- A subcomplex `A` of a Hausdorff CW complex `X` based at a `0`-cell, containing the basepoint,
is itself a pointed CW complex. -/
lemma isPointedCW_ofSubset (hX : X.basepoint ∈ skeletonLT (univ : Set X.carrier) 1)
    (A : CWComplex.Subcomplex (univ : Set X.carrier)) (hA : X.basepoint ∈ A) :
    isPointedCW (ofSubset X A hA) := by
  refine ⟨inferInstanceAs (T2Space (A : Set X.carrier)), cwComplexUniv (A : Set X.carrier), ?_⟩
  -- The basepoint lies in a `0`-cell of `X`, which is a cell of `A` since its open cell meets `A`.
  obtain ⟨m, hm, j, hj⟩ := CWComplex.mem_skeletonLT_iff.1 hX
  have hA' : X.basepoint ∈ skeletonLT (A : Set X.carrier) 1 :=
    CWComplex.mem_skeletonLT_iff.2 ⟨m, hm, ⟨j, (A.mem_I_iff_of_mem_openCell hj).2 hA⟩, hj⟩
  -- The skeleta of `cwComplexUniv A` are those of `A`, read in the subtype.
  let _ := cwComplexUniv (A : Set X.carrier)
  have h : Subtype.val '' (skeletonLT (univ : Set (A : Set X.carrier)) 1 : Set (A : Set X.carrier))
      = skeletonLT (A : Set X.carrier) 1 := by
    exact_mod_cast image_cwComplexUniv_skeletonLT (A : Set X.carrier) 1
  rw [← SetLike.mem_coe, ← h] at hA'
  obtain ⟨x, hx, hxA⟩ := hA'
  obtain rfl : x = ⟨X.basepoint, hA⟩ := Subtype.ext hxA
  exact hx

end Pair

end BasedTopologicalSpace

end TauCeti
