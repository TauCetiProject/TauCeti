/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Topology.Algebra.MvPolynomial
public import TauCeti.Algebra.MvPolynomial.SignSets

/-!
# Topology of the sign sets and zero sets of multivariate polynomials

Over a linearly ordered topological ring whose order is closed (`OrderClosedTopology`), the sign
sets `MvPolynomial.posSet f` and `MvPolynomial.negSet f` of a multivariate polynomial `f` are open
(`MvPolynomial.isOpen_posSet`, `MvPolynomial.isOpen_negSet`), and over any topological ring in
which points are closed its zero set `MvPolynomial.zeroSet f` is closed
(`MvPolynomial.isClosed_zeroSet`).

Over a linearly ordered topological ring whose order is closed, the sign classes
`MvPolynomial.signClass f ε` of a finite family `f` of polynomials are open
(`MvPolynomial.isOpen_signClass`). Over such a ring, a preconnected set that does not
meet the zero set of a polynomial lies in its positive set or in its negative set
(`IsPreconnected.subset_posSet_or_subset_negSet`), so a preconnected set that meets the zero set
of no member of a family, finite or not, lies in one sign class
(`IsPreconnected.exists_subset_signClass`); for a finite family it is enough that the set does not
meet the zero set of the product
(`IsPreconnected.exists_subset_signClass_of_disjoint_zeroSet_prod`).
In particular every connected component of the set of
points at which no member of the family vanishes lies in one sign class.
-/

public section

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R] [TopologicalSpace R] [IsTopologicalSemiring R]

theorem isOpen_posSet [LinearOrder R] [OrderClosedTopology R] (f : MvPolynomial σ R) :
    IsOpen (posSet f) :=
  posSet_def f ▸ isOpen_lt continuous_const (continuous_eval f)

theorem isOpen_negSet [LinearOrder R] [OrderClosedTopology R] (f : MvPolynomial σ R) :
    IsOpen (negSet f) :=
  negSet_def f ▸ isOpen_lt (continuous_eval f) continuous_const

theorem isClosed_zeroSet [T1Space R] (f : MvPolynomial σ R) : IsClosed (zeroSet f) :=
  zeroSet_eq_preimage f ▸ isClosed_singleton.preimage (continuous_eval f)

section SignClass

variable {ι : Type*} [LinearOrder R] [OrderClosedTopology R]

/-- Over a linearly ordered topological semiring whose order is closed, the sign classes of a
finite family of polynomials are open. -/
theorem isOpen_signClass [Finite ι] (f : ι → MvPolynomial σ R) (ε : ι → Bool) :
    IsOpen (signClass f ε) := by
  rw [signClass_eq_iInter]
  refine isOpen_iInter_of_finite fun j => ?_
  split_ifs
  exacts [isOpen_posSet (f j), isOpen_negSet (f j)]

/-- Over a linearly ordered topological semiring whose order is closed, a preconnected set that
does not meet the zero set of a polynomial lies in its positive set or in its negative set. -/
theorem _root_.IsPreconnected.subset_posSet_or_subset_negSet {s : Set (σ → R)}
    (hs : IsPreconnected s) {f : MvPolynomial σ R} (h : Disjoint s (zeroSet f)) :
    s ⊆ posSet f ∨ s ⊆ negSet f :=
  (hs.mapsTo_Ioi_or_Iio (continuous_eval f).continuousOn fun _ hx h0 =>
    Set.disjoint_left.1 h hx (mem_zeroSet.2 h0)).imp
    (fun hpos _ hx => mem_posSet.2 (hpos hx)) fun hneg _ hx => mem_negSet.2 (hneg hx)

/-- Over a linearly ordered topological semiring whose order is closed, a preconnected set that
meets the zero set of no member of a family of polynomials lies in one sign class of the family. -/
theorem _root_.IsPreconnected.exists_subset_signClass {s : Set (σ → R)} (hs : IsPreconnected s)
    (f : ι → MvPolynomial σ R) (h : ∀ j, Disjoint s (zeroSet (f j))) :
    ∃ ε, s ⊆ signClass f ε := by
  classical
  refine ⟨fun j => decide (s ⊆ posSet (f j)), ?_⟩
  rw [signClass_eq_iInter]
  refine Set.subset_iInter fun j => ?_
  by_cases hj : s ⊆ posSet (f j)
  · simp [hj]
  · simpa [hj] using (hs.subset_posSet_or_subset_negSet (h j)).resolve_left hj

/-- Over a linearly ordered topological semiring whose order is closed, a preconnected set that
does not meet the zero set of the product of a finite family of polynomials lies in one sign class
of the family. -/
theorem _root_.IsPreconnected.exists_subset_signClass_of_disjoint_zeroSet_prod [Fintype ι]
    {s : Set (σ → R)} (hs : IsPreconnected s) (f : ι → MvPolynomial σ R)
    (h : Disjoint s (zeroSet (∏ j, f j))) : ∃ ε, s ⊆ signClass f ε :=
  hs.exists_subset_signClass f fun j => h.mono_right fun x hx => mem_zeroSet.2 <| by
    simpa using Finset.prod_eq_zero (f := fun i => eval x (f i)) (Finset.mem_univ j)
      (mem_zeroSet.1 hx)

end SignClass

end MvPolynomial
