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
(`MvPolynomial.isClosed_zeroSet`). The sign classes of a finite family of polynomials are open
(`MvPolynomial.isOpen_signClass`), and a preconnected set on which none of the polynomials
vanishes lies in a single sign class (`MvPolynomial.exists_subset_signClass_of_isPreconnected`);
in particular so does a preconnected set disjoint from the zero set of their product
(`MvPolynomial.exists_subset_signClass_of_isPreconnected_of_disjoint_zeroSet_prod`).
-/

public section

open Set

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

theorem isOpen_signClass [LinearOrder R] [OrderClosedTopology R] {ι : Type*} [Finite ι]
    (f : ι → MvPolynomial σ R) (s : ι → Bool) : IsOpen (signClass f s) :=
  signClass_def f s ▸ isOpen_iInter_of_finite fun j => by
    split_ifs
    exacts [isOpen_posSet _, isOpen_negSet _]

/-- A preconnected set on which none of the polynomials `f j` vanishes lies in a single sign
class of `f`. -/
theorem exists_subset_signClass_of_isPreconnected [LinearOrder R] [OrderClosedTopology R]
    {ι : Type*} {f : ι → MvPolynomial σ R} {S : Set (σ → R)} (hS : IsPreconnected S)
    (hfS : ∀ j, Disjoint S (zeroSet (f j))) : ∃ s, S ⊆ signClass f s := by
  classical
  -- On `S` each `f j` has no zero, so `S` lies on one side of it.
  have hside (j : ι) : S ⊆ posSet (f j) ∨ S ⊆ negSet (f j) :=
    hS.subset_or_subset (isOpen_posSet _) (isOpen_negSet _) (disjoint_posSet_negSet _)
      (compl_zeroSet (f j) ▸ (hfS j).subset_compl_right)
  refine ⟨fun j => decide (S ⊆ posSet (f j)), fun y hy => mem_signClass.2 fun j => ?_⟩
  by_cases hj : S ⊆ posSet (f j)
  · simpa [hj] using hj hy
  · simpa [hj] using (hside j).resolve_left hj hy

/-- A preconnected set disjoint from the zero set of the product of a finite family `f` lies in a
single sign class of `f`. -/
theorem exists_subset_signClass_of_isPreconnected_of_disjoint_zeroSet_prod
    [LinearOrder R] [OrderClosedTopology R] {ι : Type*} [Fintype ι] {f : ι → MvPolynomial σ R}
    {S : Set (σ → R)} (hS : IsPreconnected S) (hfS : Disjoint S (zeroSet (∏ j, f j))) :
    ∃ s, S ⊆ signClass f s :=
  exists_subset_signClass_of_isPreconnected hS fun j =>
    hfS.mono_right fun x hx => mem_zeroSet.2 <| by
      simpa using Finset.prod_eq_zero (f := fun i => eval x (f i)) (Finset.mem_univ j)
        (mem_zeroSet.1 hx)

end MvPolynomial
