/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Topology.Algebra.MvPolynomial
public import TauCeti.Algebra.MvPolynomial.SignSets
import Mathlib.Topology.Order.IntermediateValue

/-!
# Topology of the sign sets and zero sets of multivariate polynomials

Over a linearly ordered topological ring whose order is closed (`OrderClosedTopology`), the sign
sets `MvPolynomial.posSet f` and `MvPolynomial.negSet f` of a multivariate polynomial `f` are open
(`MvPolynomial.isOpen_posSet`, `MvPolynomial.isOpen_negSet`), and over any topological ring in
which points are closed its zero set `MvPolynomial.zeroSet f` is closed
(`MvPolynomial.isClosed_zeroSet`). The sign classes of a finite family of polynomials are open
(`MvPolynomial.isOpen_signClass`), and a preconnected set on which none of the polynomials
vanishes lies in a single sign class (`MvPolynomial.exists_subset_signClass_of_isPreconnected`).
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

/-- A preconnected set on which no polynomial of a finite family `f` vanishes lies in a single
sign class of `f`. -/
theorem exists_subset_signClass_of_isPreconnected [LinearOrder R] [OrderClosedTopology R]
    {ι : Type*} [Fintype ι] {f : ι → MvPolynomial σ R}
    {S : Set (σ → R)} (hS : IsPreconnected S) (hfS : Disjoint S (zeroSet (∏ j, f j))) :
    ∃ s, S ⊆ signClass f s := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨fun _ => true, empty_subset _⟩
  refine ⟨fun j => decide (0 < eval x (f j)), fun y hy => mem_signClass.2 fun j => ?_⟩
  -- On `S` the polynomial `f j` has no zero, so by the intermediate value theorem it has the
  -- sign at `y` that it has at `x`.
  have hne (z : σ → R) (hz : z ∈ S) : eval z (f j) ≠ 0 := fun h0 =>
    hfS.notMem_of_mem_left hz <| mem_zeroSet.2 <| by
      simpa using Finset.prod_eq_zero (f := fun i => eval z (f i)) (Finset.mem_univ j) h0
  have hivt := hS.intermediate_value hx hy (continuous_eval (f j)).continuousOn
  have hivt' := hS.intermediate_value hy hx (continuous_eval (f j)).continuousOn
  by_cases hxj : 0 < eval x (f j)
  · simp only [hxj, decide_true, ↓reduceIte]
    refine lt_of_not_ge fun hyj => ?_
    obtain ⟨z, hz, hz0⟩ := hivt' ⟨hyj, hxj.le⟩
    exact hne z hz hz0
  · simp only [hxj, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hxj' : eval x (f j) < 0 := lt_of_le_of_ne (not_lt.1 hxj) (hne x hx)
    refine lt_of_not_ge fun hyj => ?_
    obtain ⟨z, hz, hz0⟩ := hivt ⟨hxj'.le, hyj⟩
    exact hne z hz hz0

end MvPolynomial
