/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Connected.Unicoherent.Frontier
import Mathlib.Order.Minimal
import Mathlib.Topology.Connected.LocallyConnected
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Frontier

/-!
# Separation by a component in a unicoherent space

In a unicoherent, locally connected space, if `y` does not lie in the connected component of `x` in
the complement of a closed set `s`, then some closed preconnected subset of `s` has the same
property. Consequently some connected component of `s` does, and a closed set that is minimal among
the closed sets with this property is preconnected.

The component of `x` in `sᶜ` is empty when `x ∈ s`, so the hypothesis holds in that case. The
preconnected set is then the closure of `{x}`, or of `{y}` when `y ∈ s`. Otherwise it is the
frontier of a complementary component, which is preconnected by unicoherence.

## Main statements

* `IsClosed.exists_isPreconnected_notMem_connectedComponentIn_compl`: if `y` is not in the
  component of `x` in the complement of a closed set, some closed preconnected subset has the same
  property.
* `IsClosed.exists_notMem_connectedComponentIn_compl_connectedComponentIn`: some connected
  component of the closed set has the same property.
* `Minimal.isPreconnected_notMem_connectedComponentIn_compl`: a closed set that is minimal among
  the closed sets with this property is preconnected.

## References

* K. Kuratowski, _Topology_, Volume II, Academic Press, 1968, §57, III, Theorem 1 and §57, II,
  Theorem 5
* A. H. Stone, _Incidence relations in unicoherent spaces_, Trans. Amer. Math. Soc. 65 (1949),
  427–447, Theorem 1

## Tags

unicoherent, separation, connected component, frontier, locally connected
-/

public section

open Set TauCeti

variable {X : Type*} [TopologicalSpace X] {s : Set X} {x y : X}

/-- In a unicoherent, locally connected space, if `y` does not lie in the connected component of
`x` in the complement of a closed set `s`, then some closed preconnected subset of `s` has the
same property. -/
theorem IsClosed.exists_isPreconnected_notMem_connectedComponentIn_compl [UnicoherentSpace X]
    [LocallyConnectedSpace X] (hs : IsClosed s)
    (hxy : y ∉ connectedComponentIn sᶜ x) :
    ∃ k ⊆ s, IsClosed k ∧ IsPreconnected k ∧ y ∉ connectedComponentIn kᶜ x := by
  by_cases hx : x ∈ s
  · refine ⟨closure {x}, closure_minimal (singleton_subset_iff.2 hx) hs, isClosed_closure,
      isPreconnected_singleton.closure, ?_⟩
    rw [connectedComponentIn_eq_empty]
    · exact notMem_empty y
    · exact fun hx' ↦ hx' (subset_closure (mem_singleton x))
  by_cases hy : y ∈ s
  · refine ⟨closure {y}, closure_minimal (singleton_subset_iff.2 hy) hs, isClosed_closure,
      isPreconnected_singleton.closure, ?_⟩
    intro hyk
    exact (connectedComponentIn_subset _ _ hyk) (subset_closure (mem_singleton y))
  -- Both points lie off `s`. Let `u` be the component of `x` in `sᶜ` and `v` the component of `y`
  -- in the complement of `closure u`.
  set u := connectedComponentIn sᶜ x
  have hxu : x ∈ u := mem_connectedComponentIn hx
  have hyu : y ∉ u := hxy
  have hfru : frontier u ⊆ s :=
    (frontier_connectedComponentIn_compl_subset_frontier x).trans hs.frontier_subset
  have hy_cl : y ∉ closure u := fun hy' ↦
    (closure_eq_self_union_frontier u ▸ hy').elim hyu fun hyf ↦ hy (hfru hyf)
  set v := connectedComponentIn (closure u)ᶜ y
  have hyv : y ∈ v := mem_connectedComponentIn hy_cl
  have hxv : x ∉ v := fun hxv ↦
    (connectedComponentIn_subset _ _ hxv) (subset_closure hxu)
  have hfrv : frontier v ⊆ s :=
    (frontier_connectedComponentIn_compl_subset_frontier (A := closure u) y).trans
      (frontier_closure_subset.trans hfru)
  refine ⟨frontier v, hfrv, isClosed_frontier,
    isPreconnected_connectedComponentIn.closure.frontier_connectedComponentIn_compl y, ?_⟩
  intro hyk
  -- The component of `x` in the complement of `frontier v` meets `v` and misses `frontier v`, so
  -- it lies in `v`, contradicting `x ∉ v`.
  have hxk : x ∉ frontier v := fun hxk ↦ hx (hfrv hxk)
  have hcomp : IsPreconnected (connectedComponentIn (frontier v)ᶜ x) :=
    isPreconnected_connectedComponentIn
  have hmeet : (connectedComponentIn (frontier v)ᶜ x ∩ v).Nonempty :=
    ⟨y, hyk, hyv⟩
  have hdisj : Disjoint (connectedComponentIn (frontier v)ᶜ x) (frontier v) :=
    disjoint_left.2 fun z hz hzf ↦ (connectedComponentIn_subset _ _ hz) hzf
  exact hxv (hcomp.subset_of_disjoint_frontier hdisj hmeet (mem_connectedComponentIn hxk))

/-- In a unicoherent, locally connected space, if `y` does not lie in the connected component of
`x` in the complement of a closed set `s`, then some connected component of `s` has the same
property. -/
theorem IsClosed.exists_notMem_connectedComponentIn_compl_connectedComponentIn
    [UnicoherentSpace X] [LocallyConnectedSpace X] (hs : IsClosed s)
    (hxy : y ∉ connectedComponentIn sᶜ x) :
    ∃ z ∈ s, y ∉ connectedComponentIn (connectedComponentIn s z)ᶜ x := by
  obtain ⟨k, hks, -, hkp, hsep⟩ := hs.exists_isPreconnected_notMem_connectedComponentIn_compl hxy
  have hk : k.Nonempty := by
    by_contra hk
    rw [not_nonempty_iff_eq_empty] at hk
    subst hk
    exact hsep (by
      rw [compl_empty, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
      exact mem_univ y)
  obtain ⟨z, hz⟩ := hk
  refine ⟨z, hks hz, ?_⟩
  intro hyz
  have hkz : k ⊆ connectedComponentIn s z :=
    hkp.subset_connectedComponentIn hz hks
  exact hsep (connectedComponentIn_mono x (compl_subset_compl.2 hkz) hyz)

/-- In a unicoherent, locally connected space, a closed set that is minimal among the closed sets
`k` for which `y` does not lie in the connected component of `x` in `kᶜ` is preconnected. -/
theorem Minimal.isPreconnected_notMem_connectedComponentIn_compl [UnicoherentSpace X]
    [LocallyConnectedSpace X]
    (hs : Minimal (fun k : Set X ↦ IsClosed k ∧ y ∉ connectedComponentIn kᶜ x) s) :
    IsPreconnected s := by
  obtain ⟨hsc, hsep⟩ := hs.1
  obtain ⟨k, hks, hkc, hkp, hksep⟩ :=
    hsc.exists_isPreconnected_notMem_connectedComponentIn_compl hsep
  exact (hs.eq_of_subset ⟨hkc, hksep⟩ hks) ▸ hkp
