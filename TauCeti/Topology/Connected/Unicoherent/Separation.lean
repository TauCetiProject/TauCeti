/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Paulo Duarte
-/
module

public import TauCeti.Topology.Connected.Unicoherent.Basic
import TauCeti.Topology.Connected.Unicoherent.Frontier
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Frontier

/-!
# The Phragmén–Brouwer property of unicoherent spaces

In a unicoherent, locally connected space, two disjoint closed sets that do not separate two points
one at a time do not separate them together: if `x` and `y` lie in one component of `aᶜ` and in one
component of `bᶜ`, then they lie in one component of `(a ∪ b)ᶜ`. This is the _Phragmén–Brouwer
property_. In particular, if `aᶜ` and `bᶜ` are connected, then `(a ∪ b)ᶜ` is preconnected. For the
complements, this says that two open connected sets covering the space have a connected
intersection, as two closed connected sets have by definition.

The proof finds, for two points in different components of the complement of a set `s`, an open set
that contains one of them and not the other, and whose frontier is preconnected and lies in the
frontier of `s` (`TauCeti.exists_isOpen_isPreconnected_frontier_subset_frontier`). If `s = a ∪ b`,
this frontier lies in `a` or in `b`, and then that set alone separates the two points.

None of this holds on the circle: the sets `{1}` and `{-1}` have connected complements, but their
union does not. In the plane, the sets `ℝ \ {0}` and `{0}` show that both sets have to be closed,
and two closed half-circles with the same end points show that they have to be disjoint. Local
connectedness is needed for the Phragmén–Brouwer property. Let `X` be the cone over the subspace
`{0} ∪ {1 / n | n ≥ 1}` of the real line, let `a` consist of the vertex, and let `b` consist of a
point inside the segment over `0`. The space `X` is unicoherent, and the two parts into which
`a ∪ b` cuts this segment lie in one component of `aᶜ` and in one component of `bᶜ`, but in
different components of `(a ∪ b)ᶜ`.

## Main statements

* `IsClosed.mem_connectedComponentIn_compl_union`: the Phragmén–Brouwer property.
* `IsPreconnected.compl_union`: in a unicoherent, locally connected space, the union of two disjoint
  closed sets with preconnected complements has a preconnected complement.
* `IsPreconnected.inter_of_isOpen_of_union_eq_univ`: two open preconnected sets covering a
  unicoherent, locally connected space have a preconnected intersection.

## References

* K. Kuratowski, _Topology_, Volume II, Academic Press, 1968, §57, II, Theorem 3
* A. H. Stone, _Incidence relations in unicoherent spaces_, Trans. Amer. Math. Soc. 65 (1949),
  427–447, Theorem 1 and §4.2

The results of this file are adapted from an earlier Lean development by Paulo Duarte.

## Tags

unicoherent, connected, locally connected, Phragmén–Brouwer property, separation
-/

public section

open Set TauCeti

variable {X : Type*} [TopologicalSpace X] [UnicoherentSpace X] [LocallyConnectedSpace X]
  {a b s t : Set X} {x y : X}

/-- In a unicoherent, locally connected space, let `x` and `y` be points outside a set `s` that lie
in different connected components of `sᶜ`. Then some open set contains `y` and not `x`, and its
frontier is preconnected and lies in the frontier of `s`. -/
theorem TauCeti.exists_isOpen_isPreconnected_frontier_subset_frontier (hx : x ∉ s) (hy : y ∉ s)
    (hxy : y ∉ connectedComponentIn sᶜ x) :
    ∃ v, IsOpen v ∧ y ∈ v ∧ x ∉ v ∧ IsPreconnected (frontier v) ∧ frontier v ⊆ frontier s := by
  -- `v` is the component of `y` in the complement of the closure of the component of `x`.
  have hyu : y ∉ closure (connectedComponentIn sᶜ x) := fun h ↦
    hxy ((closure_connectedComponentIn_inter_self sᶜ x).subset ⟨h, hy⟩)
  exact ⟨connectedComponentIn (closure (connectedComponentIn sᶜ x))ᶜ y,
    isClosed_closure.isOpen_compl.connectedComponentIn, mem_connectedComponentIn hyu,
    fun h ↦ connectedComponentIn_subset _ _ h (subset_closure (mem_connectedComponentIn hx)),
    isPreconnected_connectedComponentIn.closure.frontier_connectedComponentIn_compl y,
    (frontier_connectedComponentIn_compl_subset_frontier y).trans
      (frontier_closure_subset.trans (frontier_connectedComponentIn_compl_subset_frontier x))⟩

/-- **The Phragmén–Brouwer property.** In a unicoherent, locally connected space, let `a` and `b` be
disjoint closed sets. If two points lie in the same connected component of `aᶜ` and in the same
connected component of `bᶜ`, then they lie in the same connected component of `(a ∪ b)ᶜ`. -/
theorem IsClosed.mem_connectedComponentIn_compl_union (ha : IsClosed a) (hb : IsClosed b)
    (hab : Disjoint a b) (hya : y ∈ connectedComponentIn aᶜ x)
    (hyb : y ∈ connectedComponentIn bᶜ x) : y ∈ connectedComponentIn (a ∪ b)ᶜ x := by
  have hxa : x ∈ aᶜ := connectedComponentIn_nonempty_iff.1 ⟨y, hya⟩
  have hxb : x ∈ bᶜ := connectedComponentIn_nonempty_iff.1 ⟨y, hyb⟩
  by_contra hy
  obtain ⟨v, -, hyv, hxv, hv, hvs⟩ := exists_isOpen_isPreconnected_frontier_subset_frontier
    (not_or_intro hxa hxb) (not_or_intro (connectedComponentIn_subset _ _ hya)
      (connectedComponentIn_subset _ _ hyb)) hy
  -- If `c` contains the frontier of `v`, then the component of `y` in `cᶜ` lies in `v`.
  have key {c : Set X} (hxc : x ∈ cᶜ) (hyc : y ∈ connectedComponentIn cᶜ x) :
      ¬ frontier v ⊆ c := fun hvc ↦ hxv <| connectedComponentIn_subset_of_frontier_subset hyv hvc <|
    connectedComponentIn_eq hyc ▸ mem_connectedComponentIn hxc
  exact ((isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_frontier).1 hv a b ha hb
    (hvs.trans (ha.union hb).frontier_subset) hab).elim (key hxa hya) (key hxb hyb)

namespace IsPreconnected

/-- In a unicoherent, locally connected space, if `a` and `b` are disjoint closed sets with
preconnected complements, then the complement of `a ∪ b` is preconnected. -/
theorem compl_union (hac : IsPreconnected aᶜ) (hbc : IsPreconnected bᶜ) (ha : IsClosed a)
    (hb : IsClosed b) (hab : Disjoint a b) : IsPreconnected (a ∪ b)ᶜ := by
  refine isPreconnected_of_forall_pair fun x hx y hy ↦ ⟨_, connectedComponentIn_subset _ x,
    mem_connectedComponentIn hx, ?_, isPreconnected_connectedComponentIn⟩
  rw [Set.compl_union] at hx hy
  exact ha.mem_connectedComponentIn_compl_union hb hab
    (hac.subset_connectedComponentIn hx.left Subset.rfl hy.left)
    (hbc.subset_connectedComponentIn hx.right Subset.rfl hy.right)

/-- In a unicoherent, locally connected space, two open preconnected sets covering the space have a
preconnected intersection. For closed sets this is `IsPreconnected.inter_of_union_eq_univ`. -/
theorem inter_of_isOpen_of_union_eq_univ (hs : IsPreconnected s) (ht : IsPreconnected t)
    (hso : IsOpen s) (hto : IsOpen t) (h : s ∪ t = univ) : IsPreconnected (s ∩ t) := by
  have hst : Disjoint sᶜ tᶜ := disjoint_compl_left_iff_subset.2 <|
    compl_subset_iff_union.2 (union_comm s t ▸ h)
  simpa only [Set.compl_union, compl_compl] using compl_union (a := sᶜ) (b := tᶜ)
    (by rwa [compl_compl]) (by rwa [compl_compl]) hso.isClosed_compl hto.isClosed_compl hst

end IsPreconnected
