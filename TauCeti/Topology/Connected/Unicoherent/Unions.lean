/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Paulo Duarte
-/
module

public import TauCeti.Topology.Connected.Unicoherent.Basic
import TauCeti.Topology.Coherent
import TauCeti.Topology.Connected.TotallyDisconnected
import TauCeti.Topology.Connected.Unicoherent.Cocycle

/-!
# Unions of two unicoherent subspaces

A space that is the union of two unicoherent, locally connected subspaces with a connected
intersection is unicoherent, provided that the two subspaces are both closed or both open. More
generally, it is enough that the space carries the topology coherent with the two subspaces: a set
is open as soon as its trace on each of them is open there.

Connectedness of the intersection is needed: the circle is the union of two closed arcs that meet in
two points (`TauCeti.exists_isClosed_unicoherentSpace_union_eq_univ_circle`). Some local
connectedness is needed as well. In the closed annulus `{z : ℂ | 1 ≤ ‖z‖ ≤ 2}`, take the two spiral
rays `z = (1 + e ^ (-t)) * e ^ (i * t)` and `z = -(1 + e ^ (-t)) * e ^ (i * t)`, for `0 ≤ t`, which
start on the outer circle and wind towards the inner one. They cut the annulus without its inner
circle into two strips. The closure of each strip is its union with the two rays and the inner
circle, and is unicoherent although it is not locally connected. The two closures cover the annulus
and meet in the union of the two rays and the inner circle, which is connected. But the annulus is
not unicoherent.

## Main statements

* `Topology.IsCoherentWith.unicoherentSpace_of_union_eq_univ`: a space that carries the topology
  coherent with two unicoherent, locally connected subspaces, which cover it and have a connected
  intersection, is unicoherent.
* `IsClosed.unicoherentSpace_of_union_eq_univ`: a space covered by two closed, unicoherent, locally
  connected subspaces with a connected intersection is unicoherent.
* `IsOpen.unicoherentSpace_of_union_eq_univ`: a locally connected space covered by two open
  unicoherent subspaces with a connected intersection is unicoherent.

## Implementation notes

The proof uses cocycles with values in `ℤ`. A `ℤ`-valued cocycle of a cover of the space by two open
sets, that is, a function to `ℤ` which is continuous on the intersection of the two open sets, is a
coboundary on each of the two subspaces (`IsOpen.exists_continuousOn_inter_eq_add`). On the
connected intersection of the subspaces the two solutions differ by a constant
(`IsPreconnected.exists_eq_add_of_eq_add`), so after adding it to one of them they glue to a
solution on the whole space.

## References

The results of this file are adapted from an earlier Lean development by Paulo Duarte.

* S. Eilenberg, _Transformations continues en circonférence et la topologie du plan_, Fund. Math. 26
  (1936), 61–112, Théorème 4 (the analogous theorem for continuous logarithms of maps to the circle,
  on metric spaces)
* K. Kuratowski, _Topology_, Volume II, Academic Press, 1968, §57, I, Theorem 5 (the same property,
  for two closed or two open sets)

## Tags

unicoherent, connected, union, cocycle
-/

public section

open Set Topology TauCeti

variable {X : Type*} [TopologicalSpace X] {A B : Set X} [UnicoherentSpace A] [UnicoherentSpace B]

/-- **Union theorem.** Let `A` and `B` be two subsets covering a space which carries the topology
coherent with them. If `A` and `B` are unicoherent and locally connected as subspaces and `A ∩ B` is
connected, then the space is unicoherent. -/
theorem Topology.IsCoherentWith.unicoherentSpace_of_union_eq_univ [LocallyConnectedSpace A]
    [LocallyConnectedSpace B] (h : IsCoherentWith {A, B}) (hAB : A ∪ B = univ)
    (hc : IsConnected (A ∩ B)) : UnicoherentSpace X := by
  classical
  have : ConnectedSpace X := connectedSpace_iff_univ.2 <| hAB ▸ .union hc.nonempty
    (isConnected_iff_connectedSpace.2 inferInstance)
    (isConnected_iff_connectedSpace.2 inferInstance)
  refine .of_forall_exists_continuousOn_eq_add (A := ℤ) fun U V hU hV hUV g hg ↦ ?_
  have hcov (s : Set X) : s ⊆ U ∪ V := hUV ▸ subset_univ s
  obtain ⟨a, b, ha, hb, hab⟩ := hU.exists_continuousOn_inter_eq_add hV (hcov A)
    (hg.mono inter_subset_right)
  obtain ⟨a', b', ha', hb', hab'⟩ := hU.exists_continuousOn_inter_eq_add hV (hcov B)
    (hg.mono inter_subset_right)
  -- The two solutions differ by a constant `κ` on `A ∩ B`; add it to the solution on `B`.
  obtain ⟨κ, hκa, hκb⟩ := hc.isPreconnected.exists_eq_add_of_eq_add hU hV (hcov _)
    (ha.mono (by grind)) (hb.mono (by grind)) (ha'.mono (by grind)) (hb'.mono (by grind))
    (fun x hx ↦ hab x (by grind)) fun x hx ↦ hab' x (by grind)
  refine ⟨_, _, h.continuousOn_piecewise hU ha (continuousOn_const.fun_add ha') hκa,
    h.continuousOn_piecewise hV hb (continuousOn_const.fun_add hb') hκb, fun x hx ↦ ?_⟩
  by_cases hxA : x ∈ A
  · simp only [piecewise_eq_of_mem _ _ _ hxA, hab x ⟨hxA, hx⟩]
  · have hxB : x ∈ B := (hAB.ge (mem_univ x)).resolve_left hxA
    simp only [piecewise_eq_of_notMem _ _ _ hxA, hab' x ⟨hxB, hx⟩, add_assoc]

/-- **Union theorem for closed sets.** Let two closed sets `A` and `B` cover a space. If `A` and `B`
are unicoherent and locally connected as subspaces and `A ∩ B` is connected, then the space is
unicoherent. -/
theorem IsClosed.unicoherentSpace_of_union_eq_univ [LocallyConnectedSpace A]
    [LocallyConnectedSpace B] (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ)
    (hc : IsConnected (A ∩ B)) : UnicoherentSpace X :=
  IsCoherentWith.unicoherentSpace_of_union_eq_univ (.of_continuous_prop fun _ hf ↦
    continuousOn_univ.1 <| hAB ▸ (hf A (mem_insert A {B})).union_of_isClosed
      (hf B (mem_insert_of_mem A rfl)) hA hB) hAB hc

/-- **Union theorem for open sets.** Let two open sets `A` and `B` cover a locally connected space.
If `A` and `B` are unicoherent as subspaces and `A ∩ B` is connected, then the space is
unicoherent. -/
theorem IsOpen.unicoherentSpace_of_union_eq_univ [LocallyConnectedSpace X] (hA : IsOpen A)
    (hB : IsOpen B) (hAB : A ∪ B = univ) (hc : IsConnected (A ∩ B)) : UnicoherentSpace X :=
  have := hA.locallyConnectedSpace
  have := hB.locallyConnectedSpace
  IsCoherentWith.unicoherentSpace_of_union_eq_univ (.of_nhds fun x ↦ (hAB.ge (mem_univ x)).elim
    (fun h ↦ ⟨A, mem_insert A {B}, hA.mem_nhds h⟩)
    fun h ↦ ⟨B, mem_insert_of_mem A rfl, hB.mem_nhds h⟩) hAB hc
