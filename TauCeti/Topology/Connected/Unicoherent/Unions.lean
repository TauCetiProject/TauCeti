/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Paulo Duarte
-/
module

public import TauCeti.Topology.Connected.Unicoherent.Basic
import TauCeti.Data.Set.UnionLift
import TauCeti.Topology.Coherent
import TauCeti.Topology.Connected.TotallyDisconnected
import TauCeti.Topology.Connected.Unicoherent.Cocycle

/-!
# Unions of unicoherent subspaces

A space that is the union of two unicoherent, locally connected subspaces with a connected
intersection is unicoherent, provided that the two subspaces are both closed or both open. More
generally, it is enough that the space carries the topology coherent with the two subspaces: a set
is open as soon as its trace on each of them is open there.

A locally connected space that is the union of a nonempty family of open unicoherent subspaces,
directed by inclusion, is unicoherent. The usual case is an increasing sequence of open sets. Again
it is enough that the space carries the topology coherent with the family, if its members are
unicoherent and locally connected.

In the theorem on two subspaces, connectedness of the intersection is needed: the circle is the
union of two closed arcs that meet in two points
(`TauCeti.exists_isClosed_unicoherentSpace_union_eq_univ_circle`). Some local connectedness is
needed as well. In the closed annulus `{z : ℂ | 1 ≤ ‖z‖ ≤ 2}`, take the two spiral
rays `z = (1 + e ^ (-t)) * e ^ (i * t)` and `z = -(1 + e ^ (-t)) * e ^ (i * t)`, for `0 ≤ t`, which
start on the outer circle and wind towards the inner one. They cut the annulus without its inner
circle into two strips. The closure of each strip is its union with the two rays and the inner
circle, and is unicoherent although it is not locally connected. The two closures cover the annulus
and meet in the union of the two rays and the inner circle, which is connected. But the annulus is
not unicoherent.

In the theorem on directed families, the hypothesis that the sets are open, or that the topology is
coherent with them, cannot be dropped: the circle is the union of an increasing sequence of
unicoherent, locally connected subspaces
(`TauCeti.exists_monotone_unicoherentSpace_iUnion_eq_univ_circle`). Nor can the hypothesis that the
family is directed: the circle is the union of the complements of two distinct points, which are
open and homeomorphic to the real line.

## Main statements

* `Topology.IsCoherentWith.unicoherentSpace_of_union_eq_univ`: a space that carries the topology
  coherent with two unicoherent, locally connected subspaces, which cover it and have a connected
  intersection, is unicoherent.
* `IsClosed.unicoherentSpace_of_union_eq_univ`: a space covered by two closed, unicoherent, locally
  connected subspaces with a connected intersection is unicoherent.
* `IsOpen.unicoherentSpace_of_union_eq_univ`: a locally connected space covered by two open
  unicoherent subspaces with a connected intersection is unicoherent.
* `Topology.IsCoherentWith.unicoherentSpace_of_directed`: a space that carries the topology coherent
  with a nonempty family of unicoherent, locally connected subspaces, which is directed by inclusion
  and covers it, is unicoherent.
* `TauCeti.UnicoherentSpace.of_directed_iUnion`: a locally connected space covered by a nonempty
  family of open unicoherent subspaces, directed by inclusion, is unicoherent.

## Implementation notes

The proofs use cocycles with values in `ℤ`. A `ℤ`-valued cocycle of a cover of the space by two open
sets, that is, a function to `ℤ` which is continuous on the intersection of the two open sets, is a
coboundary on each of the subspaces (`IsOpen.exists_continuousOn_inter_eq_add`), and two solutions
on a preconnected set differ by a constant (`IsPreconnected.exists_eq_add_of_eq_add`).

For two subspaces, this constant on their intersection is added to one of the solutions, and then
they glue to a solution on the whole space. For a directed family, the solutions are normalised to
be `0` at a point `x₀`. If `x₀ ∈ s i ⊆ s k`, then the constant on `s i` is `0`, so the solutions on
the members that contain `x₀` agree on overlaps and glue. Nothing is assumed about the intersection
of two members.

## References

The results of this file are adapted from an earlier Lean development by Paulo Duarte.

* S. Eilenberg, _Transformations continues en circonférence et la topologie du plan_, Fund. Math. 26
  (1936), 61–112, Théorèmes 4 and 8 (the analogues, on metric spaces, of the theorems on two
  subspaces and on increasing unions for continuous logarithms of maps to the circle)
* K. Kuratowski, _Topology_, Volume II, Academic Press, 1968, §57, I, Theorem 5 (the same property,
  for two closed or two open sets) and Theorem 6 (for an increasing sequence of connected sets, each
  in the interior of the next)

## Tags

unicoherent, connected, union, directed, cocycle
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

/-! ### Directed unions -/

/-- A `ℤ`-valued cocycle of two open sets covering a subset `s`, which is unicoherent and locally
connected as a subspace, is the coboundary on `s` of a pair `a`, `b` normalised at a given point
`x₀`: the value at `x₀` of `a`, if `x₀ ∈ U`, or else of `b` is `0`. -/
private theorem IsOpen.exists_continuousOn_inter_eq_add_and_eq_zero {s U V : Set X}
    [UnicoherentSpace s] [LocallyConnectedSpace s] (hU : IsOpen U) (hV : IsOpen V)
    (hsUV : s ⊆ U ∪ V) {g : X → ℤ} (hg : ContinuousOn g (s ∩ (U ∩ V))) (x₀ : X) :
    ∃ a b : X → ℤ, ContinuousOn a (s ∩ U) ∧ ContinuousOn b (s ∩ V) ∧
      (∀ x ∈ s ∩ (U ∩ V), b x = a x + g x) ∧ (x₀ ∈ U → a x₀ = 0) ∧ (x₀ ∉ U → b x₀ = 0) := by
  classical
  obtain ⟨a, b, ha, hb, hab⟩ := hU.exists_continuousOn_inter_eq_add hV hsUV hg
  let c := if x₀ ∈ U then a x₀ else b x₀
  exact ⟨fun x ↦ -c + a x, fun x ↦ -c + b x, continuousOn_const.fun_add ha,
    continuousOn_const.fun_add hb, fun x hx ↦ by simp only [hab x hx, add_assoc],
    fun h ↦ by simp [c, h], fun h ↦ by simp [c, h]⟩

/-- **Directed unions.** Let a space carry the topology coherent with a nonempty family of subsets,
directed by inclusion, which covers it. If every member of the family is unicoherent and locally
connected as a subspace, then the space is unicoherent. -/
theorem Topology.IsCoherentWith.unicoherentSpace_of_directed {ι : Sort*} [Nonempty ι]
    {s : ι → Set X} [∀ i, UnicoherentSpace (s i)] [∀ i, LocallyConnectedSpace (s i)]
    (h : IsCoherentWith (range s)) (hdir : Directed (· ⊆ ·) s) (hs : ⋃ i, s i = univ) :
    UnicoherentSpace X := by
  have hconn (i : ι) : IsConnected (s i) := isConnected_iff_connectedSpace.2 inferInstance
  have := preconnectedSpace_of_directed_iUnion hdir (fun i ↦ (hconn i).isPreconnected) hs
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨x₀, hi₀⟩ := (hconn i₀).nonempty
  have : ConnectedSpace X := { toNonempty := ⟨x₀⟩ }
  refine .of_forall_exists_continuousOn_eq_add (A := ℤ) fun U V hU hV hUV g hg ↦ ?_
  have hcov (t : Set X) : t ⊆ U ∪ V := hUV ▸ subset_univ t
  choose a b ha hb hab ha₀ hb₀ using fun i ↦
    hU.exists_continuousOn_inter_eq_add_and_eq_zero hV (hcov (s i))
      (hg.mono inter_subset_right) x₀
  -- If `x₀ ∈ s i ⊆ s k`, the solutions on `s i` and on `s k` differ by a constant on `s i`, which
  -- is `0` because both are normalised at `x₀`.
  have hsub {i k : ι} (hi : x₀ ∈ s i) (hik : s i ⊆ s k) :
      EqOn (a i) (a k) (s i ∩ U) ∧ EqOn (b i) (b k) (s i ∩ V) := by
    obtain ⟨c, hca, hcb⟩ := (hconn i).isPreconnected.exists_eq_add_of_eq_add hU hV (hcov _)
      (ha i) (hb i) ((ha k).mono (by gcongr)) ((hb k).mono (by gcongr)) (hab i)
      fun x hx ↦ hab k x ⟨hik hx.1, hx.2⟩
    obtain rfl : c = 0 := by
      by_cases hx₀ : x₀ ∈ U
      · simpa [ha₀ _ hx₀] using (hca x₀ ⟨hi, hx₀⟩).symm
      · simpa [hb₀ _ hx₀] using (hcb x₀ ⟨hi, (hcov _ hi).resolve_left hx₀⟩).symm
    exact ⟨fun x hx ↦ by simpa using hca x hx, fun x hx ↦ by simpa using hcb x hx⟩
  -- So the solutions on the members that contain `x₀` agree on overlaps, and they glue.
  have hinter (i j : {i // x₀ ∈ s i}) : EqOn (a i) (a j) (s i ∩ U ∩ (s j ∩ U)) ∧
      EqOn (b i) (b j) (s i ∩ V ∩ (s j ∩ V)) := by
    obtain ⟨k, hik, hjk⟩ := hdir i j
    obtain ⟨hai, hbi⟩ := hsub i.property hik
    obtain ⟨haj, hbj⟩ := hsub j.property hjk
    exact ⟨fun x hx ↦ (hai hx.1).trans (haj hx.2).symm, fun x hx ↦ (hbi hx.1).trans (hbj hx.2).symm⟩
  have : Nonempty {i // x₀ ∈ s i} := ⟨i₀, hi₀⟩
  obtain ⟨a', ha'⟩ := exists_forall_eqOn_of_eqOn_inter fun i j ↦ (hinter i j).1
  obtain ⟨b', hb'⟩ := exists_forall_eqOn_of_eqOn_inter fun i j ↦ (hinter i j).2
  -- Every member of the family lies in one that contains `x₀`.
  have hle (i : ι) : ∃ k : {i // x₀ ∈ s i}, s i ⊆ s k :=
    have ⟨k, hik, hk⟩ := hdir i i₀
    ⟨⟨k, hk hi₀⟩, hik⟩
  choose k hk using hle
  refine ⟨a', b', (h.continuousOn_iff_of_isOpen hU).2 <| forall_mem_range.2 fun i ↦
      ((ha (k i)).congr (ha' (k i))).mono (inter_subset_inter_left U (hk i)),
    (h.continuousOn_iff_of_isOpen hV).2 <| forall_mem_range.2 fun i ↦
      ((hb (k i)).congr (hb' (k i))).mono (inter_subset_inter_left V (hk i)), fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.1 hs x
  rw [ha' (k i) ⟨hk i hi, hx.1⟩, hb' (k i) ⟨hk i hi, hx.2⟩, hab (k i) x ⟨hk i hi, hx⟩]

/-- **Directed unions of open sets.** Let a nonempty family of open sets, directed by inclusion,
cover a locally connected space. If every member of the family is unicoherent as a subspace, then
the space is unicoherent. -/
theorem TauCeti.UnicoherentSpace.of_directed_iUnion [LocallyConnectedSpace X] {ι : Sort*}
    [Nonempty ι] {s : ι → Set X} [∀ i, UnicoherentSpace (s i)] (ho : ∀ i, IsOpen (s i))
    (hdir : Directed (· ⊆ ·) s) (hs : ⋃ i, s i = univ) : UnicoherentSpace X :=
  have (i : ι) := (ho i).locallyConnectedSpace
  IsCoherentWith.unicoherentSpace_of_directed (.of_nhds fun x ↦
    have ⟨i, hi⟩ := iUnion_eq_univ_iff.1 hs x
    ⟨s i, mem_range_self i, (ho i).mem_nhds hi⟩) hdir hs
