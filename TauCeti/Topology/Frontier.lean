/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Order.Lattice.Nat
import TauCeti.Order.Iterate
import TauCeti.Topology.Closure

/-!
# Elementary frontier lemmas

This file covers straddling, splitting a domain in two, clinging to it from inside,
the frontier of an image and first exit from a set.
Each is the topological core of a step that a boundary argument would otherwise carry out inside
a concrete space. The list is open-ended; nothing below depends on how many entries it has.

Also recorded here is the sublevel-set lemma `TauCeti.exists_isOpen_subset_pos_forall_frontier_le`:
if `u` and `w` are continuous on the closure of an open set `Ω`, `w` lies below `u` on the frontier
of `Ω` and above it at a point of `Ω`, then `Ω ∩ {u < w}` is an open subset of `Ω` whose closure
lies in `Ω` and on whose frontier `w ≤ u`. Its variant
`LowerSemicontinuousOn.le_of_mem_frontier_inter_preimage_Ioi` needs no strict inequality, no
continuity on the closure and no openness: if `f` is lower semicontinuous on `interior U` and
`f ≤ a` on `frontier U`, then `f ≤ a` on the frontier of the superlevel set `U ∩ {a < f}`.

## A connected set that straddles a set meets its frontier

A preconnected set that meets both a set `V` and its complement must meet `frontier V`: it cannot
cross from the inside of `V` to the outside without touching the boundary. This is the
intermediate-value principle in its purely topological form, and it is the mechanism by which a
*path* leaving a set produces a *boundary point* of that set.

Mathlib records the two extreme cases — `frontier_eq_empty_iff` and `nonempty_frontier_iff` say
that in a preconnected *space* the frontier of `V` is empty exactly when `V` is `∅` or `univ` — but
not this relative form, which is the one an argument along a segment or a path needs. No hypothesis
is placed on `V`; only preconnectedness of the straddling set is used.

The proof is the standard clopen argument: the complement of `frontier V` is the disjoint union of
the two open sets `interior V` and `interior Vᶜ` (`compl_frontier_eq_union_interior`), so a
preconnected set avoiding the frontier lies inside one of them, and then it misses `V` entirely or
is contained in `V` entirely.

## First exit from a set

Consider an increasing family of connected sets. If one stage lies in `C` and the next
leaves `C`, the next stage meets the frontier of `C`. In rescaling arguments for expanding
maps, the stages are images of successive iterates of a compact connected set.
Suppose each fixed stage eventually lies in `C` and, for each fixed `m`, stage `j i - m`
eventually leaves `C`. Then the last stage `T i` in `C` and the gap `j i - T i` both
tend to infinity.

## Where the boundary of the image of one side of a split domain can lie

Split a set `U` into two pieces `s` and `t` that a map `f` sends to *disjoint open* sets, plus a
remainder `u`. Then `frontier (f '' s) ⊆ f '' u ∪ frontier (f '' U)`
(`TauCeti.frontier_image_subset_image_union_frontier_image`): the boundary of the image of one side
consists of images of the remainder — the cut — and of boundary points of the whole image, and of
nothing else.

The proof is a three-way case split. A point `p` of `frontier (f '' s)` lies in `closure (f '' U)`,
so if it is not on `frontier (f '' U)` it is a value `f w` with `w` in one of the three covering
sets. It cannot come from `s`, since `f '' s` is open and therefore disjoint from its own frontier;
and it cannot come from `t`, since `f '' t` is then an open neighbourhood of `p`, which must meet
`f '' s`, contradicting disjointness of the two images. So `w ∈ u`.

The source carries no topology; the sides enter topologically only through their images, which are
asked to be open and disjoint, and that is all the argument uses of them. What is asked of the
sides themselves is purely set-theoretic: `s ⊆ U` and the covering `U ⊆ s ∪ t ∪ u`. In particular
`t` need not lie in `U`, and neither side need be open or disjoint from the other. A consumer whose
map is open and injective on two disjoint open sides supplies both image hypotheses, as the
conformal one below does through the open mapping theorem and `Disjoint.image`.

## When taking the image commutes with taking the frontier

Suppose `closure (f '' s) = f '' closure s` and `f '' interior s ⊆ interior (f '' s)`.
Then `frontier (f '' s) = f '' frontier s` exactly when `f '' frontier s` is disjoint from
`interior (f '' s)`. The proof compares the frontiers as set differences of closure and interior.

An open map supplies the interior inclusion via `IsOpenMap.image_interior_subset`. For a map into
a Hausdorff space with `hs : IsCompact (closure s)` and `hf : ContinuousOn f (closure s)`,
`(image_closure_of_isCompact hs hf).symm` supplies the closure equality.

The relatively compact open-set result used to project a lifted cell of a geodesic filling
under an open covering map motivates this criterion. The source is
`shuxuezhuyi/lean-low-dimensional-topology`, copyright (c) 2026 The
gpt-lean-low-dimensional-topology authors, released under Apache 2.0 as described in its LICENSE
file.
[Public source](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Hyperbolic/FillingCellBoundary.lean#L23-L39)
[License](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE)

## What a set's frontier sees of a subset

A subset `A` of a set `V` cannot reach `frontier V` except through its own frontier:

> `frontier V ∩ closure A = frontier V ∩ frontier A`

(`TauCeti.frontier_inter_closure_eq_frontier_inter_frontier`). The reason is that `closure A` is
`A ∪ frontier A`, and a point of `A` on `frontier V` is already on `frontier A`: it is adherent to
`A` and, since `interior A ⊆ interior V`, it is not interior to `A`. So the part of `frontier V`
that `A` clings to has two interchangeable descriptions — as the reach of `closure A`, and as the
meeting of two frontiers. The first is the one an argument about limits of points of `A` produces;
the second is the one a diameter estimate consumes, `frontier` being where the estimates of a
domain-splitting argument live.

## A local defining function takes its boundary value on the frontier

If, on an open set `U`, a set `D` is the superlevel set `{a ≤ f}` of a function `f` with values in
a linear order with closed order topology, then `f x = a` at every frontier point `x ∈ U` of `D`
at which `f` is continuous (`TauCeti.eq_of_mem_frontier_of_mem_iff_le`). Where `a < f x`,
continuity puts a whole neighbourhood of `x` in `D`, so `x` is interior to `D`; where `f x < a`, it
puts a whole neighbourhood of `x` outside `D`, so `x` is not adherent to `D`. Neither `D` nor `f`
needs any further hypothesis: `D` need not be closed, and `f` need only be continuous at `x`.

## Consumers

`TauCeti/Topology/Homeomorph/Iterate.lean` uses the first exit result to find a point
on the frontier after rescaling by iterates of a homeomorphism.

The straddling, splitting and clinging lemmas serve Carathéodory's boundary correspondence for
conformal maps. The first does so through `TauCeti/Analysis/Normed/Module/DiamFrontier.lean`: a
ray leaving a bounded set crosses its frontier, which is what makes the frontier of such a set as
wide as the set itself. The second is the splitting step of
`TauCeti/Analysis/Complex/Conformal/CutDiameter.lean`, where `s` and `t` are the two sides of a
circular crosscut of a domain and `u` is the crosscut arc. The third is what lets
`TauCeti/Analysis/Complex/Conformal/ClusterSet.lean` identify the boundary piece that one side of
such a crosscut cuts off, whose description as a union of cluster sets is naturally a statement
about a closure. The bound `TauCeti.frontier_image_subset_of_closure_subset` is used for a partial
homeomorphism of a real coordinate space. Nothing here is specific to any of those uses; no lemma
mentions a metric, let alone a holomorphic map.

## Main results

* `Filter.Eventually.exists_tendsto_atTop_and_inter_frontier_nonempty` locates the first exit
  of increasing families of connected sets and gives a frontier point at that stage.
* `IsPreconnected.exists_tendsto_atTop_and_mem_frontier_of_subset_image` gives the corresponding
  scales and frontier points for images of iterates.

* `TauCeti.notMem_frontier_iff_eventually` — a point lies off the frontier of a set exactly when
  membership in the set is constant near the point.
* `IsPreconnected.inter_frontier_nonempty` — a preconnected set meeting both a set and its
  complement meets the frontier of that set.
* `IsPreconnected.subset_of_disjoint_frontier` — a preconnected set that meets a set and misses its
  frontier lies in that set.
* `TauCeti.frontier_subset_frontier_of_forall_connectedComponentIn_compl_subset` — in a locally
  connected space, if `K ⊆ S` and every component of `Kᶜ` meeting `S` lies in `S`, then
  `frontier S ⊆ frontier K`.
* `TauCeti.frontier_image_subset_image_union_frontier_image` — for a set split into two sides with
  disjoint open images plus a remainder, the frontier of the image of the side lying in that set
  lies on the image of the remainder and on the frontier of the image of the whole.
* `TauCeti.frontier_inter_closure_eq_frontier_inter_frontier` — the frontier of a set meets the
  closure of a subset exactly where it meets that subset's frontier.
* `TauCeti.closure_subset_interior_of_subset_of_disjoint_frontier` — the closure of a subset
  lies in the larger set's interior when the two frontiers are disjoint.
* `Disjoint.frontier_subset_frontier_union_of_disjoint_closure` — the frontier of one of two
  separated sets lies in the frontier of their union.
* `IsClosed.forall_mem_of_forall_mem_closure_interior` — a property holds on a closed set once
  it holds on its frontier and follows, on the closure of its interior, from holding on the
  frontier of its interior.
* `TauCeti.frontier_image_subset_of_closure_subset` — for an open map whose image closure adds at
  most a set `t`, the frontier of an image lies on the image of the frontier, together with `t`.
* `TauCeti.frontier_image_eq_image_frontier_iff` — under closure equality and interior inclusion,
  the frontier of the image is the image of the frontier exactly when that image of the frontier
  is disjoint from the interior of the image.
* `IsOpenMap.isClosed_preimage_iff_disjoint_frontier` — the preimage of an open set under a
  continuous open map is closed exactly when the range is disjoint from its frontier.
* `LowerSemicontinuousOn.le_of_mem_frontier_inter_preimage` — a function `f` lower semicontinuous
  on `interior U` and at most `a` on `frontier U` is at most `a` on the frontier of
  `U ∩ f ⁻¹' t`, for every `t` containing all values above `a`.
* `LowerSemicontinuousOn.le_of_mem_frontier_inter_preimage_Ioi` — the case of the superlevel set
  `{a < f}`.
* `LowerSemicontinuousOn.le_of_mem_frontier_inter_preimage_Ici` — the case of a closed superlevel
  set `{c ≤ f}` with `m < c` or `m = c`, where `f ≤ m` on the frontier.
* `TauCeti.eq_of_mem_frontier_of_mem_iff_le` — a function whose superlevel set `{a ≤ f}` agrees
  with a set on an open set takes the value `a` at the frontier points of the set in that open
  set where it is continuous.
* `TauCeti.nonneg_of_forall_abs_le_frontier` — a bound for the absolute value of a function on the
  frontier of a nonempty compact set in a preconnected noncompact space is nonnegative.
* `IsOpen.frontier_sdiff_of_isClosed` — the frontier of an open set with a closed subset removed.
* `IsOpen.frontier_sdiff_biUnion` — the frontier of an open set with finitely many
  pairwise-disjoint closed subsets removed.
-/

public section

namespace TauCeti

open Filter Set
open scoped Topology

section Straddle

variable {X : Type*} [TopologicalSpace X] {S V : Set X}

/-- A point lies off the frontier of `V` exactly when membership in `V` is constant near it. -/
theorem notMem_frontier_iff_eventually {x : X} :
    x ∉ frontier V ↔ ∀ᶠ y in 𝓝 x, y ∈ V ↔ x ∈ V := by
  by_cases hx : x ∈ V
  · rw [← mem_interior_iff_notMem_frontier hx, mem_interior_iff_mem_nhds]
    simp [hx, Filter.Eventually]
  · rw [← frontier_compl, ← mem_interior_iff_notMem_frontier (mem_compl hx),
      mem_interior_iff_mem_nhds]
    simp [hx, Filter.Eventually, compl_def]

/-- **A preconnected set missing the frontier lies in the interior or in the exterior.** If `S` is
preconnected and disjoint from `frontier V`, then `S ⊆ interior V` or `S ⊆ (closure V)ᶜ`. -/
theorem _root_.IsPreconnected.subset_interior_or_subset_compl_closure (hS : IsPreconnected S)
    (h : Disjoint S (frontier V)) : S ⊆ interior V ∨ S ⊆ (closure V)ᶜ := by
  have hsub : S ⊆ interior V ∪ interior Vᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact fun x hx hxf => h.le_bot ⟨hx, hxf⟩
  rw [interior_compl] at hsub
  exact hS.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left (interior_subset.trans subset_closure)) hsub

/-- A preconnected set missing the frontier of a set `V` lies in `interior V` or in `Vᶜ`. -/
theorem _root_.IsPreconnected.subset_interior_or_subset_compl (hS : IsPreconnected S)
    (h : Disjoint S (frontier V)) : S ⊆ interior V ∨ S ⊆ Vᶜ :=
  (hS.subset_interior_or_subset_compl_closure h).imp_right
    fun hc ↦ hc.trans (compl_subset_compl.2 subset_closure)

/-- **A preconnected set that meets both a set and its complement meets its frontier.** If `S` is
preconnected and contains a point of `V` and a point outside `V`, then `S` meets `frontier V`.

Nothing is assumed about `V`; a preconnected set missing the frontier is confined to the interior
or to the exterior of `V` and therefore cannot straddle `V`. -/
theorem _root_.IsPreconnected.inter_frontier_nonempty (hS : IsPreconnected S)
    (h₁ : (S ∩ V).Nonempty) (h₂ : (S \ V).Nonempty) : (S ∩ frontier V).Nonempty := by
  by_contra hcon
  rcases hS.subset_interior_or_subset_compl_closure
    (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hcon)) with h | h
  · obtain ⟨x, hxS, hxV⟩ := h₂
    exact hxV (interior_subset (h hxS))
  · obtain ⟨x, hxS, hxV⟩ := h₁
    exact h hxS (subset_closure hxV)

/-- A preconnected set that meets `V` and misses its frontier lies in `V`: otherwise it would
straddle `V` and so meet `frontier V`. -/
theorem _root_.IsPreconnected.subset_of_disjoint_frontier (hS : IsPreconnected S)
    (hdisj : Disjoint S (frontier V)) (hmeet : (S ∩ V).Nonempty) : S ⊆ V := by
  by_contra h
  obtain ⟨p, hpS, hpf⟩ := hS.inter_frontier_nonempty hmeet (Set.not_subset.mp h)
  exact hdisj.le_bot ⟨hpS, hpf⟩

/-- A preconnected set containing a point outside an open set avoids the open set entirely if
their intersection misses a neighbourhood of its frontier. -/
theorem _root_.IsPreconnected.disjoint_of_frontier_neighborhood {A U : Set X}
    (hA : IsPreconnected A) (hV : IsOpen V) (hU : IsOpen U)
    (hfront : frontier V ⊆ U) (havoid : Disjoint (A ∩ V) U) (hout : (A \ V).Nonempty) :
    Disjoint A V := by
  let W : Set A := Subtype.val ⁻¹' V
  have hW : IsClosed W := by
    have heq : (Subtype.val : A → X) ⁻¹' closure (A ∩ V) = W := by
      ext x
      constructor
      · intro hx
        have hxcl : (x : X) ∈ closure V := closure_mono inter_subset_right hx
        by_contra hxV
        exact disjoint_left.mp (havoid.closure_left hU) hx
          (hfront ⟨hxcl, hV.interior_eq.symm ▸ hxV⟩)
      · intro hx
        exact subset_closure ⟨x.property, hx⟩
    rw [← heq]
    exact isClosed_closure.preimage continuous_subtypeVal
  have hWc : IsClosed Wᶜ := (hV.preimage continuous_subtypeVal).isClosed_compl
  let _ : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp hA
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_univ W Wᶜ hW hWc
      (by simp) (by simp) with hall | hnone
  · obtain ⟨x, hxA, hxV⟩ := hout
    exact (hxV (hall (mem_univ (⟨x, hxA⟩ : A)))).elim
  · exact disjoint_left.mpr fun x hxA hxV ↦ hnone (mem_univ (⟨x, hxA⟩ : A)) hxV

/-- **The connected component of a point in the complement of a set `F` stays inside any set
containing the point whose frontier lies in `F`.** Otherwise the component, being preconnected,
would meet both the set and its complement, hence its frontier, which lies in `F`. No hypothesis
places the point outside `F`: for a point of `F` the component is empty. -/
theorem connectedComponentIn_subset_of_frontier_subset {F : Set X} {x₀ : X} (hs : x₀ ∈ V)
    (hfr : frontier V ⊆ F) : connectedComponentIn Fᶜ x₀ ⊆ V := by
  by_contra h
  have hout := nonempty_of_not_subset h
  -- the component is nonempty, so `x₀` lies outside `F` and hence in its own component
  have hx₀ := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp
    (hout.mono sdiff_subset))
  obtain ⟨p, hpC, hpf⟩ :=
    isPreconnected_connectedComponentIn.inter_frontier_nonempty ⟨x₀, hx₀, hs⟩ hout
  exact connectedComponentIn_subset _ _ hpC (hfr hpf)

/-- In a locally connected space, if `K ⊆ S` and every component of `Kᶜ` meeting `S` lies in `S`,
then the frontier of `S` lies in the frontier of `K`. -/
theorem frontier_subset_frontier_of_forall_connectedComponentIn_compl_subset
    [LocallyConnectedSpace X] {K S : Set X} (hKS : K ⊆ S)
    (hS : ∀ y ∈ S, connectedComponentIn Kᶜ y ⊆ S) : frontier S ⊆ frontier K := by
  intro x hx
  refine ⟨?_, ?_⟩
  · by_contra hxclK
    have hxKc : x ∈ interior Kᶜ := by
      have hx' : x ∈ (closure K)ᶜ := hxclK
      simpa [interior_compl] using hx'
    set W := connectedComponentIn (interior Kᶜ) x
    have hWopen : IsOpen W := isOpen_interior.connectedComponentIn
    have hxW : x ∈ W := mem_connectedComponentIn hxKc
    have hWsubKc : W ⊆ Kᶜ :=
      (connectedComponentIn_subset (interior Kᶜ) x).trans interior_subset
    obtain ⟨y, hyW, hyS⟩ := mem_closure_iff.mp hx.1 W hWopen hxW
    have hWy : W ⊆ connectedComponentIn Kᶜ y :=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn hyW hWsubKc
    exact hx.2 (interior_maximal (fun z hz => hS y hyS (hWy hz)) hWopen hxW)
  · intro hxint
    exact hx.2 (interior_mono hKS hxint)

end Straddle

/-- Suppose that, eventually along `l`, each `F i` is an increasing family of connected sets.
Each fixed stage eventually lies in `C`, but the stage `j i - m` eventually leaves `C` for
each fixed `m`. Then the last stage `T i` in `C` and the gap `j i - T i` both tend to infinity.
The next stage eventually meets the frontier of `C`. -/
theorem _root_.Filter.Eventually.exists_tendsto_atTop_and_inter_frontier_nonempty
    {ι Y : Type*} [TopologicalSpace Y] {l : Filter ι}
    {F : ι → ℕ → Set Y} {C : Set Y} {j : ι → ℕ}
    (hmono : ∀ᶠ i in l, Monotone (F i)) (hconn : ∀ᶠ i in l, ∀ n, IsConnected (F i n))
    (hfixed : ∀ n, ∀ᶠ i in l, F i n ⊆ C)
    (hexit : ∀ m, ∀ᶠ i in l, ¬ F i (j i - m) ⊆ C) :
    ∃ T : ι → ℕ, Tendsto T l atTop ∧ Tendsto (fun i ↦ j i - T i) l atTop ∧
      ∀ᶠ i in l, F i (T i) ⊆ C ∧ ¬ F i (T i + 1) ⊆ C ∧
        (F i (T i + 1) ∩ frontier C).Nonempty := by
  let S (i : ι) := {n | F i n ⊆ C}
  let T (i : ι) := sSup (S i)
  have hmax : ∀ᶠ i in l, IsGreatest (S i) (T i) := by
    filter_upwards [hfixed 0, hexit 0, hmono] with i h₀ he hm
    rw [Nat.sub_zero] at he
    have hs : (S i).Nonempty := ⟨0, h₀⟩
    refine hs.isGreatest_csSup ((Set.finite_Iic (j i)).subset ?_)
    intro n hn
    exact le_of_not_gt fun h ↦ he ((hm h.le).trans hn)
  refine ⟨T, tendsto_atTop.2 fun n ↦ ?_, tendsto_atTop.2 fun m ↦ ?_, ?_⟩
  · filter_upwards [hmax, hfixed n] with i hi hn
    exact hi.2 hn
  · filter_upwards [hmax, hexit m, hmono] with i hi he hm
    have hlt : T i < j i - m :=
      lt_of_not_ge fun h ↦ he ((hm h).trans hi.1)
    omega
  · filter_upwards [hmax, hmono, hconn] with i hi hm hc
    have hs : F i (T i) ⊆ C := hi.1
    have he : ¬ F i (T i + 1) ⊆ C := fun h ↦ Nat.not_succ_le_self _ (hi.2 h)
    obtain ⟨x, hx⟩ := (hc (T i)).nonempty
    exact ⟨hs, he, (hc _).isPreconnected.inter_frontier_nonempty
      ⟨x, hm (Nat.le_succ _) hx, hs hx⟩ (Set.not_subset.mp he)⟩

/-- Let `B` be preconnected with `B ⊆ D '' B`. Suppose that eventually along `l` each
composite `f i ∘ D^[n]` is continuous on `B` for all `n`. For each fixed `n`, suppose
`f i` eventually maps `D^[n] '' B` into `C`. For each fixed `m`, suppose `f i`
eventually sends some point of `D^[j i - m] '' B` outside `C`.
Then there are scales `T i` such that both `T i` and `j i - T i` tend to infinity.
Eventually `f i` maps `D^[T i] '' B` into `C`, and the image of `D^[T i + 1] '' B`
leaves `C` for the first time and meets its frontier. -/
theorem _root_.IsPreconnected.exists_tendsto_atTop_and_mem_frontier_of_subset_image
    {ι X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {l : Filter ι}
    {D : X → X} {B : Set X} {f : ι → X → Y} {C : Set Y} {j : ι → ℕ}
    (hc : IsPreconnected B) (hs : B ⊆ D '' B)
    (hf : ∀ᶠ i in l, ∀ n : ℕ, ContinuousOn (f i ∘ D^[n]) B)
    (hcontrol : ∀ n : ℕ, ∀ᶠ i in l, MapsTo (f i) (D^[n] '' B) C)
    (hexit : ∀ m, ∀ᶠ i in l, ∃ x ∈ D^[j i - m] '' B, f i x ∉ C) :
    ∃ T : ι → ℕ, Tendsto T l atTop ∧ Tendsto (fun i ↦ j i - T i) l atTop ∧
      ∀ᶠ i in l, MapsTo (f i) (D^[T i] '' B) C ∧
        (∃ x ∈ D^[T i + 1] '' B, f i x ∉ C) ∧
        ∃ z ∈ B, f i (D^[T i + 1] z) ∈ frontier C := by
  let F (i : ι) (n : ℕ) := f i '' (D^[n] '' B)
  have hmono : ∀ᶠ i in l, Monotone (F i) := Eventually.of_forall fun i ↦
    (Set.monotone_image (f := f i)).comp (Set.monotone_image_iterate_of_subset_image hs)
  have hconn : ∀ᶠ i in l, ∀ n, IsConnected (F i n) := by
    filter_upwards [hf, hexit 0] with i hi hi'
    obtain ⟨_, ⟨x, hx, _⟩, _⟩ := hi'
    have hb : IsConnected B := ⟨⟨x, hx⟩, hc⟩
    intro n
    simpa only [F, Set.image_image, Function.comp_def] using hb.image _ (hi n)
  have hfixed (n) : ∀ᶠ i in l, F i n ⊆ C :=
    (hcontrol n).mono fun _ hi ↦ hi.image_subset
  have he (m) : ∀ᶠ i in l, ¬ F i (j i - m) ⊆ C := by
    simpa only [F, Set.not_subset, Set.exists_mem_image] using hexit m
  obtain ⟨T, ht, hgap, hfirst⟩ := hmono.exists_tendsto_atTop_and_inter_frontier_nonempty
    (F := F) (j := j) hconn hfixed he
  refine ⟨T, ht, hgap, ?_⟩
  filter_upwards [hfirst] with i hi
  obtain ⟨hin, hout, hfront⟩ := hi
  refine ⟨mapsTo_iff_image_subset.mpr hin, ?_, ?_⟩
  · simpa only [F, Set.not_subset, Set.exists_mem_image] using hout
  · simpa only [F, Set.inter_nonempty_iff_exists_left, Set.exists_mem_image] using hfront

section ImageSplit

variable {X Y : Type*} [TopologicalSpace Y] {f : X → Y} {U s t u : Set X}

/-- **The boundary of the image of one side of a split domain lies on the image of the remainder
and on the boundary of the image of the domain.** If `U` is covered by two sets `s`, `t` with
disjoint open images together with a third set `u`, and `s ⊆ U`, then
`frontier (f '' s) ⊆ f '' u ∪ frontier (f '' U)`.

The conclusion is about `s`, the side that is asked to lie in `U`. The argument treats the two
sides alike apart from that, so a consumer with `t ⊆ U` in hand bounds `t` as well by swapping
their roles.

A frontier point of `f '' s` lies in `closure (f '' U)`, so if it is not a frontier point of
`f '' U` it is a value `f w` with `w` in one of the three covering sets: `w ∈ s` would place it
inside the open set `f '' s`, which is disjoint from its own frontier, and `w ∈ t` inside the open
set `f '' t`, which meets `f '' s` because the point is in its closure, contradicting disjointness
of the two images. So `w ∈ u`.

The source carries no topology at all: `U` and the three sets covering it are constrained only by
the two set-theoretic hypotheses `hsU : s ⊆ U` and `hcov : U ⊆ s ∪ t ∪ u`, while every topological
hypothesis, and the conclusion, lives in the target. In particular `t` need not lie in `U`, and
the two sides need be neither open nor disjoint nor separated by injectivity — only their images
need be open and disjoint, which is what the argument uses and what an injective open map on two
disjoint open sides supplies. -/
theorem frontier_image_subset_image_union_frontier_image (hfs : IsOpen (f '' s))
    (hft : IsOpen (f '' t)) (hst : Disjoint (f '' s) (f '' t)) (hsU : s ⊆ U)
    (hcov : U ⊆ s ∪ t ∪ u) :
    frontier (f '' s) ⊆ f '' u ∪ frontier (f '' U) := by
  intro p hp
  have hpΩ : p ∈ closure (f '' U) := closure_mono (image_mono hsU) hp.1
  rw [closure_eq_self_union_frontier] at hpΩ
  rcases hpΩ with hpin | hpfr
  · obtain ⟨w, hw, rfl⟩ := hpin
    rcases hcov hw with (hws | hwt) | hwu
    · exact (hfs.inter_frontier_eq.subset ⟨mem_image_of_mem f hws, hp⟩).elim
    · obtain ⟨q, hqt, hqs⟩ := mem_closure_iff.mp hp.1 _ hft (mem_image_of_mem f hwt)
      exact absurd hqs (disjoint_right.mp hst hqt)
    · exact Or.inl (mem_image_of_mem f hwu)
  · exact Or.inr hpfr

end ImageSplit

section Inside

variable {X : Type*} [TopologicalSpace X] {A V : Set X}

/-- **The frontier of a set meets the closure of a subset exactly where it meets that subset's
frontier.** For any `A ⊆ V`,

> `frontier V ∩ closure A = frontier V ∩ frontier A`.

Writing `closure A` as `A ∪ frontier A`, the first piece brings nothing new: a point of `A` on
`frontier V` is adherent to `A` and is kept out of `interior A` by `interior A ⊆ interior V`, so it
already lies on `frontier A`. Only the inclusion `A ⊆ V` is used — `V` need be neither open nor
closed, and `A` is arbitrary.

So the part of `frontier V` that `A` clings to may be described either as its meeting with
`closure A` or as its meeting with `frontier A`. An argument about limits of points of `A` produces
the first; a diameter estimate obtained by splitting `V` into pieces consumes the second. -/
theorem frontier_inter_closure_eq_frontier_inter_frontier (hAV : A ⊆ V) :
    frontier V ∩ closure A = frontier V ∩ frontier A := by
  rw [closure_eq_self_union_frontier, inter_union_distrib_left]
  refine union_eq_right.mpr fun x hx =>
    ⟨hx.1, (mem_frontier_iff_notMem_interior hx.2).mpr fun hint => ?_⟩
  exact (mem_frontier_iff_notMem_interior (hAV hx.2)).mp hx.1 (interior_mono hAV hint)

/-- The closure of a subset with disjoint frontier lies in the larger set's interior. -/
theorem closure_subset_interior_of_subset_of_disjoint_frontier {B C : Set X}
    (hsubset : B ⊆ C) (hdisjoint : Disjoint (frontier B) (frontier C)) :
    closure B ⊆ interior C := by
  intro x hx
  rw [← closure_sdiff_frontier]
  refine ⟨closure_mono hsubset hx, fun hxC ↦ ?_⟩
  have hxBC : x ∈ frontier C ∩ frontier B := by
    rw [← frontier_inter_closure_eq_frontier_inter_frontier hsubset]
    exact ⟨hxC, hx⟩
  exact Set.disjoint_left.mp hdisjoint hxBC.2 hxBC.1

/-- If neither of two sets `B` and `C` meets the closure of the other, then the frontier of `C` lies
in the frontier of `B ∪ C`. -/
theorem _root_.Disjoint.frontier_subset_frontier_union_of_disjoint_closure {B C : Set X}
    (hB : Disjoint (closure B) C) (hC : Disjoint B (closure C)) :
    frontier C ⊆ frontier (B ∪ C) := by
  refine fun x hx ↦ ⟨closure_mono subset_union_right hx.1, fun hi ↦ hx.2 ?_⟩
  -- A point of `closure C` in the interior of `B ∪ C` lies in `C`, and `B` stays away from it.
  have hxC : x ∈ C := (interior_subset hi).resolve_left (disjoint_right.1 hC hx.1)
  rw [mem_interior_iff_mem_nhds] at hi ⊢
  filter_upwards [hi, isClosed_closure.isOpen_compl.mem_nhds (disjoint_right.1 hB hxC)]
    with y hy hyB
  exact hy.resolve_left fun h ↦ hyB (subset_closure h)

/-- **A boundary-value statement on a closed set reduces to its interior.** A property holds at
every point of a closed set `K` if it holds on `frontier K` and if, on the closure of the open set
`interior K`, it follows from holding on `frontier (interior K)`. Both pieces fit since
`frontier (interior K) ⊆ frontier K` and `K = interior K ∪ frontier K`. -/
theorem _root_.IsClosed.forall_mem_of_forall_mem_closure_interior {K : Set X} (hK : IsClosed K)
    {p : X → Prop}
    (hint : (∀ ⦃x⦄, x ∈ frontier (interior K) → p x) → ∀ ⦃x⦄, x ∈ closure (interior K) → p x)
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → p x) : ∀ ⦃x⦄, x ∈ K → p x := by
  intro x hx
  rw [← hK.closure_eq, closure_eq_interior_union_frontier] at hx
  exact hx.elim (fun hx ↦ hint (fun _ hy ↦ hbdry (frontier_interior_subset hy)) (subset_closure hx))
    fun hx ↦ hbdry hx

end Inside

section OpenImage

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {s : Set X}
  {t : Set Y}

/-- **The frontier of an image lies on the image of the frontier, plus whatever the closure adds.**
For an open map `f` whose image closure satisfies `closure (f '' s) ⊆ f '' closure s ∪ t`,

> `frontier (f '' s) ⊆ f '' frontier s ∪ t`.

The extra set `t` absorbs whatever an unbounded direction of `s` escapes to: without it the
inclusion would say that the frontier of an image is the image of a frontier, which fails as soon
as `f` sends a divergent sequence somewhere convergent. A consumer supplies `t` together with the
closure hypothesis, typically from a compactness statement about the image; it is often a single
point, but nothing in the argument needs that.

Openness is what the argument uses: it keeps the image of the interior inside the interior of
the image, and it cannot be dropped, as the inclusion of `[0, 1]` into `ℝ` with `s = univ` and
`t = ∅` shows. No injectivity is needed, since a difference of images always lies in the image of
the difference. -/
theorem frontier_image_subset_of_closure_subset (hf : IsOpenMap f)
    (hcl : closure (f '' s) ⊆ f '' closure s ∪ t) :
    frontier (f '' s) ⊆ f '' frontier s ∪ t := by
  refine (Set.sdiff_subset_sdiff hcl (hf.image_interior_subset s)).trans ?_
  rw [Set.union_sdiff_distrib]
  exact Set.union_subset_union (Set.subset_image_sdiff f _ _) Set.sdiff_subset

/-- If `f` commutes with closure on `s` and sends its interior into the interior of its image,
then `f` commutes with frontier on `s` exactly when the image of the frontier avoids the
interior of the image. -/
theorem frontier_image_eq_image_frontier_iff (hclosure : closure (f '' s) = f '' closure s)
    (hinterior : f '' interior s ⊆ interior (f '' s)) :
    frontier (f '' s) = f '' frontier s ↔ Disjoint (f '' frontier s) (interior (f '' s)) := by
  constructor
  · intro h
    rw [← h]
    exact disjoint_interior_frontier.symm
  · intro h
    refine Subset.antisymm ?_ ?_
    · simpa only [closure_sdiff_interior] using
        (sdiff_subset_sdiff hclosure.le hinterior).trans (subset_image_sdiff f _ _)
    · rw [← closure_sdiff_interior (f '' s), subset_sdiff]
      exact ⟨(image_mono frontier_subset_closure).trans hclosure.ge, h⟩

/-- The preimage of an open set under a continuous open map is closed exactly when the range
of the map is disjoint from the frontier of the set. -/
theorem _root_.IsOpenMap.isClosed_preimage_iff_disjoint_frontier (hf : IsOpenMap f)
    (hfc : Continuous f) (ht : IsOpen t) :
    IsClosed (f ⁻¹' t) ↔ Disjoint (range f) (frontier t) := by
  have hopen : IsOpen (f ⁻¹' t) := ht.preimage hfc
  calc
    _ ↔ IsClopen (f ⁻¹' t) := ⟨fun h ↦ ⟨h, hopen⟩, IsClopen.isClosed⟩
    _ ↔ f ⁻¹' frontier t = ∅ := by
      rw [hf.preimage_frontier_eq_frontier_preimage hfc, isClopen_iff_frontier_eq_empty]
    _ ↔ _ := Set.preimage_eq_empty_iff.trans disjoint_comm

end OpenImage

section SublevelBetween

variable {X : Type*} [TopologicalSpace X] {Ω : Set X} {u : X → ℝ}

/-- Let `u` and `w` be continuous on the closure of an open set `Ω` with `w < u` on its frontier,
and `u x₀ < w x₀` at some `x₀ ∈ Ω`. Then `G = Ω ∩ {u < w}` is an open subset of `Ω` containing `x₀`,
and the closure of `G` lies in `Ω` and `w ≤ u` on the frontier of `G`. -/
theorem exists_isOpen_subset_pos_forall_frontier_le (hΩo : IsOpen Ω) {w : X → ℝ}
    (huc : ContinuousOn u (closure Ω)) (hwc : ContinuousOn w (closure Ω))
    (hfrw : ∀ y ∈ frontier Ω, w y < u y) {x₀ : X} (hx₀ : x₀ ∈ Ω) (hlt : u x₀ < w x₀) :
    ∃ G, IsOpen G ∧ G ⊆ Ω ∧ closure G ⊆ Ω ∧ x₀ ∈ G ∧ (∀ y ∈ G, 0 < w y - u y) ∧
      ∀ y ∈ frontier G, w y ≤ u y := by
  set G := Ω ∩ (fun y => w y - u y) ⁻¹' Ioi 0
  have hGo : IsOpen G := ((hwc.sub huc).mono subset_closure).isOpen_inter_preimage hΩo isOpen_Ioi
  have hGc : closure G ⊆ Ω := by
    have hT : closure G ⊆ closure Ω ∩ (fun y => w y - u y) ⁻¹' Ici 0 :=
      closure_minimal (fun y hy => ⟨subset_closure hy.1, le_of_lt hy.2⟩)
        ((hwc.sub huc).preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici)
    intro y hy
    obtain ⟨hy₁, hy₂⟩ := hT hy
    by_contra hyΩ
    have := hfrw y (by rw [hΩo.frontier_eq]; exact ⟨hy₁, hyΩ⟩)
    simp only [mem_preimage, mem_Ici] at hy₂
    linarith
  refine ⟨G, hGo, inter_subset_left, hGc, ⟨hx₀, sub_pos.2 hlt⟩, fun y hy => hy.2,
    fun y hy => ?_⟩
  rw [hGo.frontier_eq] at hy
  have : ¬0 < w y - u y := fun h => hy.2 ⟨hGc hy.1, h⟩
  linarith [not_lt.1 this]

end SublevelBetween

section SuperlevelSet

variable {X α : Type*} [TopologicalSpace X] [LinearOrder α] {U K : Set X} {f : X → α}
  {a c m : α} {x : X}

/-- Let `f` be lower semicontinuous on `interior U` with `f ≤ a` on `frontier U`, and let `t`
contain every value above `a`. Then `f ≤ a` on the frontier of `U ∩ f ⁻¹' t`. -/
theorem _root_.LowerSemicontinuousOn.le_of_mem_frontier_inter_preimage {t : Set α}
    (hf : LowerSemicontinuousOn f (interior U)) (ht : Ioi a ⊆ t)
    (hfr : ∀ y ∈ frontier U, f y ≤ a) (hx : x ∈ frontier (U ∩ f ⁻¹' t)) : f x ≤ a := by
  -- A point of the frontier which is not on `frontier U` is interior to `U`; if `a < f x`, then
  -- it is also interior to `U ∩ f ⁻¹' t`.
  by_cases hxU : x ∈ interior U
  · refine not_lt.1 fun h ↦ hx.2 (mem_interior_iff_mem_nhds.2 ?_)
    have hlt := hf x hxU a h
    rw [isOpen_interior.nhdsWithin_eq hxU] at hlt
    filter_upwards [isOpen_interior.mem_nhds hxU, hlt] with y hyU hy
    exact ⟨interior_subset hyU, ht hy⟩
  · exact hfr x ⟨closure_mono inter_subset_left hx.1, hxU⟩

/-- **A function at most `a` on the frontier of a set is at most `a` on the frontier of its
superlevel set there.** If `f` is lower semicontinuous on `interior U` and `f ≤ a` on `frontier U`,
then `f ≤ a` on the frontier of `U ∩ {a < f}`. -/
theorem _root_.LowerSemicontinuousOn.le_of_mem_frontier_inter_preimage_Ioi
    (hf : LowerSemicontinuousOn f (interior U)) (hfr : ∀ y ∈ frontier U, f y ≤ a)
    (hx : x ∈ frontier (U ∩ f ⁻¹' Ioi a)) : f x ≤ a :=
  hf.le_of_mem_frontier_inter_preimage subset_rfl hfr hx

/-- Let `f` be lower semicontinuous on `interior K` and bounded by `m` on `frontier K`. For
`c ≥ m`, `f` is at most `c` on the frontier of the superlevel set `K ∩ {f ≥ c}`. -/
theorem _root_.LowerSemicontinuousOn.le_of_mem_frontier_inter_preimage_Ici
    (hf : LowerSemicontinuousOn f (interior K)) (hmc : m ≤ c)
    (hbdry : ∀ ⦃y⦄, y ∈ frontier K → f y ≤ m) (hx : x ∈ frontier (K ∩ f ⁻¹' Ici c)) : f x ≤ c :=
  hf.le_of_mem_frontier_inter_preimage Ioi_subset_Ici_self (fun _ hy ↦ (hbdry hy).trans hmc) hx

end SuperlevelSet

section DefiningFunction

open Filter Topology

variable {X α : Type*} [TopologicalSpace X] [LinearOrder α] [TopologicalSpace α]
  [OrderClosedTopology α] {D U : Set X} {f : X → α} {a : α} {x : X}

/-- **A local defining function takes its boundary value on the frontier.** If, on an open set
`U`, the set `D` is the superlevel set `{a ≤ f}` of a function `f` with values in a linear order
with closed order topology, then `f x = a` at every point `x ∈ U` of `frontier D` at which `f` is
continuous. -/
theorem eq_of_mem_frontier_of_mem_iff_le (hU : IsOpen U) (hD : ∀ y ∈ U, y ∈ D ↔ a ≤ f y)
    (hxU : x ∈ U) (hf : ContinuousAt f x) (hx : x ∈ frontier D) : f x = a := by
  refine le_antisymm (not_lt.1 fun h ↦ hx.2 (mem_interior_iff_mem_nhds.2 ?_)) (not_lt.1 fun h ↦ ?_)
  · filter_upwards [hU.mem_nhds hxU, hf (isOpen_Ioi.mem_nhds h)] with y hyU hy
    exact (hD y hyU).2 (le_of_lt hy)
  · have hDc : Dᶜ ∈ 𝓝 x := by
      filter_upwards [hU.mem_nhds hxU, hf (isOpen_Iio.mem_nhds h)] with y hyU hy hyD
      exact not_le.2 hy ((hD y hyU).1 hyD)
    obtain ⟨y, hyD, hy⟩ := mem_closure_iff_nhds.1 hx.1 _ hDc
    exact hyD hy

end DefiningFunction

section Bound

variable {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] [NoncompactSpace X]

/-- A nonempty compact set `K` in a preconnected noncompact space has a nonempty frontier, so a
bound `M` for the absolute value of a function on `frontier K` is nonnegative. -/
theorem nonneg_of_forall_abs_le_frontier {K : Set X} (hK : IsCompact K) (hne : K.Nonempty)
    {f : X → ℝ} {M : ℝ} (hbdry : ∀ ⦃x⦄, x ∈ frontier K → |f x| ≤ M) : 0 ≤ M := by
  obtain ⟨y, hy⟩ := nonempty_frontier_iff.2 ⟨hne, hK.ne_univ⟩
  exact (abs_nonneg _).trans (hbdry hy)

end Bound

section FiniteHoles

variable {X ι : Type*} [TopologicalSpace X]

/-- Removing a closed subset `K ⊆ U` from an open set `U` gives a set whose frontier is
`frontier U ∪ frontier K`. -/
theorem _root_.IsOpen.frontier_sdiff_of_isClosed {U K : Set X} (hU : IsOpen U) (hK : IsClosed K)
    (hKU : K ⊆ U) : frontier (U \ K) = frontier U ∪ frontier K := by
  refine Subset.antisymm ?_ ?_
  · rw [sdiff_eq]
    exact (frontier_inter_subset U Kᶜ).trans
      (union_subset_union inter_subset_left (inter_subset_right.trans (frontier_compl K).le))
  · simp only [frontier, (hU.sdiff hK).interior_eq, hU.closure_sdiff_of_isClosed hK hKU]
    rintro x (⟨hxUcl, hxUint⟩ | ⟨hxKcl, hxKint⟩)
    · have hxU : x ∉ U := hU.interior_eq ▸ hxUint
      exact ⟨⟨hxUcl, fun h ↦ hxU (hKU (interior_subset h))⟩, fun h ↦ hxU h.1⟩
    · have hxK : x ∈ K := hK.closure_eq ▸ hxKcl
      exact ⟨⟨subset_closure (hKU hxK), hxKint⟩, fun h ↦ h.2 hxK⟩

/-- The frontier of a finite union of pairwise-disjoint closed sets is the union of their
frontiers. -/
theorem frontier_biUnion_of_isClosed_of_pairwiseDisjoint {s : Finset ι} {K : ι → Set X}
    (hK : ∀ i ∈ s, IsClosed (K i)) (hdisj : (s : Set ι).PairwiseDisjoint K) :
    frontier (⋃ i ∈ s, K i) = ⋃ i ∈ s, frontier (K i) := by
  refine Subset.antisymm (s.frontier_biUnion_subset K) ?_
  intro x hxfr
  obtain ⟨i, hi, hxi_fr⟩ := mem_iUnion₂.mp hxfr
  rw [frontier] at hxi_fr ⊢
  obtain ⟨hxicl, hxiint⟩ := hxi_fr
  have hxi : x ∈ K i := (hK i hi).closure_eq ▸ hxicl
  refine ⟨subset_closure (mem_iUnion₂.mpr ⟨i, hi, hxi⟩), fun h ↦ ?_⟩
  rw [interior_biUnion_of_isClosed_of_pairwiseDisjoint hK hdisj] at h
  obtain ⟨j, hj, hxjint⟩ := mem_iUnion₂.mp h
  by_cases hji : j = i
  · exact hxiint (hji ▸ hxjint)
  · exact Set.disjoint_left.mp (hdisj hi hj (Ne.symm hji)) hxi (interior_subset hxjint)

/-- **Frontier of an open set with finitely many pairwise-disjoint closed holes.** For an open set
`U` and finitely many pairwise-disjoint closed subsets `K i ⊆ U` (`i ∈ s`), the frontier of
`U \ ⋃ i ∈ s, K i` is `frontier U ∪ ⋃ i ∈ s, frontier (K i)`. -/
theorem _root_.IsOpen.frontier_sdiff_biUnion {U : Set X} (hU : IsOpen U) (s : Finset ι)
    {K : ι → Set X} (hK : ∀ i ∈ s, IsClosed (K i)) (hsub : ∀ i ∈ s, K i ⊆ U)
    (hdisj : (s : Set ι).PairwiseDisjoint K) :
    frontier (U \ ⋃ i ∈ s, K i) = frontier U ∪ ⋃ i ∈ s, frontier (K i) := by
  have hcl : IsClosed (⋃ i ∈ s, K i) := s.finite_toSet.isClosed_biUnion hK
  rw [hU.frontier_sdiff_of_isClosed hcl (iUnion₂_subset hsub),
    frontier_biUnion_of_isClosed_of_pairwiseDisjoint hK hdisj]

end FiniteHoles

end TauCeti
