/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Paulo Duarte
-/
module

public import TauCeti.Topology.Connected.Unicoherent.Basic
import TauCeti.Topology.Connected.TotallyDisconnected
import TauCeti.Topology.Connected.Unicoherent.Frontier
import TauCeti.Topology.ConnectedComponents

/-!
# Cocycles on unicoherent spaces

Let two open sets `U` and `V` cover a space, and let `g` be a continuous function on `U ∩ V` with
values in a discrete group `G`. Such a function is a cocycle of the cover: it is the transition
function of a covering space with structure group `G` which is trivial over `U` and over `V`. The
covering space is trivial if and only if the cocycle is a coboundary, that is, `b = a + g` on
`U ∩ V` for a continuous function `a` on `U` and a continuous function `b` on `V`.

On a unicoherent, locally connected space every such cocycle is a coboundary, and for connected,
locally connected spaces this characterises unicoherence. The group need not be discrete: it is
enough that it is totally disconnected, since continuous functions from open subsets of a locally
connected space to it are locally constant. No separation axiom is assumed.

Unicoherence is needed. On the circle, let `U` and `V` be the complements of two distinct points,
and let `g` be `0` on one of the two arcs that form `U ∩ V` and `1` on the other. Since `U` and `V`
are connected, this cocycle is not a coboundary.

Local connectedness is needed. The inverse limit of circles along the maps `z ↦ z ^ 3` is a compact
connected space which is not the union of two proper closed connected subsets, so it is unicoherent.
But the cocycle on the circle just described, with values in `ZMod 2`, pulls back along the
projection to one of the circles to a cocycle which is not a coboundary.

## Main statements

* `IsOpen.exists_continuousOn_eq_add`, the cocycle theorem: on a unicoherent, locally connected
  space every cocycle of a cover by two open sets, with values in a totally disconnected group, is a
  coboundary.
* `IsOpen.exists_continuousOn_inter_eq_add`: the same on a subset that is unicoherent and locally
  connected as a subspace, for two open sets of the ambient space covering it.
* `TauCeti.unicoherentSpace_iff_forall_exists_continuousOn_eq_add`: for a nontrivial totally
  disconnected group, a connected, locally connected space is unicoherent if and only if all these
  cocycles are coboundaries.

## Implementation notes

The cocycle theorem is proved with Zorn's lemma, applied to the partial solutions `a`, `b` on open
connected sets which are unions of components of `U` and of `V`. If such a set `o` does not contain
a component `c` of `U` which it meets, then `c ∩ o` is a single component of `U ∩ V`, because `o`
and `c` lie on different sides of it
(`IsClosed.exists_isClosed_sides_connectedComponentIn_compl_union`). So `a` is constant on `c ∩ o`,
and the solution extends to `o ∪ c`.

## References

The results of this file are adapted from an earlier Lean development by Paulo Duarte.

* S. Eilenberg, _Transformations continues en circonférence et la topologie du plan_, Fund. Math. 26
  (1936), 61–112, Théorème 3 (the analogous equivalence for maps to the circle, on metric spaces)
* A. H. Stone, _Incidence relations in unicoherent spaces_, Trans. Amer. Math. Soc. 65 (1949),
  427–447, Theorem 6 (a count of components, for sets with disjoint frontiers)

## Tags

unicoherent, connected, locally connected, cocycle, coboundary, covering space
-/

public section

open Set TauCeti

variable {X : Type*} [TopologicalSpace X]

/-! ### The cocycle theorem -/

section Cocycle

variable {G : Type*} [TopologicalSpace G] {U V : Set X} {g : X → G}

/-- A partial splitting of `g : X → G` for two sets `U` and `V`: a nonempty open preconnected set,
which contains for each of its points the component of that point in `U` or in `V`, and functions
`a`, continuous on its intersection with `U`, and `b`, continuous on its intersection with `V`, with
`b = a + g` on its intersection with `U ∩ V`. -/
private structure PartialSplitting [Add G] (U V : Set X) (g : X → G) where
  /-- The set on which `g` is split. -/
  carrier : Set X
  /-- The function on the part of the carrier in `U`. -/
  a : X → G
  /-- The function on the part of the carrier in `V`. -/
  b : X → G
  nonempty : carrier.Nonempty
  isOpen : IsOpen carrier
  isPreconnected : IsPreconnected carrier
  saturated : ∀ x ∈ carrier,
    x ∈ U ∧ connectedComponentIn U x ⊆ carrier ∨ x ∈ V ∧ connectedComponentIn V x ⊆ carrier
  continuousOn_a : ContinuousOn a (carrier ∩ U)
  continuousOn_b : ContinuousOn b (carrier ∩ V)
  eq_add : ∀ x ∈ carrier, x ∈ U → x ∈ V → b x = a x + g x

namespace PartialSplitting

/-- Partial splittings are ordered by extension. The values of `a` off `U` and of `b` off `V` are
irrelevant, so this is not a partial order. -/
private instance [Add G] : Preorder (PartialSplitting U V g) where
  le s t := s.carrier ⊆ t.carrier ∧ EqOn s.a t.a (s.carrier ∩ U) ∧ EqOn s.b t.b (s.carrier ∩ V)
  le_refl _ := ⟨subset_rfl, eqOn_refl _ _, eqOn_refl _ _⟩
  le_trans _ _ _ := fun ⟨h, ha, hb⟩ ⟨h', ha', hb'⟩ ↦
    ⟨h.trans h', ha.trans (ha'.mono (inter_subset_inter_left _ h)),
      hb.trans (hb'.mono (inter_subset_inter_left _ h))⟩

/-- The order on partial splittings is extension. -/
private theorem le_def [Add G] {s t : PartialSplitting U V g} : s ≤ t ↔
    s.carrier ⊆ t.carrier ∧ EqOn s.a t.a (s.carrier ∩ U) ∧ EqOn s.b t.b (s.carrier ∩ V) :=
  Iff.rfl

/-- Exchanging the two sets replaces `g` by `-g`. -/
private def symm [AddGroup G] {g' : X → G} (s : PartialSplitting U V g) (h : ∀ x, g x = -g' x) :
    PartialSplitting V U g' where
  carrier := s.carrier
  a := s.b
  b := s.a
  nonempty := s.nonempty
  isOpen := s.isOpen
  isPreconnected := s.isPreconnected
  saturated x hx := (s.saturated x hx).symm
  continuousOn_a := s.continuousOn_b
  continuousOn_b := s.continuousOn_a
  eq_add x hx hxV hxU := by rw [s.eq_add x hx hxU hxV, h, neg_add_cancel_right]

/-- The component in `U` of a point of `U` carries the splitting `0`, `g`. -/
private noncomputable def ofMem [LocallyConnectedSpace X] [AddZeroClass G] (hU : IsOpen U)
    (hg : ContinuousOn g (U ∩ V)) {x : X} (hx : x ∈ U) : PartialSplitting U V g where
  carrier := connectedComponentIn U x
  a := 0
  b := g
  nonempty := ⟨x, mem_connectedComponentIn hx⟩
  isOpen := hU.connectedComponentIn
  isPreconnected := isPreconnected_connectedComponentIn
  saturated _ hy := .inl ⟨connectedComponentIn_subset _ _ hy, (connectedComponentIn_eq hy).ge⟩
  continuousOn_a := continuousOn_const
  continuousOn_b := hg.mono (inter_subset_inter_left _ (connectedComponentIn_subset _ _))
  eq_add _ _ _ _ := (zero_add _).symm

/-- A nonempty chain of partial splittings has an upper bound, defined on the union. -/
private theorem bddAbove_of_isChain [Add G] {c : Set (PartialSplitting U V g)}
    (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) : BddAbove c := by
  have := hne.to_subtype
  -- At a point `x` of the union, take the values of a member `k x` of the chain defined at `x`.
  have hmem : ∀ x ∈ ⋃ s : c, s.val.carrier, ∃ s : c, x ∈ s.val.carrier := fun _ ↦ mem_iUnion.1
  choose! k hk using hmem
  have hle (s : c) (x : X) : s.val ≤ (k x).val ∨ (k x).val ≤ s.val :=
    hc.total s.property (k x).property
  have hA (s : c) : EqOn s.val.a (fun x ↦ (k x).val.a x) (s.val.carrier ∩ U) := fun x hx ↦
    have hkx := hk x (mem_iUnion_of_mem s hx.1)
    (hle s x).elim (fun h ↦ (le_def.1 h).2.1 hx) fun h ↦ ((le_def.1 h).2.1 ⟨hkx, hx.2⟩).symm
  have hB (s : c) : EqOn s.val.b (fun x ↦ (k x).val.b x) (s.val.carrier ∩ V) := fun x hx ↦
    have hkx := hk x (mem_iUnion_of_mem s hx.1)
    (hle s x).elim (fun h ↦ (le_def.1 h).2.2 hx) fun h ↦ ((le_def.1 h).2.2 ⟨hkx, hx.2⟩).symm
  -- The carriers are open, so continuity can be checked on each of them.
  have hcont {W : Set X} {f : X → G} (h : ∀ s : c, ContinuousOn f (s.val.carrier ∩ W)) :
      ContinuousOn f ((⋃ s : c, s.val.carrier) ∩ W) := fun x ⟨hx, hxW⟩ ↦
    have ⟨s, hs⟩ := mem_iUnion.1 hx
    (h s x ⟨hs, hxW⟩).mono_of_mem_nhdsWithin <| Filter.inter_mem
      (mem_nhdsWithin_of_mem_nhds (s.val.isOpen.mem_nhds hs))
      (Filter.mem_of_superset self_mem_nhdsWithin inter_subset_right)
  refine ⟨{
    carrier := ⋃ s : c, s.val.carrier
    a := fun x ↦ (k x).val.a x
    b := fun x ↦ (k x).val.b x
    nonempty := nonempty_iUnion.2 (this.elim fun s ↦ ⟨s, s.val.nonempty⟩)
    isOpen := isOpen_iUnion fun s ↦ s.val.isOpen
    isPreconnected := .iUnion_of_directed (fun s t ↦ (hc.total s.property t.property).elim
      (fun h ↦ ⟨t, (le_def.1 h).1, subset_rfl⟩) fun h ↦ ⟨s, subset_rfl, (le_def.1 h).1⟩)
      fun s ↦ s.val.isPreconnected
    saturated := fun x hx ↦ ((k x).val.saturated x (hk x hx)).imp
      (.imp_right (subset_iUnion_of_subset _)) (.imp_right (subset_iUnion_of_subset _))
    continuousOn_a := ?_
    continuousOn_b := ?_
    eq_add := fun x hx ↦ (k x).val.eq_add x (hk x hx) },
    fun s hs ↦ le_def.2 ⟨subset_iUnion_of_subset ⟨s, hs⟩ subset_rfl, hA ⟨s, hs⟩, hB ⟨s, hs⟩⟩⟩
  · exact hcont fun s ↦ s.val.continuousOn_a.congr (hA s).symm
  · exact hcont fun s ↦ s.val.continuousOn_b.congr (hB s).symm

variable [UnicoherentSpace X] [LocallyConnectedSpace X]

/-- Let an open set `U` and a set `V` cover the space. A component of `U` meets the carrier of a
partial splitting in a preconnected set: it is contained in the carrier, or it meets it in a
component of the intersection of `U` with the carrier or in the empty set. -/
private theorem isPreconnected_connectedComponentIn_inter [Add G] (s : PartialSplitting U V g)
    (hU : IsOpen U) (hUV : U ∪ V = univ) (z : X) :
    IsPreconnected (connectedComponentIn U z ∩ s.carrier) := by
  by_cases hzs : connectedComponentIn U z ⊆ s.carrier
  · exact (inter_eq_left.2 hzs).symm ▸ isPreconnected_connectedComponentIn
  obtain he | ⟨x, hxz, hxs⟩ := (connectedComponentIn U z ∩ s.carrier).eq_empty_or_nonempty
  · exact he ▸ isPreconnected_empty
  have hV {w : X} (hw : w ∈ connectedComponentIn U z) (hws : w ∈ s.carrier) :
      w ∈ V ∧ connectedComponentIn V w ⊆ s.carrier :=
    (s.saturated w hws).resolve_left fun h ↦ hzs (connectedComponentIn_eq hw ▸ h.2)
  set k := connectedComponentIn (U ∩ s.carrier) x
  have hxk : x ∈ k := mem_connectedComponentIn ⟨connectedComponentIn_subset _ _ hxz, hxs⟩
  have hkU : k ⊆ U ∩ s.carrier := connectedComponentIn_subset _ _
  have hkz : k ⊆ connectedComponentIn U z :=
    connectedComponentIn_eq hxz ▸ connectedComponentIn_mono x inter_subset_left
  have hkV : k ⊆ connectedComponentIn V x :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn hxk fun y hy ↦
      (hV (hkz hy) (hkU hy).2).1
  -- Outside the carrier, `k` accumulates only at points of `U`.
  have hq : Disjoint Uᶜ (closure k ∩ s.carrierᶜ) := disjoint_left.2 fun y hyU hy ↦
    hy.2 <| (hV hxz hxs).2 <| (closure_connectedComponentIn_inter_self V x).le
      ⟨closure_mono hkV hy.1, (hUV.ge (mem_univ y)).resolve_left hyU⟩
  have hkq : connectedComponentIn (Uᶜ ∪ closure k ∩ s.carrierᶜ)ᶜ x = k :=
    isPreconnected_connectedComponentIn.connectedComponentIn_eq_of_closure_inter_subset hxk
      (hU.inter s.isOpen).connectedComponentIn
      (inter_eq_left.2 fun y hy h ↦ h.elim (· (hkU hy).1) (·.2 (hkU hy).2))
      fun y ⟨hyk, hy⟩ ↦ (closure_connectedComponentIn_inter_self _ x).le
        ⟨hyk, by_contra fun h ↦ hy (.inl h), by_contra fun h ↦ hy (.inr ⟨hyk, h⟩)⟩
  obtain ⟨a, b, ha, hb, hab, hu, haU, hbs⟩ :=
    hU.isClosed_compl.exists_isClosed_sides_connectedComponentIn_compl_union
      (isClosed_closure.inter s.isOpen.isClosed_compl) hq x
  rw [hkq] at hu haU hbs
  -- The component of `z` in `U` misses the side `a`, and the carrier misses the side `b`.
  have hza := isPreconnected_connectedComponentIn.disjoint_of_disjoint_closure_inter ha hb hab
    hu.ge ⟨x, hxz, hxk⟩ <| disjoint_left.2 fun y hy hya ↦
      haU hya (connectedComponentIn_subset _ _ hy)
  have hsb := s.isPreconnected.disjoint_of_disjoint_closure_inter hb ha hab.symm
    (union_comm a b ▸ hu.ge) ⟨x, hxs, hxk⟩ <| disjoint_left.2 fun y hy hyb ↦ (hbs hyb).2 hy
  have heq : connectedComponentIn U z ∩ s.carrier = k :=
    Subset.antisymm (fun y hy ↦ by_contra fun hyk ↦ (hu.ge hyk).elim
      (disjoint_left.1 hza hy.1) (disjoint_left.1 hsb hy.2))
      (subset_inter hkz (hkU.trans inter_subset_right))
  exact heq ▸ isPreconnected_connectedComponentIn

/-- The function `a` of a partial splitting is constant on the intersection of the carrier with a
component of `U`. -/
private theorem a_eq_of_mem_connectedComponentIn [Add G] [TotallyDisconnectedSpace G]
    (s : PartialSplitting U V g) (hU : IsOpen U) (hUV : U ∪ V = univ) {x y z : X}
    (hx : x ∈ connectedComponentIn U z ∩ s.carrier)
    (hy : y ∈ connectedComponentIn U z ∩ s.carrier) : s.a x = s.a y :=
  ((s.isPreconnected_connectedComponentIn_inter hU hUV z).image s.a
    (s.continuousOn_a.mono fun _ hw ↦ ⟨hw.2, connectedComponentIn_subset _ _ hw.1⟩)).subsingleton
      (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

/-- A partial splitting extends to every point of `U` in the closure of its carrier. -/
private theorem exists_le_of_mem_closure [Add G] [TotallyDisconnectedSpace G]
    (s : PartialSplitting U V g) (hU : IsOpen U) (hUV : U ∪ V = univ)
    (hg : ∀ m, ContinuousOn (fun x ↦ m + g x) (U ∩ V)) {z : X} (hz : z ∈ closure s.carrier)
    (hzU : z ∈ U) : ∃ t, s ≤ t ∧ z ∈ t.carrier := by
  classical
  by_cases hzs : z ∈ s.carrier
  · exact ⟨s, le_rfl, hzs⟩
  have hcU : connectedComponentIn U z ⊆ U := connectedComponentIn_subset _ _
  have hc : IsOpen (connectedComponentIn U z) := hU.connectedComponentIn
  obtain ⟨x, hxz, hxs⟩ := mem_closure_iff.1 hz _ hc (mem_connectedComponentIn hzU)
  have hconst {y : X} (hy : y ∈ connectedComponentIn U z) (hys : y ∈ s.carrier) : s.a y = s.a x :=
    s.a_eq_of_mem_connectedComponentIn hU hUV ⟨hy, hys⟩ ⟨hxz, hxs⟩
  have ha : EqOn (s.carrier.piecewise s.a fun _ ↦ s.a x) (fun _ ↦ s.a x)
      (connectedComponentIn U z) := fun y hy ↦ by
    by_cases hys : y ∈ s.carrier
    · exact (piecewise_eq_of_mem _ _ _ hys).trans (hconst hy hys)
    · exact piecewise_eq_of_notMem _ _ _ hys
  have hb : EqOn (s.carrier.piecewise s.b fun y ↦ s.a x + g y) (fun y ↦ s.a x + g y)
      (connectedComponentIn U z ∩ V) := fun y hy ↦ by
    by_cases hys : y ∈ s.carrier
    · rw [piecewise_eq_of_mem _ _ _ hys, s.eq_add y hys (hcU hy.1) hy.2, hconst hy.1 hys]
    · exact piecewise_eq_of_notMem _ _ _ hys
  have has := (piecewise_eqOn s.carrier s.a fun _ ↦ s.a x).mono (inter_subset_left (t := U))
  have hbs := (piecewise_eqOn s.carrier s.b fun y ↦ s.a x + g y).mono (inter_subset_left (t := V))
  refine ⟨{
    carrier := s.carrier ∪ connectedComponentIn U z
    a := s.carrier.piecewise s.a fun _ ↦ s.a x
    b := s.carrier.piecewise s.b fun y ↦ s.a x + g y
    nonempty := s.nonempty.inl
    isOpen := s.isOpen.union hc
    isPreconnected := s.isPreconnected.union x hxs hxz isPreconnected_connectedComponentIn
    saturated := ?_
    continuousOn_a := ?_
    continuousOn_b := ?_
    eq_add := ?_ }, le_def.2 ⟨subset_union_left, has.symm, hbs.symm⟩,
      .inr (mem_connectedComponentIn hzU)⟩
  · rintro y (hy | hy)
    · exact (s.saturated y hy).imp (.imp_right (subset_union_of_subset_left · _))
        (.imp_right (subset_union_of_subset_left · _))
    · exact .inl ⟨hcU hy, connectedComponentIn_eq hy ▸ subset_union_right⟩
  · rw [union_inter_distrib_right, inter_eq_left.2 hcU]
    exact (s.continuousOn_a.congr has).union_of_isOpen (continuousOn_const.congr ha)
      (s.isOpen.inter hU) hc
  · -- `V` need not be open, but the carrier and the component are.
    refine continuousOn_of_locally_continuousOn fun y hy ↦ hy.1.elim
      (fun hys ↦ ⟨_, s.isOpen, hys, (s.continuousOn_b.congr hbs).mono fun w hw ↦ ⟨hw.2, hw.1.2⟩⟩)
      fun hyz ↦ ⟨_, hc, hyz, (((hg (s.a x)).mono (inter_subset_inter_left _ hcU)).congr hb).mono
        fun w hw ↦ ⟨hw.2, hw.1.2⟩⟩
  · rintro y (hy | hy) hyU hyV
    · rw [has ⟨hy, hyU⟩, hbs ⟨hy, hyV⟩, s.eq_add y hy hyU hyV]
    · rw [ha hy, hb ⟨hy, hyV⟩]

end PartialSplitting

/-- **Cocycle theorem.** Let two open sets `U` and `V` cover a unicoherent, locally connected space,
and let `g` be a function to a totally disconnected group which is continuous on `U ∩ V`. Then there
are `a` continuous on `U` and `b` continuous on `V` with `b = a + g` on `U ∩ V`. The addition of the
group need be neither commutative nor continuous. All three functions are locally constant on these
sets. -/
theorem IsOpen.exists_continuousOn_eq_add [UnicoherentSpace X] [LocallyConnectedSpace X]
    [AddGroup G] [TotallyDisconnectedSpace G] (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) (hg : ContinuousOn g (U ∩ V)) :
    ∃ a b : X → G, ContinuousOn a U ∧ ContinuousOn b V ∧ ∀ x ∈ U ∩ V, b x = a x + g x := by
  -- Since `g` is locally constant on `U ∩ V`, so is its composition with every function.
  have hcomp (f : G → G) : ContinuousOn (fun x ↦ f (g x)) (U ∩ V) := fun x hx ↦
    (Filter.EventuallyEq.continuousAt <| (hg.eventually_eq_of_locallyConnectedSpace
      ((hU.inter hV).mem_nhds hx)).mono fun _ hy ↦ congrArg f hy).continuousWithinAt
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  have : Nonempty (PartialSplitting U V g) := (hUV.ge (mem_univ x₀)).elim
    (fun hx ↦ ⟨.ofMem hU hg hx⟩) fun hx ↦
      ⟨(PartialSplitting.ofMem (g := fun x ↦ -g x) hV (inter_comm U V ▸ hcomp _) hx).symm
        fun _ ↦ rfl⟩
  obtain ⟨s, hs⟩ := zorn_le_nonempty fun _ hc hne ↦
    PartialSplitting.bddAbove_of_isChain (U := U) (V := V) (g := g) hc hne
  -- The carrier of a maximal partial splitting is closed, so it is the whole space.
  have hcl : IsClosed s.carrier := isClosed_of_closure_subset fun z hz ↦ by
    obtain hzU | hzV := hUV.ge (mem_univ z)
    · obtain ⟨t, hst, hzt⟩ := s.exists_le_of_mem_closure hU hUV (fun m ↦ hcomp (m + ·)) hz hzU
      exact (PartialSplitting.le_def.1 (hs hst)).1 hzt
    · obtain ⟨t, hst, hzt⟩ := (s.symm (g' := fun x ↦ -g x) fun x ↦ (neg_neg _).symm)
        |>.exists_le_of_mem_closure hV (union_comm U V ▸ hUV)
          (fun m ↦ inter_comm U V ▸ hcomp (m + -·)) hz hzV
      have ⟨h, hb, ha⟩ := PartialSplitting.le_def.1 hst
      have hst' : s ≤ t.symm fun _ ↦ rfl := PartialSplitting.le_def.2 ⟨h, ha, hb⟩
      exact (PartialSplitting.le_def.1 (hs hst')).1 hzt
  have huniv : s.carrier = univ := IsClopen.eq_univ ⟨hcl, s.isOpen⟩ s.nonempty
  refine ⟨s.a, s.b, ?_, ?_, fun x hx ↦ s.eq_add x (huniv ▸ mem_univ x) hx.1 hx.2⟩
  · simpa only [huniv, univ_inter] using s.continuousOn_a
  · simpa only [huniv, univ_inter] using s.continuousOn_b

/-- **Cocycle theorem on a subspace.** Let two open sets `U` and `V` cover a subset `s` which is
unicoherent and locally connected as a subspace, and let `g` be a function to a totally disconnected
group which is continuous on `s ∩ (U ∩ V)`. Then there are `a` continuous on `s ∩ U` and `b`
continuous on `s ∩ V` with `b = a + g` on `s ∩ (U ∩ V)`. The ambient space need be neither
unicoherent nor locally connected. -/
theorem IsOpen.exists_continuousOn_inter_eq_add {s : Set X} [UnicoherentSpace s]
    [LocallyConnectedSpace s] [AddGroup G] [TotallyDisconnectedSpace G] (hU : IsOpen U)
    (hV : IsOpen V) (hsUV : s ⊆ U ∪ V) (hg : ContinuousOn g (s ∩ (U ∩ V))) :
    ∃ a b : X → G, ContinuousOn a (s ∩ U) ∧ ContinuousOn b (s ∩ V) ∧
      ∀ x ∈ s ∩ (U ∩ V), b x = a x + g x := by
  rw [← Subtype.image_preimage_val, Topology.IsInducing.subtypeVal.continuousOn_image_iff] at hg
  obtain ⟨a, b, ha, hb, hab⟩ := (hU.preimage continuous_subtypeVal).exists_continuousOn_eq_add
    (hV.preimage continuous_subtypeVal) (preimage_val_eq_univ_of_subset hsUV) hg
  -- Extend the solution on the subspace to functions on the whole space.
  obtain ⟨a, rfl⟩ := Subtype.val_injective.surjective_comp_right a
  obtain ⟨b, rfl⟩ := Subtype.val_injective.surjective_comp_right b
  refine ⟨a, b, ?_, ?_, fun x hx ↦ hab ⟨x, hx.1⟩ hx.2⟩
  · rwa [← Subtype.image_preimage_val, Topology.IsInducing.subtypeVal.continuousOn_image_iff]
  · rwa [← Subtype.image_preimage_val, Topology.IsInducing.subtypeVal.continuousOn_image_iff]

/-- Let `A` be a nontrivial totally disconnected group, for example `ZMod 2` or `ℤ`. A connected,
locally connected space is unicoherent if and only if, for every two open sets `U` and `V` covering
it, every function `g` to `A` that is continuous on `U ∩ V` satisfies `b = a + g` on `U ∩ V` for
some `a` continuous on `U` and `b` continuous on `V`. -/
theorem TauCeti.unicoherentSpace_iff_forall_exists_continuousOn_eq_add (A : Type*) [AddGroup A]
    [TopologicalSpace A] [TotallyDisconnectedSpace A] [Nontrivial A] [ConnectedSpace X]
    [LocallyConnectedSpace X] :
    UnicoherentSpace X ↔ ∀ U V : Set X, IsOpen U → IsOpen V → U ∪ V = univ → ∀ g : X → A,
      ContinuousOn g (U ∩ V) → ∃ a b : X → A, ContinuousOn a U ∧ ContinuousOn b V ∧
        ∀ x ∈ U ∩ V, b x = a x + g x :=
  ⟨fun _ _ _ hU hV hUV _ hg ↦ hU.exists_continuousOn_eq_add hV hUV hg,
    .of_forall_exists_continuousOn_eq_add_of_locallyConnectedSpace⟩

end Cocycle
