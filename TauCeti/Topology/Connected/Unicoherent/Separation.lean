/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Paulo Duarte
-/
module

public import TauCeti.Topology.Connected.Unicoherent.Basic
import TauCeti.Topology.Connected.Clopen
import TauCeti.Topology.Connected.Complement
import TauCeti.Topology.Connected.Unicoherent.Frontier
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Frontier
import TauCeti.Topology.Frontier.LocallyConnected

/-!
# The Phragmén–Brouwer property of unicoherent spaces

In a unicoherent, locally connected space, two disjoint closed sets that do not separate two points
one at a time do not separate them together: if `x` and `y` lie in one component of `aᶜ` and in one
component of `bᶜ`, then they lie in one component of `(a ∪ b)ᶜ`. This is the _Phragmén–Brouwer
property_. It holds for arbitrary sets `a` and `b` with disjoint frontiers. In particular, if `aᶜ`
and `bᶜ` are connected, then `(a ∪ b)ᶜ` is preconnected.

For the complements, this says that two preconnected sets with disjoint frontiers have a
preconnected intersection (`IsPreconnected.inter_of_disjoint_frontier`), and this is the form in
which it is proved. Two open connected sets covering the space are a special case, as their
complements are disjoint closed sets; two closed connected sets covering the space have a connected
intersection by definition.

For the proof, let `s` and `t` be preconnected sets with disjoint frontiers, and suppose that
`s ∩ t` consists of two nonempty separated sets `p` and `q`. Let `e` be the component of a point of
`p` in `qᶜ`. The components of `eᶜ` have preconnected frontiers, which lie in the frontier of `q`,
so each of these frontiers lies in the frontier of `s` or in that of `t`. The components whose
frontier lies in the frontier of `s` cut out of `s` a part that is open and closed in `s`, so they
do not meet `s`; likewise for `t`. But `q` lies in `s`, in `t` and in `eᶜ`.

None of this holds on the circle: the sets `{1}` and `{-1}` have connected complements, but their
union does not. In the plane, the sets `ℝ \ {0}` and `{0}` are disjoint and have connected
complements, but their union separates the plane: their frontiers meet. So do those of two closed
half-circles with the same end points. Local connectedness is needed for the Phragmén–Brouwer
property. Let `X` be the cone over the subspace `{0} ∪ {1 / n | n ≥ 1}` of the real line, let `a`
consist of the vertex, and let `b` consist of a point inside the segment over `0`. The space `X` is
unicoherent, and the two parts into which `a ∪ b` cuts this segment lie in one component of `aᶜ` and
in one component of `bᶜ`, but in different components of `(a ∪ b)ᶜ`.

Conversely, a connected space with the Phragmén–Brouwer property for disjoint closed sets is
unicoherent if it is locally connected or normal. So for connected, locally connected spaces the
property characterises unicoherence. If the space is neither locally connected nor normal, the
converse can fail. Let `X` consist of the points `p`, `q`, `m` and `e n` for `n : ℕ`, where
a set is open if and only if it contains `m` and all the `e n` whenever it contains `p`, and `m` and
all but finitely many of the `e n` whenever it contains `q`. The space `X` is connected and has the
property, but it is the union of the closed connected sets `{p, q, m}` and `{m}ᶜ`, which meet in the
two closed points `p` and `q`.

## Main statements

* `IsPreconnected.inter_of_disjoint_frontier`: in a unicoherent, locally connected space, two
  preconnected sets with disjoint frontiers have a preconnected intersection.
* `Disjoint.mem_connectedComponentIn_compl_union`: the Phragmén–Brouwer property.
* `IsPreconnected.compl_union`: in a unicoherent, locally connected space, the union of two sets
  with disjoint frontiers and preconnected complements has a preconnected complement.
* `IsPreconnected.inter_of_isOpen_of_union_eq_univ`: two open preconnected sets covering a
  unicoherent, locally connected space have a preconnected intersection.
* `UnicoherentSpace.of_forall_mem_connectedComponentIn_compl_union_of_locallyConnectedSpace`:
  a connected, locally connected space with the Phragmén–Brouwer property for disjoint closed sets
  is unicoherent.
* `TauCeti.unicoherentSpace_iff_forall_mem_connectedComponentIn_compl_union`: a connected, locally
  connected space is unicoherent if and only if it has this property.
* `TauCeti.UnicoherentSpace.of_forall_mem_connectedComponentIn_compl_union`: a connected normal
  space with this property is unicoherent.

## References

* K. Kuratowski, _Topology_, Volume II, Academic Press, 1968, §57, II, Theorem 3
* A. H. Stone, _Incidence relations in unicoherent spaces_, Trans. Amer. Math. Soc. 65 (1949),
  427–447, Theorem 1 and §4.2

The results for disjoint closed sets, among them the converse, are adapted from an earlier Lean
development by Paulo Duarte.

## Tags

unicoherent, connected, locally connected, Phragmén–Brouwer property, separation
-/

public section

open Set Topology TauCeti

variable {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X] {a b s t : Set X} {x y : X}

/-- Let `s` be a preconnected set, and let `s ∩ t` be the union of two separated sets `p` and `q`,
where `s` and `t` have disjoint frontiers. Let `e` be a set disjoint from `q` with
`frontier e ⊆ frontier q`, such that the frontier of every component of `eᶜ` lies in the frontier of
`s` or in that of `t`. If the first case occurs for the component of a point of `q`, then `s` does
not meet `e`. -/
private theorem TauCeti.disjoint_of_frontier_connectedComponentIn_compl_subset
    {p q e : Set X} (hs : IsPreconnected s) (hst : Disjoint (frontier s) (frontier t))
    (hpq : s ∩ t = p ∪ q) (hp : Disjoint (closure p) q) (hq : Disjoint p (closure q))
    (hqe : q ⊆ eᶜ) (he : frontier e ⊆ frontier q)
    (hside : ∀ w, frontier (connectedComponentIn eᶜ w) ⊆ frontier s ∨
      frontier (connectedComponentIn eᶜ w) ⊆ frontier t)
    (hy : y ∈ q) (hys : frontier (connectedComponentIn eᶜ y) ⊆ frontier s) : Disjoint s e := by
  let c := connectedComponentIn eᶜ
  -- A preconnected set lies in a component of `eᶜ` if it meets it and misses its frontier.
  have key {n d : Set X} {z w : X} (hn : IsPreconnected n) (hnd : Disjoint n d) (hz : z ∈ n)
      (hw : w ∈ n) (hze : z ∈ eᶜ) (hd : frontier (c z) ⊆ d) :
      w ∈ eᶜ ∧ (frontier (c z) ⊆ frontier s ↔ frontier (c w) ⊆ frontier s) := by
    have hwz : w ∈ c z := hn.subset_of_disjoint_frontier (hnd.mono_right hd)
      ⟨z, hz, mem_connectedComponentIn hze⟩ hw
    have hzw : c z = c w := connectedComponentIn_eq hwz
    exact ⟨connectedComponentIn_subset _ _ hwz, by rw [hzw]⟩
  -- The components of `eᶜ` with frontier in `frontier s` form a set that is open and closed in `s`.
  let u := {w | w ∈ eᶜ ∧ frontier (c w) ⊆ frontier s}
  refine disjoint_left.2 fun x hx hxe ↦ ((hs.induction₂ (fun z w ↦ z ∈ u ↔ w ∈ u) (fun z hz ↦ ?_)
    (fun _ _ _ _ _ _ ↦ Iff.trans) (fun _ _ _ _ ↦ Iff.symm) (hpq.ge (.inr hy)).1 hx).1
    ⟨hqe hy, hys⟩).1 hxe
  by_cases hzf : z ∈ frontier s ∩ frontier q
  · -- Then `z ∈ q`, and near `z` the set `s` lies in `q` and misses the frontier of `t`.
    have hzt : z ∈ interior t := of_not_not fun h ↦ disjoint_left.1 hst hzf.1
      ⟨closure_mono (subset_union_right.trans (hpq.ge.trans inter_subset_right)) hzf.2.1, h⟩
    have hsq {w : X} (hw : w ∈ s) (hwt : w ∈ interior t) (hwp : w ∉ p) : w ∈ q :=
      (hpq.le ⟨hw, interior_subset hwt⟩).resolve_left hwp
    have hzq : z ∈ q := hsq hz hzt (disjoint_right.1 hq hzf.2.1)
    obtain ⟨n, hzn, hnc, hn⟩ := locallyConnectedSpace_iff_connected_subsets.1 inferInstance z _
      (Filter.inter_mem (isOpen_interior.mem_nhds hzt)
        (isClosed_closure.isOpen_compl.mem_nhds (disjoint_right.1 hp hzq)))
    have hnt := disjoint_interior_frontier.mono_left (hn.trans inter_subset_left)
    filter_upwards [nhdsWithin_le_nhds hzn, self_mem_nhdsWithin] with w hw hws
    have hwq : w ∈ q := hsq hws (hn hw).1 fun h ↦ (hn hw).2 (subset_closure h)
    have hz' := mem_of_mem_nhds hzn
    exact ⟨fun h ↦ ⟨hqe hwq, (hside w).elim id fun hct ↦
        (key hnc hnt hw hz' (hqe hwq) hct).2.2 h.2⟩,
      fun h ↦ ⟨hqe hzq, (hside z).elim id fun hct ↦
        (key hnc hnt hz' hw (hqe hzq) hct).2.2 h.2⟩⟩
  · -- Otherwise a connected neighbourhood of `z` misses the frontiers of all these components.
    obtain ⟨n, hzn, hnc, hn⟩ := locallyConnectedSpace_iff_connected_subsets.1 inferInstance z _
      ((isClosed_frontier.inter isClosed_frontier).isOpen_compl.mem_nhds hzf)
    have hcq (w : X) : frontier (c w) ⊆ frontier q :=
      (frontier_connectedComponentIn_compl_subset_frontier w).trans he
    have hnd := disjoint_compl_left.mono_left hn
    have hz' := mem_of_mem_nhds hzn
    filter_upwards [nhdsWithin_le_nhds hzn] with w hw
    exact ⟨fun h ↦ (key hnc hnd hz' hw h.1 (subset_inter h.2 (hcq z))).imp_right (·.1 h.2),
      fun h ↦ (key hnc hnd hw hz' h.1 (subset_inter h.2 (hcq w))).imp_right (·.1 h.2)⟩

section Unicoherent

variable [UnicoherentSpace X]

/-- In a unicoherent, locally connected space, two preconnected sets with disjoint frontiers have a
preconnected intersection. -/
theorem IsPreconnected.inter_of_disjoint_frontier (hs : IsPreconnected s) (ht : IsPreconnected t)
    (hst : Disjoint (frontier s) (frontier t)) : IsPreconnected (s ∩ t) := by
  refine isPreconnected_empty.of_forall_not_separated (empty_subset _)
    fun p q hpq hp hq _ ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_
  have hxe := mem_connectedComponentIn (F := qᶜ) (disjoint_left.1 hp (subset_closure hx))
  have hqe := subset_compl_comm.1 (connectedComponentIn_subset qᶜ x)
  have he := frontier_connectedComponentIn_compl_subset_frontier (A := q) x
  -- The frontier of a component of `eᶜ`, where `e` is the component of `x` in `qᶜ`, is preconnected
  -- and lies in `frontier s ∪ frontier t`.
  have hqst : frontier q ⊆ frontier s ∪ frontier t :=
    (hp.frontier_subset_frontier_union_of_disjoint_closure hq).trans <| hpq ▸
      (frontier_inter_subset s t).trans (union_subset_union inter_subset_left inter_subset_right)
  have hside w := (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_frontier).1
    (isPreconnected_connectedComponentIn.frontier_connectedComponentIn_compl w) _ _
    isClosed_frontier isClosed_frontier
    ((frontier_connectedComponentIn_compl_subset_frontier w).trans (he.trans hqst)) hst
  have hxst := hpq.ge (.inl hx)
  exact (hside y).elim
    (fun h ↦ disjoint_left.1 (disjoint_of_frontier_connectedComponentIn_compl_subset hs hst
      hpq hp hq hqe he hside hy h) hxst.1 hxe)
    (fun h ↦ disjoint_left.1 (disjoint_of_frontier_connectedComponentIn_compl_subset ht hst.symm
      (inter_comm s t ▸ hpq) hp hq hqe he (fun w ↦ (hside w).symm) hy h) hxst.2 hxe)

/-- **The Phragmén–Brouwer property.** In a unicoherent, locally connected space, let `a` and `b` be
sets with disjoint frontiers, for instance disjoint closed sets. If two points lie in the same
connected component of `aᶜ` and in the same connected component of `bᶜ`, then they lie in the same
connected component of `(a ∪ b)ᶜ`. -/
theorem Disjoint.mem_connectedComponentIn_compl_union (hab : Disjoint (frontier a) (frontier b))
    (hya : y ∈ connectedComponentIn aᶜ x) (hyb : y ∈ connectedComponentIn bᶜ x) :
    y ∈ connectedComponentIn (a ∪ b)ᶜ x := by
  have hxa : x ∈ aᶜ := connectedComponentIn_nonempty_iff.1 ⟨y, hya⟩
  have hxb : x ∈ bᶜ := connectedComponentIn_nonempty_iff.1 ⟨y, hyb⟩
  refine (isPreconnected_connectedComponentIn.inter_of_disjoint_frontier
    isPreconnected_connectedComponentIn (hab.mono
      (frontier_connectedComponentIn_compl_subset_frontier x)
      (frontier_connectedComponentIn_compl_subset_frontier x))).subset_connectedComponentIn
    ⟨mem_connectedComponentIn hxa, mem_connectedComponentIn hxb⟩ ?_ ⟨hya, hyb⟩
  rw [compl_union]
  exact inter_subset_inter (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)

namespace IsPreconnected

/-- In a unicoherent, locally connected space, if `a` and `b` are sets with disjoint frontiers and
preconnected complements, then the complement of `a ∪ b` is preconnected. This applies to disjoint
closed sets. -/
theorem compl_union (hac : IsPreconnected aᶜ) (hbc : IsPreconnected bᶜ)
    (hab : Disjoint (frontier a) (frontier b)) : IsPreconnected (a ∪ b)ᶜ := by
  rw [Set.compl_union]
  exact hac.inter_of_disjoint_frontier hbc (by rwa [frontier_compl, frontier_compl])

/-- In a unicoherent, locally connected space, two open preconnected sets covering the space have a
preconnected intersection. For closed sets this is `IsPreconnected.inter_of_union_eq_univ`. -/
theorem inter_of_isOpen_of_union_eq_univ (hs : IsPreconnected s) (ht : IsPreconnected t)
    (hso : IsOpen s) (hto : IsOpen t) (h : s ∪ t = univ) : IsPreconnected (s ∩ t) :=
  hs.inter_of_disjoint_frontier ht <| disjoint_left.2 fun x hxs hxt ↦
    (h.ge (mem_univ x)).elim (disjoint_left.1 (disjoint_frontier_iff_isOpen.2 hso) hxs)
      (disjoint_left.1 (disjoint_frontier_iff_isOpen.2 hto) hxt)

end IsPreconnected

end Unicoherent

/-! ### The converse of the Phragmén–Brouwer property -/

namespace TauCeti

/-- **Converse of the Phragmén–Brouwer property for locally connected spaces.** Let `X` be a
connected, locally connected space such that, for any two disjoint closed sets `a` and `b`, two
points that lie in the same connected component of `aᶜ` and in the same connected component of `bᶜ`
lie in the same connected component of `(a ∪ b)ᶜ`. Then `X` is unicoherent. -/
theorem UnicoherentSpace.of_forall_mem_connectedComponentIn_compl_union_of_locallyConnectedSpace
    [ConnectedSpace X]
    (H : ∀ a b : Set X, IsClosed a → IsClosed b → Disjoint a b → ∀ x y : X,
      y ∈ connectedComponentIn aᶜ x → y ∈ connectedComponentIn bᶜ x →
      y ∈ connectedComponentIn (a ∪ b)ᶜ x) : UnicoherentSpace X := by
  refine .of_forall_isPreconnected_frontier fun s hsc hs x hx ↦ by_contra fun hn ↦ ?_
  have hwo : IsOpen (connectedComponentIn sᶜ x) := hsc.isOpen_compl.connectedComponentIn
  have hw : IsPreconnected (connectedComponentIn sᶜ x) := isPreconnected_connectedComponentIn
  have hxw : x ∈ connectedComponentIn sᶜ x := mem_connectedComponentIn hx
  have hwc := hs.compl_connectedComponentIn_compl x
  set w := connectedComponentIn sᶜ x
  -- Some component `e` of the complement of `closure w` has a frontier that is not preconnected.
  obtain ⟨y, hy, hfr⟩ :=
    isClosed_closure.exists_not_isPreconnected_frontier_connectedComponentIn_compl
      hwo.isClosed_compl hwc (compl_subset_iff_union.1 (compl_subset_compl.2 subset_closure))
      (by rwa [← sdiff_eq, ← hwo.frontier_eq])
  have he : IsPreconnected (connectedComponentIn (closure w)ᶜ y) :=
    isPreconnected_connectedComponentIn
  have hye : y ∈ connectedComponentIn (closure w)ᶜ y := mem_connectedComponentIn hy
  have hew := connectedComponentIn_subset (closure w)ᶜ y
  have hfew := (frontier_connectedComponentIn_compl_subset_frontier (A := closure w) y).trans
    frontier_closure_subset
  set e := connectedComponentIn (closure w)ᶜ y
  -- A point of `frontier e` outside `a ⊆ frontier e` joins `w` to `e` in the complement of `a`.
  have key {a : Set X} {z : X} (ha : a ⊆ frontier e) (hz : z ∈ frontier e) (hza : z ∉ a) :
      y ∈ connectedComponentIn aᶜ x := by
    have hwa : w ⊆ aᶜ := (disjoint_frontier_iff_isOpen.2 hwo).symm.subset_compl_right.trans
      (compl_subset_compl.2 (ha.trans hfew))
    have hea : e ⊆ aᶜ :=
      hew.trans (compl_subset_compl.2 ((ha.trans hfew).trans frontier_subset_closure))
    exact ((hw.subset_closure (subset_insert z w) (insert_subset (hfew hz).1 subset_closure)).union
      z (mem_insert z w) (mem_insert z e) (he.subset_closure (subset_insert z e)
        (insert_subset hz.1 subset_closure))).subset_connectedComponentIn (.inl (.inr hxw))
      (union_subset (insert_subset hza hwa) (insert_subset hza hea)) (.inr (.inr hye))
  -- So if `frontier e` splits into `h` and `k`, then `frontier e` does not separate `x` from `y`.
  refine hfr (isClosed_frontier.isPreconnected_iff_forall_disjoint.2 fun h k hh hk hhk hu
    ⟨p, hp⟩ ⟨q, hq⟩ ↦ ?_)
  have hhe := subset_union_left.trans hu.le
  have hke := subset_union_right.trans hu.le
  have hxy := H h k hh hk hhk x y (key hhe (hke hq) (disjoint_right.1 hhk hq))
    (key hke (hhe hp) (disjoint_left.1 hhk hp))
  rw [hu] at hxy
  exact connectedComponentIn_subset_of_frontier_subset (V := eᶜ)
    (fun hxe ↦ hew hxe (subset_closure hxw)) (frontier_compl e).le hxy hye

/-- A connected, locally connected space is unicoherent if and only if it has the Phragmén–Brouwer
property: for any two disjoint closed sets `a` and `b`, two points that lie in the same connected
component of `aᶜ` and in the same connected component of `bᶜ` lie in the same connected component of
`(a ∪ b)ᶜ`. -/
theorem unicoherentSpace_iff_forall_mem_connectedComponentIn_compl_union [ConnectedSpace X] :
    UnicoherentSpace X ↔ ∀ a b : Set X, IsClosed a → IsClosed b → Disjoint a b → ∀ x y : X,
      y ∈ connectedComponentIn aᶜ x → y ∈ connectedComponentIn bᶜ x →
      y ∈ connectedComponentIn (a ∪ b)ᶜ x :=
  ⟨fun _ _ _ ha hb hab _ _ ↦
    (hab.mono ha.frontier_subset hb.frontier_subset).mem_connectedComponentIn_compl_union,
    .of_forall_mem_connectedComponentIn_compl_union_of_locallyConnectedSpace⟩

omit [LocallyConnectedSpace X] in
/-- **Converse of the Phragmén–Brouwer property for normal spaces.** Let `X` be a connected normal
space such that, for any two disjoint closed sets `a` and `b`, two points that lie in the same
connected component of `aᶜ` and in the same connected component of `bᶜ` lie in the same connected
component of `(a ∪ b)ᶜ`. Then `X` is unicoherent. -/
theorem UnicoherentSpace.of_forall_mem_connectedComponentIn_compl_union [ConnectedSpace X]
    [NormalSpace X]
    (H : ∀ a b : Set X, IsClosed a → IsClosed b → Disjoint a b → ∀ x y : X,
      y ∈ connectedComponentIn aᶜ x → y ∈ connectedComponentIn bᶜ x →
      y ∈ connectedComponentIn (a ∪ b)ᶜ x) : UnicoherentSpace X where
  isPreconnected_inter s t hsc htc hs ht hst := by
    by_contra hn
    obtain ⟨u, v, hu, hv, huv, hsub, ⟨x, hx, hxu⟩, ⟨y, hy, hyv⟩⟩ :=
      (hsc.inter htc).exists_isOpen_disjoint_of_not_isPreconnected hn
    -- `t` joins `x` to `y` off `s \ (u ∪ v)`, and `s` joins them off `t \ (u ∪ v)`.
    have hta : t ⊆ (s \ (u ∪ v))ᶜ := fun z hz hzs ↦ hzs.2 (hsub ⟨hzs.1, hz⟩)
    have hsb : s ⊆ (t \ (u ∪ v))ᶜ := fun z hz hzt ↦ hzt.2 (hsub ⟨hz, hzt.1⟩)
    have hxy := H _ _ (hsc.sdiff (hu.union hv)) (htc.sdiff (hu.union hv))
      ((subset_compl_iff_disjoint_left.1 hta).mono_right sdiff_subset) x y
      (ht.subset_connectedComponentIn hx.2 hta hy.2) (hs.subset_connectedComponentIn hx.1 hsb hy.1)
    rw [← union_sdiff_distrib, hst, ← compl_eq_univ_sdiff, compl_compl] at hxy
    exact disjoint_left.1 huv (isPreconnected_connectedComponentIn.subset_left_of_subset_union hu hv
      huv (connectedComponentIn_subset _ _) ⟨x, mem_connectedComponentIn (.inl hxu), hxu⟩ hxy) hyv

end TauCeti
