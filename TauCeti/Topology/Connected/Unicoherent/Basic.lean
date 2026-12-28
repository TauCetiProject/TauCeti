/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Paulo Duarte
-/
module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Topology.Homeomorph.Defs
public import TauCeti.Topology.Connected.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Unicoherent spaces

A connected topological space is _unicoherent_ if, whenever two closed connected sets cover it,
their intersection is connected. The real line and the plane are unicoherent; the circle is not,
since its two closed half-circles meet in two points. Unicoherence is the form in which point-set
arguments use that a space has no hole: it makes intersections and frontiers connected without a
Jordan curve theorem.

## Main definitions

* `TauCeti.UnicoherentSpace X`: the space `X` is unicoherent.

## Main statements

* `IsPreconnected.inter_of_union_eq_univ`, `IsConnected.inter_of_union_eq_univ`: two closed
  (pre)connected sets covering a unicoherent space have a (pre)connected intersection.
* `TauCeti.unicoherentSpace_iff_isConnected_inter`: the definition in terms of connected sets.
* `Homeomorph.unicoherentSpace_iff`: unicoherence is invariant under homeomorphisms.
* `TauCeti.UnicoherentSpace.of_forall_not_disjoint`: to prove that a connected space is unicoherent,
  it is enough that the intersection of two closed preconnected sets covering it is never the union
  of two disjoint nonempty closed sets.
* `TauCeti.UnicoherentSpace.of_forall_exists_continuousOn_eq_add`, the cocycle criterion: a
  connected space is unicoherent if, for some nontrivial discrete group `A`, every locally constant
  `A`-valued function on the intersection of two open sets covering the space is a difference of
  locally constant functions on the two sets.

## Implementation notes

The class is stated with `IsPreconnected`, so that an empty set needs no separate case.

## References

* K. Kuratowski, _Topology_, Volume II, Academic Press, 1968, §46, X
* A. H. Stone, _Incidence relations in unicoherent spaces_, Trans. Amer. Math. Soc. 65 (1949),
  427–447

## Tags

unicoherent, connected
-/

public section

open Set

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {s t : Set X}

/-- A topological space is *unicoherent* if it is connected and, whenever two closed preconnected
sets cover it, their intersection is preconnected. -/
class UnicoherentSpace (X : Type*) [TopologicalSpace X] : Prop extends ConnectedSpace X where
  /-- Two closed preconnected sets covering the space have a preconnected intersection. Use
  `IsPreconnected.inter_of_union_eq_univ` instead. -/
  isPreconnected_inter : ∀ ⦃s t : Set X⦄, IsClosed s → IsClosed t → IsPreconnected s →
    IsPreconnected t → s ∪ t = univ → IsPreconnected (s ∩ t)

/-- Two closed preconnected sets covering a unicoherent space have a preconnected intersection. -/
theorem _root_.IsPreconnected.inter_of_union_eq_univ [UnicoherentSpace X] (hs : IsPreconnected s)
    (ht : IsPreconnected t) (hsc : IsClosed s) (htc : IsClosed t) (h : s ∪ t = univ) :
    IsPreconnected (s ∩ t) :=
  UnicoherentSpace.isPreconnected_inter hsc htc hs ht h

/-- Two closed connected sets covering a unicoherent space have a connected intersection. -/
theorem _root_.IsConnected.inter_of_union_eq_univ [UnicoherentSpace X] (hs : IsConnected s)
    (ht : IsConnected t) (hsc : IsClosed s) (htc : IsClosed t) (h : s ∪ t = univ) :
    IsConnected (s ∩ t) := by
  refine ⟨?_, hs.isPreconnected.inter_of_union_eq_univ ht.isPreconnected hsc htc h⟩
  simpa using isPreconnected_closed_iff.1 isPreconnected_univ s t hsc htc h.ge
    (by simpa using hs.nonempty) (by simpa using ht.nonempty)

/-- A space is unicoherent if and only if it is connected and every two closed connected sets
covering it have a connected intersection. -/
theorem unicoherentSpace_iff_isConnected_inter :
    UnicoherentSpace X ↔ ConnectedSpace X ∧ ∀ s t : Set X, IsClosed s → IsClosed t →
      IsConnected s → IsConnected t → s ∪ t = univ → IsConnected (s ∩ t) := by
  refine ⟨fun _ ↦ ⟨inferInstance, fun s t hsc htc hs ht h ↦
    hs.inter_of_union_eq_univ ht hsc htc h⟩, fun ⟨_, H⟩ ↦ ⟨fun s t hsc htc hs ht h ↦ ?_⟩⟩
  obtain rfl | hsne := s.eq_empty_or_nonempty
  · simpa using isPreconnected_empty
  obtain rfl | htne := t.eq_empty_or_nonempty
  · simpa using isPreconnected_empty
  exact (H s t hsc htc ⟨hsne, hs⟩ ⟨htne, ht⟩ h).isPreconnected

/-- A space homeomorphic to a unicoherent space is unicoherent. -/
protected theorem _root_.Homeomorph.unicoherentSpace [UnicoherentSpace X] (e : X ≃ₜ Y) :
    UnicoherentSpace Y where
  toConnectedSpace := e.surjective.connectedSpace e.continuous
  isPreconnected_inter s t hsc htc hs ht h := by
    rw [← e.isPreconnected_preimage] at hs ht ⊢
    rw [preimage_inter]
    exact hs.inter_of_union_eq_univ ht (hsc.preimage e.continuous) (htc.preimage e.continuous)
      (by rw [← preimage_union, h, preimage_univ])

/-- Of two homeomorphic spaces, one is unicoherent if and only if the other is. -/
theorem _root_.Homeomorph.unicoherentSpace_iff (e : X ≃ₜ Y) :
    UnicoherentSpace X ↔ UnicoherentSpace Y :=
  ⟨fun _ ↦ e.unicoherentSpace, fun _ ↦ e.symm.unicoherentSpace⟩

namespace UnicoherentSpace

/-- A connected space is unicoherent if the intersection of two closed preconnected sets covering
it is never the union of two disjoint nonempty closed sets. -/
theorem of_forall_not_disjoint [ConnectedSpace X]
    (H : ∀ s t c d : Set X, IsClosed s → IsClosed t → IsPreconnected s → IsPreconnected t →
      s ∪ t = univ → IsClosed c → IsClosed d → Disjoint c d → c ∪ d = s ∩ t → c.Nonempty →
      d.Nonempty → False) : UnicoherentSpace X where
  isPreconnected_inter s t hsc htc hs ht h :=
    (hsc.inter htc).isPreconnected_iff_forall_disjoint.2 fun c d ↦ H s t c d hsc htc hs ht h

variable {A : Type*} [AddGroup A] [TopologicalSpace A] [DiscreteTopology A]

/-- Let `c` and `d` be disjoint closed sets, and let `a` and `b` be locally constant off `d` and off
`c` respectively. If `b = a + k` on the part of a preconnected set `r` outside `c ∪ d`, then
`b q = a p + k` for all points `p ∉ d` and `q ∈ d` of `r`. -/
private theorem eq_add_of_isPreconnected {r c d : Set X} (hr : IsPreconnected r) (hc : IsClosed c)
    (hd : IsClosed d) (hcd : Disjoint c d) {a b : X → A} (ha : ContinuousOn a dᶜ)
    (hb : ContinuousOn b cᶜ) {k : A} (hab : ∀ x ∈ r, x ∉ c → x ∉ d → b x = a x + k) {p q : X}
    (hp : p ∈ r) (hpd : p ∉ d) (hq : q ∈ r) (hqd : q ∈ d) : b q = a p + k := by
  classical
  -- `b` on `d` and `a + k` off `d` glue to a locally constant function on `r`.
  have hcont : ContinuousOn (d.piecewise b (a · + k)) r := by
    refine continuousOn_of_locally_continuousOn fun z _ ↦ ?_
    by_cases hz : z ∈ d
    · refine ⟨cᶜ, hc.isOpen_compl, hcd.notMem_of_mem_right hz,
        (hb.mono inter_subset_right).congr fun w hw ↦ ?_⟩
      by_cases hwd : w ∈ d
      · simp [hwd]
      · simp [hwd, hab w hw.1 hw.2 hwd]
    · exact ⟨dᶜ, hd.isOpen_compl, hz,
        ((ha.mono inter_subset_right).add continuousOn_const).congr fun w hw ↦
          piecewise_eq_of_notMem _ _ _ hw.2⟩
  simpa [hpd, hqd] using hr.constant hcont hq hp

/-- **Cocycle criterion.** Let `A` be a nontrivial discrete group. A connected space is unicoherent
if, for every two open sets `U` and `V` covering it, every function `g` to `A` that is locally
constant on `U ∩ V` satisfies `b = a + g` on `U ∩ V` for some `a` locally constant on `U` and `b`
locally constant on `V`. -/
theorem of_forall_exists_continuousOn_eq_add [Nontrivial A] [ConnectedSpace X]
    (H : ∀ U V : Set X, IsOpen U → IsOpen V → U ∪ V = univ → ∀ g : X → A,
      ContinuousOn g (U ∩ V) → ∃ a b : X → A, ContinuousOn a U ∧ ContinuousOn b V ∧
        ∀ x ∈ U ∩ V, b x = a x + g x) :
    UnicoherentSpace X := by
  classical
  obtain ⟨k, hk⟩ := exists_ne (0 : A)
  refine of_forall_not_disjoint fun s t c d hsc htc hs ht hst hc hd hcd hu ⟨p, hp⟩ ⟨q, hq⟩ ↦ ?_
  have hpst : p ∈ s ∩ t := hu ▸ Or.inl hp
  have hqst : q ∈ s ∩ t := hu ▸ Or.inr hq
  have hpd : p ∉ d := hcd.notMem_of_mem_left hp
  -- The function equal to `0` on `s` and to `k` off `s` is locally constant off `s ∩ t`.
  have hg : ContinuousOn (s.piecewise (fun _ ↦ 0) fun _ ↦ k) (dᶜ ∩ cᶜ) := by
    rw [← compl_union, union_comm, hu, compl_inter]
    refine ContinuousOn.union_of_isOpen ?_ ?_ hsc.isOpen_compl htc.isOpen_compl
    · exact continuousOn_const.congr fun x hx ↦ piecewise_eq_of_notMem _ _ _ hx
    · exact continuousOn_const.congr fun x hx ↦ piecewise_eq_of_mem _ _ _
        ((hst.ge (mem_univ x)).resolve_right hx)
  obtain ⟨a, b, ha, hb, hab⟩ := H dᶜ cᶜ hd.isOpen_compl hc.isOpen_compl
    (by rw [← compl_inter, hcd.symm.inter_eq, compl_empty]) _ hg
  have h₀ : b q = a p + 0 := eq_add_of_isPreconnected hs hc hd hcd ha hb
    (fun x hx hxc hxd ↦ by simp [hab x ⟨hxd, hxc⟩, hx]) hpst.1 hpd hqst.1 hq
  have h₁ : b q = a p + k := eq_add_of_isPreconnected ht hc hd hcd ha hb
    (fun x hx hxc hxd ↦ by
      have hxs : x ∉ s := fun hxs ↦ (hu.ge ⟨hxs, hx⟩).elim hxc hxd
      simp [hab x ⟨hxd, hxc⟩, hxs]) hpst.2 hpd hqst.2 hq
  exact hk (add_left_cancel (h₁.symm.trans h₀))

end UnicoherentSpace

end TauCeti
