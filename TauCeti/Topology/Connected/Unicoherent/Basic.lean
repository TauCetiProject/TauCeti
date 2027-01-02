/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Paulo Duarte
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Separation.Regular
public import TauCeti.Topology.Connected.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Topology.Connected.TotallyDisconnected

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
* `TauCeti.forall_isClosed_isPreconnected_inter_iff_forall_unicoherentSpace`: the intersection of
  any two closed preconnected sets of a space is preconnected if and only if every nonempty closed
  connected subset is unicoherent.
* `Homeomorph.unicoherentSpace_iff`: unicoherence is invariant under homeomorphisms.
* `TauCeti.UnicoherentSpace.of_forall_not_disjoint`: to prove that a connected space is unicoherent,
  it is enough that the intersection of two closed preconnected sets covering it is never the union
  of two disjoint nonempty closed sets.
* `TauCeti.UnicoherentSpace.of_forall_exists_continuousOn_eq_add`, the cocycle criterion: a
  connected space is unicoherent if, for some nontrivial totally disconnected group `A`, every
  continuous `A`-valued function on the intersection of two open sets covering the space is a
  difference of continuous functions on the two sets. A left-cancellative addition on `A` with
  continuous translations is enough.
* `TauCeti.UnicoherentSpace.of_forall_exists_continuousOn_eq_add_of_locallyConnectedSpace`: on a
  locally connected space the criterion needs no continuity of the translations.
* `TauCeti.UnicoherentSpace.of_forall_exists_continuousOn_eq_add_of_normalSpace`: nor does it on a
  normal space.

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

open Set Topology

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

/-- **Hereditary unicoherence.** In a topological space, the intersection of any two closed
preconnected sets is preconnected if and only if every nonempty closed connected subset is
unicoherent as a subspace. -/
theorem forall_isClosed_isPreconnected_inter_iff_forall_unicoherentSpace :
    (∀ ⦃s t : Set X⦄, IsClosed s → IsClosed t → IsPreconnected s → IsPreconnected t →
      IsPreconnected (s ∩ t)) ↔ ∀ ⦃k : Set X⦄, IsClosed k → IsConnected k → UnicoherentSpace k := by
  refine ⟨fun H k hk hkc ↦ ?_, fun H s t hsc htc hs ht ↦ ?_⟩
  · have := isConnected_iff_connectedSpace.1 hkc
    have hval := hk.isClosedEmbedding_subtypeVal
    refine ⟨fun s t hsc htc hs ht _ ↦ ?_⟩
    rw [← hval.isInducing.isPreconnected_image] at hs ht ⊢
    rw [image_inter hval.injective]
    exact H (hval.isClosedMap s hsc) (hval.isClosedMap t htc) hs ht
  · obtain hst | hst := (s ∩ t).eq_empty_or_nonempty
    · exact hst ▸ isPreconnected_empty
    -- two sets that meet have a connected union, which is unicoherent
    have hu := hsc.union htc
    have hsub : s ∩ t ⊆ s ∪ t := inter_subset_left.trans subset_union_left
    have := H hu ⟨hst.mono hsub, hs.union' hst ht⟩
    have hpre {r : Set X} (hr : IsPreconnected r) (h : r ⊆ s ∪ t) :
        IsPreconnected ((↑) ⁻¹' r : Set ↥(s ∪ t)) :=
      hr.preimage_of_isClosedMap Subtype.val_injective hu.isClosedMap_subtypeVal (by simpa)
    have h := (hpre hs subset_union_left).inter_of_union_eq_univ (hpre ht subset_union_right)
      (hsc.preimage continuous_subtypeVal) (htc.preimage continuous_subtypeVal)
      (by rw [← preimage_union, Subtype.coe_preimage_self])
    rwa [← preimage_inter, ← IsInducing.subtypeVal.isPreconnected_image,
      Subtype.image_preimage_coe, inter_eq_right.2 hsub] at h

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

/-- The cocycle criterion under the hypothesis its proof uses: right translations of `A` preserve
continuity of functions on open subsets of `X`. -/
private theorem of_forall_exists_continuousOn_eq_add_aux {A : Type*} [Add A] [IsLeftCancelAdd A]
    [TopologicalSpace A] [TotallyDisconnectedSpace A] [Nontrivial A] [ConnectedSpace X]
    (hA : ∀ U : Set X, IsOpen U → ∀ a : X → A, ContinuousOn a U → ∀ m : A,
      ContinuousOn (a · + m) U)
    (H : ∀ U V : Set X, IsOpen U → IsOpen V → U ∪ V = univ → ∀ g : X → A,
      ContinuousOn g (U ∩ V) → ∃ a b : X → A, ContinuousOn a U ∧ ContinuousOn b V ∧
        ∀ x ∈ U ∩ V, b x = a x + g x) :
    UnicoherentSpace X := by
  classical
  obtain ⟨k, l, hkl⟩ := exists_pair_ne A
  refine of_forall_not_disjoint fun s t c d hsc htc hs ht hst hc hd hcd hu ⟨p, hp⟩ ⟨q, hq⟩ ↦ ?_
  have hpst : p ∈ s ∩ t := hu ▸ Or.inl hp
  have hqst : q ∈ s ∩ t := hu ▸ Or.inr hq
  have hpd : p ∈ dᶜ := hcd.notMem_of_mem_left hp
  have hqc : q ∈ cᶜ := hcd.notMem_of_mem_right hq
  have hcov : dᶜ ∪ cᶜ = univ := by rw [← compl_inter, hcd.symm.inter_eq, compl_empty]
  -- The function equal to `k` on `s` and to `l` off `s` is continuous off `s ∩ t`.
  have hg : ContinuousOn (s.piecewise (fun _ ↦ k) fun _ ↦ l) (dᶜ ∩ cᶜ) := by
    rw [← compl_union, union_comm, hu, compl_inter]
    refine ContinuousOn.union_of_isOpen ?_ ?_ hsc.isOpen_compl htc.isOpen_compl
    · exact continuousOn_const.congr fun x hx ↦ piecewise_eq_of_notMem _ _ _ hx
    · exact continuousOn_const.congr fun x hx ↦ piecewise_eq_of_mem _ _ _
        ((hst.ge (mem_univ x)).resolve_right hx)
  obtain ⟨a, b, ha, hb, hab⟩ := H dᶜ cᶜ hd.isOpen_compl hc.isOpen_compl hcov _ hg
  -- If `b = a + m` on the part of a preconnected set `r` off `c ∪ d`, then `b q = a p + m`.
  have key {r : Set X} (hr : IsPreconnected r) (m : A) (hpr : p ∈ r) (hqr : q ∈ r)
      (h : ∀ x ∈ r, x ∈ dᶜ ∩ cᶜ → s.piecewise (fun _ ↦ k) (fun _ ↦ l) x = m) : a p + m = b q :=
    hr.eq_of_eqOn_inter (f := (a · + m)) hd.isOpen_compl hc.isOpen_compl
      ((subset_univ r).trans hcov.ge)
      ((hA _ hd.isOpen_compl a ha m).mono inter_subset_right)
      (hb.mono inter_subset_right) (fun x hx ↦ by simp only [hab x hx.2, h x hx.1 hx.2])
      ⟨hpr, hpd⟩ ⟨hqr, hqc⟩
  have hk : a p + k = b q := key hs k hpst.1 hqst.1 fun x hx _ ↦ piecewise_eq_of_mem _ _ _ hx
  have hl : a p + l = b q := key ht l hpst.2 hqst.2 fun x hx hxcd ↦
    piecewise_eq_of_notMem _ _ _ fun hxs ↦ (hu.ge ⟨hxs, hx⟩).elim hxcd.2 hxcd.1
  exact hkl (add_left_cancel (hk.trans hl.symm))

/-- **Cocycle criterion.** Let `A` be a nontrivial totally disconnected space with a
left-cancellative addition whose right translations `· + m` are continuous, for example a discrete
group or `ℚ`. A connected space is unicoherent if, for every two open sets `U` and `V` covering it,
every function `g` to `A` that is continuous on `U ∩ V` satisfies `b = a + g` on `U ∩ V` for some
`a` continuous on `U` and `b` continuous on `V`. -/
theorem of_forall_exists_continuousOn_eq_add {A : Type*} [Add A] [IsLeftCancelAdd A]
    [TopologicalSpace A] [ContinuousConstVAdd Aᵃᵒᵖ A] [TotallyDisconnectedSpace A] [Nontrivial A]
    [ConnectedSpace X]
    (H : ∀ U V : Set X, IsOpen U → IsOpen V → U ∪ V = univ → ∀ g : X → A,
      ContinuousOn g (U ∩ V) → ∃ a b : X → A, ContinuousOn a U ∧ ContinuousOn b V ∧
        ∀ x ∈ U ∩ V, b x = a x + g x) :
    UnicoherentSpace X :=
  of_forall_exists_continuousOn_eq_add_aux (fun _ _ _ ha m ↦
    (continuous_const_vadd (AddOpposite.op m)).comp_continuousOn ha) H

/-- **Cocycle criterion for locally connected spaces.** For a locally connected space `X`, the
criterion `UnicoherentSpace.of_forall_exists_continuousOn_eq_add` needs no continuity of the
addition of `A`: continuous functions from open subsets of `X` to `A` are locally constant. -/
theorem of_forall_exists_continuousOn_eq_add_of_locallyConnectedSpace {A : Type*} [Add A]
    [IsLeftCancelAdd A] [TopologicalSpace A] [TotallyDisconnectedSpace A] [Nontrivial A]
    [ConnectedSpace X] [LocallyConnectedSpace X]
    (H : ∀ U V : Set X, IsOpen U → IsOpen V → U ∪ V = univ → ∀ g : X → A,
      ContinuousOn g (U ∩ V) → ∃ a b : X → A, ContinuousOn a U ∧ ContinuousOn b V ∧
        ∀ x ∈ U ∩ V, b x = a x + g x) :
    UnicoherentSpace X :=
  of_forall_exists_continuousOn_eq_add_aux (fun _ hU _ ha m _ hx ↦
    (Filter.EventuallyEq.continuousAt <| (ha.eventually_eq_of_locallyConnectedSpace
      (hU.mem_nhds hx)).mono fun _ hy ↦ congrArg (· + m) hy).continuousWithinAt) H

/-- **Cocycle criterion for normal spaces.** For a normal space `X`, the criterion
`UnicoherentSpace.of_forall_exists_continuousOn_eq_add` needs no continuity of the addition of `A`:
two closed sets `s` and `t` covering `X` whose intersection is not preconnected lie in open sets `U`
and `V` whose intersection is the union of two disjoint open sets, both meeting `s ∩ t`. If `s` and
`t` are connected, then `a` is constant on `s` and `b` is constant on `t`. -/
theorem of_forall_exists_continuousOn_eq_add_of_normalSpace {A : Type*} [Add A] [IsLeftCancelAdd A]
    [TopologicalSpace A] [TotallyDisconnectedSpace A] [Nontrivial A] [ConnectedSpace X]
    [NormalSpace X]
    (H : ∀ U V : Set X, IsOpen U → IsOpen V → U ∪ V = univ → ∀ g : X → A,
      ContinuousOn g (U ∩ V) → ∃ a b : X → A, ContinuousOn a U ∧ ContinuousOn b V ∧
        ∀ x ∈ U ∩ V, b x = a x + g x) :
    UnicoherentSpace X := by
  classical
  obtain ⟨k, l, hkl⟩ := exists_pair_ne A
  refine of_forall_not_disjoint fun s t c d hsc htc hs ht hst hc hd hcd hu ⟨p, hp⟩ ⟨q, hq⟩ ↦ ?_
  obtain ⟨M, N, hM, hN, hcM, hdN, hMN⟩ := normal_separation hc hd hcd
  have hr : s ∩ t ⊆ M ∪ N := hu.ge.trans (union_subset_union hcM hdN)
  -- The open sets `s ∪ M ∪ N` and `t ∪ M ∪ N` cover the space and meet in `M ∪ N`.
  have hsU : s ⊆ (t \ (M ∪ N))ᶜ := fun x hx hxt ↦ hxt.2 (hr ⟨hx, hxt.1⟩)
  have htV : t ⊆ (s \ (M ∪ N))ᶜ := fun x hx hxs ↦ hxs.2 (hr ⟨hxs.1, hx⟩)
  have hUV : (t \ (M ∪ N))ᶜ ∩ (s \ (M ∪ N))ᶜ ⊆ M ∪ N := fun x hx ↦ by_contra fun hxn ↦
    (hst.ge (mem_univ x)).elim (fun h ↦ hx.2 ⟨h, hxn⟩) fun h ↦ hx.1 ⟨h, hxn⟩
  have hg : ContinuousOn (M.piecewise (fun _ ↦ k) fun _ ↦ l) (M ∪ N) :=
    (continuousOn_const.congr fun x hx ↦ piecewise_eq_of_mem _ _ _ hx).union_of_isOpen
      (continuousOn_const.congr fun x hx ↦ piecewise_eq_of_notMem _ _ _
        (hMN.notMem_of_mem_right hx)) hM hN
  obtain ⟨a, b, ha, hb, hab⟩ := H _ _ (htc.sdiff (hM.union hN)).isOpen_compl
    (hsc.sdiff (hM.union hN)).isOpen_compl
    (univ_subset_iff.1 (hst.ge.trans (union_subset_union hsU htV))) _ (hg.mono hUV)
  have hpst : p ∈ s ∩ t := hu ▸ Or.inl hp
  have hqst : q ∈ s ∩ t := hu ▸ Or.inr hq
  -- So `a` is constant on `s` and `b` is constant on `t`.
  have hapq : a p = a q := (hs.image a (ha.mono hsU)).subsingleton
    (mem_image_of_mem a hpst.1) (mem_image_of_mem a hqst.1)
  have hbpq : b p = b q := (ht.image b (hb.mono htV)).subsingleton
    (mem_image_of_mem b hpst.2) (mem_image_of_mem b hqst.2)
  have hp' := hab p ⟨hsU hpst.1, htV hpst.2⟩
  have hq' := hab q ⟨hsU hqst.1, htV hqst.2⟩
  rw [piecewise_eq_of_mem _ _ _ (hcM hp)] at hp'
  rw [piecewise_eq_of_notMem _ _ _ (hMN.notMem_of_mem_right (hdN hq)), ← hapq, ← hbpq] at hq'
  exact hkl (add_left_cancel (hp'.symm.trans hq'))

end UnicoherentSpace

end TauCeti
