/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.ContinuousAut.CompactOpenSubgroup
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Topology.Algebra.Group.Compact
import TauCeti.Topology.Algebra.Nonarchimedean.Basic

/-!
# Compact open subgroups of invertible pro-order

The images of a compact open subgroup of invertible pro-order under continuous automorphisms of the
ambient group again have invertible pro-order. In particular this holds for its conjugates
`g U g⁻¹`. The same is true of the trace on `H ⊓ N` of a compact open subgroup of a
nonarchimedean subgroup `N`, if `H ⊓ N` is closed in `N`.

If a group is the directed union of compact open subgroups of invertible pro-order, every compact
subset lies in a compact open subgroup of invertible pro-order, and then every compact open subgroup
has invertible pro-order. Conversely, if compact subsets lie in such subgroups, the group is the
directed union of them. This applies to the unipotent radical of a parabolic subgroup.

## Main results

* `TauCeti.HasUnitProOrder.smul_compactOpenSubgroup`: the image under a continuous automorphism.
* `TauCeti.HasUnitProOrder.infTrace`: the trace on `H ⊓ N` of a compact open subgroup of `N`.
* `TauCeti.exists_compactOpenSubgroup_hasUnitProOrder_superset`: compact subsets of a directed union
  of compact open subgroups of invertible pro-order.
* `TauCeti.exists_directed_isOpen_isCompact_hasUnitProOrder_eq_iSup`: conversely, if compact subsets
  lie in compact open subgroups of invertible pro-order, the group is a directed union of these.
* `TauCeti.CompactOpenSubgroup.hasUnitProOrder_of_forall_isCompact`: if compact subsets lie in
  compact open subgroups of invertible pro-order, all compact open subgroups have invertible
  pro-order.
-/

public section

open Set

namespace TauCeti

universe v

variable {A : Type*} {G : Type v} [Semiring A] [Group G] [TopologicalSpace G]

/-- The image of a compact open subgroup of invertible pro-order under a continuous automorphism of
the ambient group has invertible pro-order. For `φ = ContinuousAut.conj g` this is the conjugate
`g U g⁻¹`. -/
theorem HasUnitProOrder.smul_compactOpenSubgroup {U : CompactOpenSubgroup G}
    (h : HasUnitProOrder A U.toOpenSubgroup) (φ : ContinuousAut G) :
    HasUnitProOrder A (φ • U).toOpenSubgroup := by
  have key : HasUnitProOrder A (U.toSubgroup.map φ.toMulEquiv.toMonoidHom) :=
    HasUnitProOrder.of_equiv (U := U.toSubgroup) h (φ.subgroupMap U.toSubgroup)
  rw [← ContinuousAut.smul_compactOpenSubgroup_toSubgroup] at key
  -- `toOpenSubgroup` and `toSubgroup` have the same underlying topological group
  exact key

/-- For `N` nonarchimedean and `H ⊓ N` closed in `N`, the trace on `H ⊓ N` of a compact open
subgroup of `N` of invertible pro-order has invertible pro-order. -/
theorem HasUnitProOrder.infTrace {N H : Subgroup G} [NonarchimedeanGroup N]
    {U : CompactOpenSubgroup N} (h : HasUnitProOrder A U.toSubgroup)
    (hH : IsClosed (H.subgroupOf N : Set N)) :
    HasUnitProOrder A (U.infTrace hH).toSubgroup := by
  have : NonarchimedeanGroup U.toOpenSubgroup :=
    inferInstanceAs (NonarchimedeanGroup U.toSubgroup)
  rw [CompactOpenSubgroup.toSubgroup_infTrace]
  -- `toOpenSubgroup` and `toSubgroup` have the same underlying topological group, and so do the
  -- preimages of the two
  exact h.comap U.isCompact (.inclusion inf_le_right)

/-- **Compact subsets of a directed union of compact open subgroups.** Let the subgroup `N` be the
directed union of compact subgroups `K i` of invertible pro-order that are open in `N`, and let `Q`
be a subgroup containing `N`. Every compact subset of `N`, regarded as a subgroup of `Q`, lies in a
compact open subgroup of invertible pro-order. -/
theorem exists_compactOpenSubgroup_hasUnitProOrder_superset {κ : Type*}
    {K : κ → Subgroup G} (hK : Directed (· ≤ ·) K) {N Q : Subgroup G} (hNQ : N ≤ Q)
    (hN : N = ⨆ i, K i) (hKo : ∀ i, IsOpen ((K i).subgroupOf N : Set N))
    (hKc : ∀ i, IsCompact (K i : Set G)) (hKA : ∀ i, HasUnitProOrder A (K i))
    {C : Set (N.subgroupOf Q)} (hC : IsCompact C) :
    ∃ U : CompactOpenSubgroup (N.subgroupOf Q), HasUnitProOrder A U.toSubgroup ∧ C ⊆ U := by
  rcases isEmpty_or_nonempty κ with _ | _
  · obtain rfl : N = ⊥ := hN.trans (iSup_of_empty K)
    have : Subsingleton ((⊥ : Subgroup G).subgroupOf Q) := by
      rw [Subgroup.bot_subgroupOf]
      infer_instance
    exact ⟨⟨⊤, (toFinite _).isCompact⟩, hasUnitProOrder_of_subsingleton, fun _ _ ↦ trivial⟩
  have hi : Topology.IsInducing fun x : N.subgroupOf Q ↦ ((x : Q) : G) :=
    Topology.IsInducing.subtypeVal.comp .subtypeVal
  obtain ⟨i, hCi⟩ := Subgroup.exists_subset_of_isCompact hK hN hKo (hC.image hi.continuous)
    (image_subset_iff.2 fun x _ ↦ Subgroup.mem_subgroupOf.1 x.property)
  have hKN : K i ≤ N := hN ▸ le_iSup K i
  have ho : IsOpen (((K i).subgroupOf Q).subgroupOf (N.subgroupOf Q) : Set (N.subgroupOf Q)) := by
    have h : (((K i).subgroupOf Q).subgroupOf (N.subgroupOf Q) : Set (N.subgroupOf Q)) =
        (fun x : N.subgroupOf Q ↦ (⟨x, Subgroup.mem_subgroupOf.1 x.property⟩ : N)) ⁻¹'
          ((K i).subgroupOf N : Set N) := by
      ext; simp only [SetLike.mem_coe, mem_preimage, Subgroup.mem_subgroupOf]
    rw [h]
    exact (hKo i).preimage (hi.continuous.subtype_mk _)
  have hc : IsCompact (((K i).subgroupOf Q).subgroupOf (N.subgroupOf Q) :
      Set (N.subgroupOf Q)) := by
    have h : (((K i).subgroupOf Q).subgroupOf (N.subgroupOf Q) : Set (N.subgroupOf Q)) =
        (fun x : N.subgroupOf Q ↦ ((x : Q) : G)) ⁻¹' K i := by
      ext; simp only [SetLike.mem_coe, mem_preimage, Subgroup.mem_subgroupOf]
    rw [h]
    exact hi.isCompact_preimage' (hKc i) fun x hx ↦
      ⟨⟨⟨x, hNQ (hKN hx)⟩, Subgroup.mem_subgroupOf.2 (hKN hx)⟩, rfl⟩
  refine ⟨⟨⟨_, ho⟩, hc⟩, ?_,
    fun x hx ↦ Subgroup.mem_subgroupOf.2 (Subgroup.mem_subgroupOf.2 (hCi ⟨x, hx, rfl⟩))⟩
  exact (Subgroup.hasUnitProOrder_subgroupOf_iff (Subgroup.comap_mono hKN)).2
    ((Subgroup.hasUnitProOrder_subgroupOf_iff (hKN.trans hNQ)).2 (hKA i))

/-- **A group exhausted by compact open subgroups is their directed union.** If every compact subset
of the subgroup `N` lies in a compact open subgroup of `N` of invertible pro-order, then `N` is the
directed union of compact subgroups `K i` of invertible pro-order that are open in `N`. This is the
converse of `TauCeti.exists_compactOpenSubgroup_hasUnitProOrder_superset`, and it gives the
hypotheses of the exactness theorems for Jacquet modules. -/
theorem exists_directed_isOpen_isCompact_hasUnitProOrder_eq_iSup {N : Subgroup G}
    (h : ∀ C : Set N, IsCompact C →
      ∃ U : CompactOpenSubgroup N, HasUnitProOrder A U.toSubgroup ∧ C ⊆ U) :
    ∃ (κ : Type v) (K : κ → Subgroup G), Directed (· ≤ ·) K ∧ N = ⨆ i, K i ∧
      ∀ i, IsOpen ((K i).subgroupOf N : Set N) ∧ IsCompact (K i : Set G) ∧
        HasUnitProOrder A (K i) := by
  refine ⟨{U : CompactOpenSubgroup N // HasUnitProOrder A U.toSubgroup},
    fun U ↦ U.val.toSubgroup.map N.subtype, fun U V ↦ ?_,
    le_antisymm (fun n hn ↦ ?_) (iSup_le fun U ↦ Subgroup.map_subtype_le _), fun U ↦ ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨W, hW, hUV⟩ := h (U.val ∪ V.val) (U.val.isCompact.union V.val.isCompact)
    exact ⟨⟨W, hW⟩, Subgroup.map_mono (SetLike.coe_subset_coe.1 (subset_union_left.trans hUV)),
      Subgroup.map_mono (SetLike.coe_subset_coe.1 (subset_union_right.trans hUV))⟩
  · obtain ⟨U, hU, hnU⟩ := h {⟨n, hn⟩} isCompact_singleton
    exact Subgroup.mem_iSup_of_mem ⟨U, hU⟩ ⟨⟨n, hn⟩, hnU rfl, rfl⟩
  · rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective N.subtype_injective]
    exact U.val.isOpen
  · rw [Subgroup.coe_map]
    exact U.val.isCompact.image continuous_subtypeVal
  · exact U.property.of_surjective (N.subtype.subgroupMap _)
      ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)
      (N.subtype.subgroupMap_surjective _)

/-- If every compact subset of `G` lies in a compact open subgroup of invertible pro-order, then
every compact open subgroup of `G` has invertible pro-order. -/
theorem CompactOpenSubgroup.hasUnitProOrder_of_forall_isCompact [SeparatelyContinuousMul G]
    (U : CompactOpenSubgroup G) (h : ∀ C : Set G, IsCompact C →
      ∃ V : CompactOpenSubgroup G, HasUnitProOrder A V.toSubgroup ∧ C ⊆ V) :
    HasUnitProOrder A U.toSubgroup :=
  let ⟨V, hV, hUV⟩ := h U U.isCompact
  -- `toOpenSubgroup` and `toSubgroup` have the same underlying set and topological group
  hV.mono_openSubgroup (H := U.toOpenSubgroup) V.isCompact
    ((CompactOpenSubgroup.toOpenSubgroup_le U V).2 (SetLike.coe_subset_coe.1 hUV))

end TauCeti
