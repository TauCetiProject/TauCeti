/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Topology.Constructible
public import Mathlib.Topology.GDelta.Basic
import TauCeti.Topology.LocallyClosed

/-!
# Constructible sets

Every constructible set is retrocompact. In a quasi-compact space it is quasi-compact.

A retrocompact subspace, in particular a constructible one, of a quasi-compact space is
quasi-compact (`IsRetrocompact.compactSpace`). If the space has a basis of quasi-compact open sets,
so has the subspace (`IsRetrocompact.prespectralSpace`). If the space is moreover quasi-separated,
so is the subspace (`IsRetrocompact.quasiSeparatedSpace`).

A constructible set has nowhere dense frontier. Consequently, a dense constructible set
has dense interior. This supplies the open subset of a dominant finite-presentation image
used in conjunction with Chevalley's theorem.
-/

public section

open Set TopologicalSpace Topology

namespace IsRetrocompact

variable {X : Type*} [TopologicalSpace X] {s : Set X}

/-- A retrocompact subspace of a quasi-compact space is quasi-compact. -/
theorem compactSpace [CompactSpace X] (hs : IsRetrocompact s) : CompactSpace s :=
  isCompact_iff_compactSpace.1 hs.isCompact

/-- A retrocompact subspace of a space with a basis of quasi-compact open sets has such a basis. -/
theorem prespectralSpace [PrespectralSpace X] (hs : IsRetrocompact s) : PrespectralSpace s :=
  .of_isInducing _ .subtypeVal (IsRetrocompact_iff_isSpectralMap_subtypeVal.1 hs)

/-- A retrocompact subspace of a quasi-separated space with a basis of quasi-compact open sets is
quasi-separated. -/
theorem quasiSeparatedSpace [QuasiSeparatedSpace X] [PrespectralSpace X]
    (hs : IsRetrocompact s) : QuasiSeparatedSpace s := by
  have hb := (IsInducing.subtypeVal (t := s)).isTopologicalBasis PrespectralSpace.isTopologicalBasis
  refine .of_isTopologicalBasis (image_eq_range _ _ ▸ hb) fun ⟨U, hU, hU'⟩ ⟨V, hV, hV'⟩ ↦ ?_
  have hf := IsRetrocompact_iff_isSpectralMap_subtypeVal.1 hs
  exact hf.isCompact_preimage_of_isOpen (hU.inter hV)
    (QuasiSeparatedSpace.inter_isCompact U V hU hU' hV hV')

end IsRetrocompact

namespace Topology.IsConstructible

variable {X : Type*} [TopologicalSpace X] {s : Set X}

/-- The frontier of a constructible set is nowhere dense. -/
theorem isNowhereDense_frontier (hs : IsConstructible s) : IsNowhereDense (frontier s) := by
  induction hs using IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ => exact hU.isNowhereDense_frontier
  | union s _ t _ hs ht => exact hs.frontier_union ht
  | compl s _ hs => rwa [frontier_compl]

/-- A dense constructible set has dense interior, with no separation hypothesis. -/
theorem dense_interior (hs : IsConstructible s) (hd : Dense s) : Dense (interior s) := by
  have h : Dense (frontier s)ᶜ :=
    (isClosed_isNowhereDense_iff_compl.mp ⟨isClosed_frontier, hs.isNowhereDense_frontier⟩).2
  rwa [← closure_sdiff_frontier, hd.closure_eq, ← Set.compl_eq_univ_sdiff]

/-- A constructible set meets every quasi-compact open set in a quasi-compact set. -/
theorem isRetrocompact (hs : IsConstructible s) : IsRetrocompact s := by
  induction s, hs using BooleanSubalgebra.closure_sdiff_sup_induction with
  | isSublattice =>
    exact ⟨fun s hs t ht ↦ ⟨hs.1.union ht.1, hs.2.union ht.2⟩,
      fun s hs t ht ↦ ⟨hs.1.inter ht.1, hs.2.inter_isOpen ht.2 ht.1⟩⟩
  | bot_mem => exact ⟨isOpen_empty, .empty⟩
  | top_mem => exact ⟨isOpen_univ, .univ⟩
  | sdiff U hU V hV =>
    intro W hW hw
    rw [sdiff_inter_right_comm]
    exact (hU.2 hW hw).diff hV.1
  | sup s _ t _ hs ht => exact hs.union ht

/-- A constructible subset of a quasi-compact space is quasi-compact. -/
theorem isCompact [CompactSpace X] (hs : IsConstructible s) : IsCompact s :=
  hs.isRetrocompact.isCompact

end Topology.IsConstructible
