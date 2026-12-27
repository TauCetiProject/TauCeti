/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Automatic continuity into compact nonarchimedean groups

If every subgroup of finite index of a topological group `H` is open, then every group
homomorphism from `H` into a compact nonarchimedean group `M` (for instance, a profinite group) is
continuous: every neighbourhood of `1` in `M` contains an open subgroup, which has finite index
since `M` is compact (`OpenSubgroup.finiteIndex_toSubgroup`), and its preimage in `H` has finite
index, hence is open.

## Main results

* `MonoidHom.continuous_of_forall_finiteIndex_isOpen`: if every subgroup of finite index of `H` is
  open, every homomorphism from `H` into a compact nonarchimedean group is continuous.

## Provenance

This abstracts the argument of `New.continuous_hom_locField_units` in
`grh/src/Lib/ClassField/Local/ArtinMap.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), which is stated there for the units of a completion
of a number field and abelianizations of profinite groups, and argues through characters. The
proof through open subgroups is new.
-/

public section

/-- **Automatic continuity into a compact nonarchimedean group.** If every subgroup of finite index
of a topological group `H` is open, then every group homomorphism from `H` into a compact
nonarchimedean group `M` is continuous. -/
theorem MonoidHom.continuous_of_forall_finiteIndex_isOpen {H M : Type*} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [Group M] [TopologicalSpace M]
    [NonarchimedeanGroup M] [CompactSpace M]
    (h : ∀ K : Subgroup H, K.FiniteIndex → IsOpen (K : Set H)) (f : H →* M) : Continuous f := by
  refine continuous_of_continuousAt_one f fun W hW ↦ ?_
  rw [map_one] at hW
  -- an open subgroup `U ⊆ W`; its preimage has finite index, so it is open
  obtain ⟨U, hU⟩ := NonarchimedeanGroup.is_nonarchimedean W hW
  exact Filter.mem_map.mpr (Filter.mem_of_superset
    ((h (U.toSubgroup.comap f) inferInstance).mem_nhds (one_mem _)) fun _ hy ↦ hU hy)
