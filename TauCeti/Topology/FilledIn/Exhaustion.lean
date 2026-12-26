/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FilledIn.Basic
import TauCeti.Topology.Compactness.Compact

/-!
# Filled compact exhaustions

This file constructs filled compact exhaustions. On a locally connected Hausdorff space, given a
compact exhaustion `K` in which some single stage meets every compact connected component of `X`,
filling each stage in the whole space produces another compact exhaustion
(`CompactExhaustion.fillIn`).

The filling `TauCeti.fillIn` itself and its general topological properties live in
`TauCeti/Topology/FilledIn/Basic.lean`: nesting of fillings
(`IsOpen.fillIn_subset_interior_fillIn`), preconnectedness and connectedness of fillings
(`IsPreconnected.fillIn`, `IsConnected.fillIn`) and compactness of the filling of a compact set
(`IsCompact.fillIn_of_forall_isCompact_connectedComponent_inter_nonempty`, `IsCompact.fillIn`).

## Main results

* `CompactExhaustion.fillIn` and `CompactExhaustion.fillIn_apply`: in a locally connected Hausdorff
  space in which some single stage meets every compact connected component, filling every stage of
  a compact exhaustion in the whole space.
-/

public section

open Set Topology

namespace CompactExhaustion

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyConnectedSpace X]

/-- Fill every stage of a compact exhaustion in the whole space, in a locally connected Hausdorff
space `X` in which some stage `K m` meets every compact connected component (`hX`). No local
compactness hypothesis is needed: every point has some stage of the exhaustion `K` as a compact
neighbourhood. The resulting stages are `TauCeti.fillIn univ (K n)`, which are compact by
`IsCompact.fillIn_of_forall_isCompact_connectedComponent_inter_nonempty` (proved at the stage
`max n m`), each lies in the interior of the next by `IsOpen.fillIn_subset_interior_fillIn`, and
they still cover the space. The hypothesis `hX` on compact connected components is the compactness
condition of `IsCompact.fillIn_of_forall_isCompact_connectedComponent_inter_nonempty`. -/
noncomputable def fillIn (K : CompactExhaustion X)
    (hX : ∃ m, ∀ x, IsCompact (connectedComponent x) → (connectedComponent x ∩ K m).Nonempty) :
    CompactExhaustion X where
  toFun n := TauCeti.fillIn univ (K n)
  isCompact' n := by
    obtain ⟨m, hm⟩ := hX
    -- Every point has some stage of `K` as a compact neighbourhood, so `X` is weakly locally
    -- compact and the compactness criterion applies without assuming local compactness of `X`.
    have : WeaklyLocallyCompactSpace X :=
      ⟨fun x ↦ (K.exists_mem_nhds x).elim fun n hn ↦ ⟨K n, K.isCompact n, hn⟩⟩
    -- It suffices to prove compactness at the stage `max n m`, where the component condition holds.
    have hcpt : IsCompact (TauCeti.fillIn univ (K (max n m))) :=
      (K.isCompact (max n m)).fillIn_of_forall_isCompact_connectedComponent_inter_nonempty
        (isOpen_univ.sdiff (K.isCompact (max n m)).isClosed) fun x _ hx => by
          obtain ⟨z, hz, hzK⟩ := hm x hx
          exact ⟨z, hz, K.subset (le_max_right n m) hzK⟩
    -- `fillIn univ (K n)` is closed and lies in the compact filled stage at `max n m`.
    have hclosed : IsClosed (TauCeti.fillIn univ (K n)) :=
      (K.isCompact n).isClosed.fillIn (isOpen_univ.sdiff (K.isCompact n).isClosed)
    exact hcpt.of_isClosed_subset hclosed
      ((TauCeti.fillIn univ).monotone (K.subset (le_max_left n m)))
  subset_interior_succ' n :=
    (isOpen_univ.sdiff (K.isCompact n).isClosed).fillIn_subset_interior_fillIn
      (K.subset_interior_succ n)
  iUnion_eq' := by
    refine subset_antisymm (subset_univ _) ?_
    calc univ = ⋃ n, K n := K.iUnion_eq.symm
      _ ⊆ ⋃ n, TauCeti.fillIn univ (K n) :=
        iUnion_mono fun n => (TauCeti.fillIn univ).le_closure (K n)

/-- The `n`-th stage of `K.fillIn hX` is `TauCeti.fillIn univ (K n)`. -/
@[simp]
theorem fillIn_apply (K : CompactExhaustion X)
    (hX : ∃ m, ∀ x, IsCompact (connectedComponent x) → (connectedComponent x ∩ K m).Nonempty)
    (n : ℕ) :
    K.fillIn hX n = TauCeti.fillIn univ (K n) := by
  rw [← CompactExhaustion.toFun_eq_coe (K := K.fillIn hX)]
  rfl

end CompactExhaustion
