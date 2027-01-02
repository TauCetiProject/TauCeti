/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Principal.MilnorJoin.Homotopy
public import Mathlib.Topology.Homotopy.Contractible

/-!
# Contractibility of the strong-coordinate Milnor join

`TauCeti.MilnorTotalSpace.contractionToVertex` contracts the strong-coordinate join to the
zeroth vertex at any chosen label. Thus for any nonempty label space, the join is contractible.
For group labels this supplies contractibility of the total space of Milnor's universal bundle
(*Construction of universal bundles, II*, §§2–3).

The contraction first moves the coordinate at each index `i` to `i + 1`
(`TauCeti.MilnorTotalSpace.reindexHomotopy`) and then follows the segments to the vertex
(`TauCeti.MilnorTotalSpace.lineHomotopy`).
-/

public section

noncomputable section

namespace TauCeti.MilnorTotalSpace

variable {G : Type*} [TopologicalSpace G]

/-- After moving each coordinate from `i` to `i + 1`, a point of the join has weight zero at the
index `0` of the vertex labelled `a`. So its labels agree with those of the vertex at every index at
which both have positive weight. -/
theorem label_reindex_succ_eq_label_vertex (a : G) (p : MilnorTotalSpace G) (i : ℕ)
    (hp : reindex ⟨Nat.succ, Nat.succ_injective⟩ p ∈ coordSet G i)
    (hv : ContinuousMap.const (MilnorTotalSpace G) (vertex 0 a) p ∈ coordSet G i) :
    label i (reindex ⟨Nat.succ, Nat.succ_injective⟩ p) =
      label i (ContinuousMap.const (MilnorTotalSpace G) (vertex 0 a) p) := by
  obtain rfl : i = 0 := by
    by_contra h
    simp [h] at hv
  simp [weight_reindex_of_notMem_range] at hp

/-- The strong-coordinate Milnor join contracts to the zeroth vertex labelled by any
specified point `a`. Use `ContinuousMap.Homotopy.apply_zero` and
`ContinuousMap.Homotopy.apply_one` for its endpoint equations. -/
def contractionToVertex (a : G) :
    (ContinuousMap.id (MilnorTotalSpace G)).Homotopy
      (ContinuousMap.const _ (vertex 0 a)) :=
  (reindexHomotopy ⟨Nat.succ, Nat.succ_injective⟩ Nat.le_succ).trans
    (lineHomotopy _ _ (label_reindex_succ_eq_label_vertex a))

/-- The contraction `TauCeti.MilnorTotalSpace.contractionToVertex` first moves the coordinate at
each index `i` to `i + 1`, and then follows the segments to the vertex. -/
theorem contractionToVertex_def (a : G) :
    contractionToVertex a =
      (reindexHomotopy ⟨Nat.succ, Nat.succ_injective⟩ Nat.le_succ).trans
        (lineHomotopy _ _ (label_reindex_succ_eq_label_vertex a)) :=
  (rfl)

/-- The strong-coordinate Milnor join of any nonempty space is contractible. -/
instance instContractibleSpace [Nonempty G] : ContractibleSpace (MilnorTotalSpace G) :=
  (contractible_iff_id_nullhomotopic _).mpr
    ⟨vertex 0 (Classical.choice ‹Nonempty G›), ⟨contractionToVertex _⟩⟩

end TauCeti.MilnorTotalSpace
