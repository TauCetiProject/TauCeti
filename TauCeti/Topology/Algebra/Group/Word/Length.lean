/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Pointwise
import TauCeti.Algebra.Group.Submonoid.Pointwise
import TauCeti.Topology.Algebra.Group.Connected

/-!
# Products of a neighborhood in a connected group

The powers of any identity neighborhood cover the group.
Their interiors form an increasing cover, so a compact set admits a
uniform bound on the word length. The proof uses
`Submonoid.eq_top_of_mem_nhds_one`. The neighborhood need not be symmetric.
-/

public section

open Filter Set
open scoped Pointwise Topology

namespace Set

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [PreconnectedSpace H] {B K : Set H}

/-- The powers of an identity neighborhood cover a connected group. -/
theorem iUnion_pow_eq_univ_of_mem_nhds_one (B : Set H) (hb : B ∈ 𝓝 1) :
    (⋃ n : ℕ, B ^ n) = univ := by
  have he : Submonoid.closure B = ⊤ :=
    Submonoid.eq_top_of_mem_nhds_one (mem_of_superset hb Submonoid.subset_closure)
  rw [← Submonoid.coe_closure_eq_iUnion_pow B, he, Submonoid.coe_top]

/-- Every compact set has bounded word length. -/
theorem _root_.IsCompact.exists_subset_interior_pow_of_mem_nhds_one (hk : IsCompact K)
    (hb : B ∈ 𝓝 1) :
    ∃ n : ℕ, 0 < n ∧ K ⊆ interior (B ^ n) := by
  have hmono : Monotone fun n : ℕ ↦ interior (B ^ n) :=
    fun _ _ h ↦ interior_mono (pow_subset_pow_right (mem_of_mem_nhds hb) h)
  have hall : K ⊆ ⋃ n : ℕ, interior (B ^ n) := by
    intro x _
    have he := B.iUnion_pow_eq_univ_of_mem_nhds_one hb
    obtain ⟨n, hn⟩ := mem_iUnion.mp (he.symm ▸ mem_univ x)
    refine mem_iUnion.mpr ⟨n + 1, ?_⟩
    rw [pow_succ]
    exact subset_interior_mul_right
      (Set.subset_mul_left _ (mem_interior_iff_mem_nhds.mpr hb) hn)
  obtain ⟨n, hn⟩ := hk.elim_directed_cover _ (fun _ ↦ isOpen_interior) hall hmono.directed_le
  exact ⟨n + 1, Nat.succ_pos _, hn.trans (hmono n.le_succ)⟩

end Set
