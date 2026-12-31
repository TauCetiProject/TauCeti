/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Extending compact open subgroups

Every compact subgroup of a locally profinite group has arbitrarily small compact open
overgroups. Consequently every compact open level on a subgroup is the trace of an ambient
compact open level. Closedness of the subgroup is needed only in the reverse direction. In any
topological group with a compact open subgroup, every compact subgroup still has some compact open
overgroup.

The construction uses the translation stabilizer from
`TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact`. Thickening a compact subgroup on the
right preserves its action on the left, so that the stabilizer contains the original subgroup.
-/

public section

open Set TauCeti
open scoped Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G]

section IsTopologicalGroup

variable [IsTopologicalGroup G] {K : Subgroup G}

/-- For a compact subgroup `K` and a compact open subgroup `V`, there is a compact open subgroup
which contains `K` and is contained in the product set `K * V`. -/
@[to_additive /-- For a compact additive subgroup `K` and a compact open additive subgroup `V`,
there is a compact open additive subgroup which contains `K` and is contained in the sum
`K + V`. -/]
theorem Subgroup.exists_compactOpenSubgroup_subset_mul (hK : IsCompact (K : Set G))
    (V : CompactOpenSubgroup G) :
    ∃ U : CompactOpenSubgroup G, K ≤ U.toSubgroup ∧ (U : Set G) ⊆ (K : Set G) * (V : Set G) := by
  let C := (K : Set G) * (V : Set G)
  have hc : IsCompact C := hK.mul V.isCompact
  have h1 : (1 : G) ∈ C := ⟨1, K.one_mem, 1, V.one_mem, one_mul _⟩
  let U : OpenSubgroup G := ⟨MulAction.stabilizer G C, hc.isOpen_stabilizer V.isOpen.mul_left⟩
  have hUC : (MulAction.stabilizer G C : Set G) ⊆ C := by
    simpa using MulAction.stabilizer_subset_div_right h1
  refine ⟨⟨U, hc.of_isClosed_subset U.isClosed hUC⟩, fun k hk ↦ ?_, hUC⟩
  apply MulAction.mem_stabilizer_iff.mpr
  dsimp only [C]
  rw [← smul_mul_assoc, smul_coe_set hk]

/-- **Every compact subgroup is contained in a compact open subgroup**, in a topological group
which has a compact open subgroup, for instance a locally profinite group. -/
@[to_additive /-- **Every compact additive subgroup is contained in a compact open additive
subgroup**, in a topological additive group which has a compact open additive subgroup, for
instance a locally profinite one. -/]
theorem Subgroup.exists_compactOpenSubgroup_ge [Nonempty (CompactOpenSubgroup G)]
    (hK : IsCompact (K : Set G)) : ∃ U : CompactOpenSubgroup G, K ≤ U.toSubgroup := by
  obtain ⟨V⟩ := ‹Nonempty (CompactOpenSubgroup G)›
  exact (exists_compactOpenSubgroup_subset_mul hK V).imp fun _ hU ↦ hU.1

end IsTopologicalGroup

variable [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G]

/-- A compact subgroup has a compact open overgroup inside any prescribed open neighbourhood. -/
@[to_additive /-- A compact additive subgroup has a compact open additive overgroup inside any
prescribed open neighbourhood. -/]
theorem Subgroup.exists_compactOpenSubgroup_between (K : Subgroup G) (hK : IsCompact (K : Set G))
    {O : Set G} (hO : IsOpen O) (hKO : (K : Set G) ⊆ O) :
    ∃ V : CompactOpenSubgroup G, K ≤ V.toSubgroup ∧ (V : Set G) ⊆ O := by
  obtain ⟨N, hN, hKN⟩ := compact_open_separated_mul_right hK hO hKO
  obtain ⟨W, -, hW⟩ := CompactOpenSubgroup.nhds_one_hasBasis.mem_iff.mp hN
  obtain ⟨V, hKV, hV⟩ := exists_compactOpenSubgroup_subset_mul hK W
  exact ⟨V, hKV, hV.trans ((mul_subset_mul_left hW).trans hKN)⟩

/-- Along an inducing group homomorphism into a locally profinite group, every compact open
subgroup of the source is the preimage of a compact open subgroup of the target. -/
@[to_additive /-- Along an inducing additive homomorphism into a locally profinite group, every
compact open additive subgroup of the source is the preimage of a compact open additive subgroup
of the target. -/]
theorem Subgroup.exists_compactOpenSubgroup_comap_eq {H : Type*} [Group H] [TopologicalSpace H]
    (U : Subgroup H) (hc : IsCompact (U : Set H)) (ho : IsOpen (U : Set H))
    {f : H →* G} (hf : Topology.IsInducing f) :
    ∃ V : CompactOpenSubgroup G, V.toSubgroup.comap f = U := by
  obtain ⟨O, hO, he⟩ := hf.isOpen_iff.mp ho
  obtain ⟨V, hUV, hVO⟩ := (U.map f).exists_compactOpenSubgroup_between
    (hc.image hf.continuous) hO (image_subset_iff.mpr he.ge)
  exact ⟨V, le_antisymm ((preimage_mono hVO).trans he.le) (Subgroup.map_le_iff_le_comap.mp hUV)⟩
