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
compact open level. Closedness of the subgroup is needed only in the reverse direction.

The construction uses the translation stabilizer from
`TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact`. Thickening a compact subgroup on the
right preserves its action on the left, so that the stabilizer contains the original subgroup.
-/

public section

open Set TauCeti
open scoped Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [WeaklyLocallyCompactSpace G]

/-- A compact subgroup has a compact open overgroup inside any prescribed open neighbourhood. -/
@[to_additive /-- A compact additive subgroup has a compact open additive overgroup inside any
prescribed open neighbourhood. -/]
theorem Subgroup.exists_compactOpenSubgroup_between (K : Subgroup G) (hK : IsCompact (K : Set G))
    {O : Set G} (hO : IsOpen O) (hKO : (K : Set G) ⊆ O) :
    ∃ V : CompactOpenSubgroup G, K ≤ V.toSubgroup ∧ (V : Set G) ⊆ O := by
  obtain ⟨N, hN, hKN⟩ := compact_open_separated_mul_right hK hO hKO
  obtain ⟨W, -, hW⟩ := CompactOpenSubgroup.nhds_one_hasBasis.mem_iff.mp hN
  let C := (K : Set G) * (W : Set G)
  have hc : IsCompact C := hK.mul W.isCompact
  have ho : IsOpen C := W.isOpen.mul_left
  have h1 : (1 : G) ∈ C := ⟨1, K.one_mem, 1, W.one_mem, one_mul _⟩
  let V : OpenSubgroup G := ⟨MulAction.stabilizer G C, hc.isOpen_stabilizer ho⟩
  have hVC : (MulAction.stabilizer G C : Set G) ⊆ C := by
    simpa using MulAction.stabilizer_subset_div_right h1
  refine ⟨⟨V, hc.of_isClosed_subset V.isClosed hVC⟩, ?_,
    hVC.trans ((mul_subset_mul_left hW).trans hKN)⟩
  intro k hk
  apply MulAction.mem_stabilizer_iff.mpr
  dsimp only [C]
  rw [← smul_mul_assoc, smul_coe_set hk]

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
