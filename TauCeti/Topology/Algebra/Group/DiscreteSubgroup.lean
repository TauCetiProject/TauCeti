/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Discrete subgroups and their traces

The trace `Γ ∩ N` of a discrete subgroup `Γ` on a subgroup `N`, presented as `Γ.subgroupOf N`, is
discrete in `N` (`Subgroup.discreteTopology_subgroupOf`). This is registered as an instance, so that
instance search finds discreteness of `Γ ∩ N` for statements about the action of `Γ ∩ N` on `N`.
The points of a discrete subgroup of a topological group form a locally finite family
(`Subgroup.locallyFinite_singleton`), so a compact set meets only finitely many of them
(`Subgroup.finite_preimage_coe_of_isCompact`), and it contains boundedly many points of each coset
(`Subgroup.exists_forall_encard_smul_mem_le`).
In a σ-compact `T₁` topological group, every discrete subgroup is countable
(`Subgroup.countable_of_discreteTopology`).

Conversely, discreteness of a subgroup `K` of a group with separately continuous multiplication
(for instance a topological group) can be read on an open piece:
if `f : G →* G'` is an open homomorphism, for instance the inclusion of an open subgroup, and the
preimage of `K` under `f` is discrete, then `K` is discrete
(`IsOpenMap.discreteTopology_of_subgroup_comap`). Only a neighbourhood of the identity matters,
and `f` carries one onto a neighbourhood of the identity of `G'`. This passes discreteness of a
subgroup of `PSL(2, ℝ)` to subgroups of `PGL(2, ℝ)` that meet the open image of `PSL(2, ℝ)` in its
image.
-/

public section

open Topology
open scoped Pointwise

namespace Subgroup

/-- Inverting the generator preserves discreteness of the cyclic subgroup. -/
instance instDiscreteTopologyZPowersInv {G : Type*} [Group G] [TopologicalSpace G]
    (q : G) [DiscreteTopology (zpowers q)] : DiscreteTopology (zpowers q⁻¹) := by
  rw [zpowers_inv]
  infer_instance

section Trace

variable {G : Type*} [Group G] [TopologicalSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]

/-- The trace `Γ ∩ N` of a discrete subgroup on a subgroup `N` is discrete in `N`. -/
instance discreteTopology_subgroupOf (N : Subgroup G) : DiscreteTopology (Γ.subgroupOf N) :=
  .preimage_of_continuous_injective (Γ : Set G) continuous_subtypeVal Subtype.val_injective

/-- The points of a discrete subgroup form a locally finite family in the ambient group. -/
theorem locallyFinite_singleton [IsTopologicalGroup G] :
    LocallyFinite fun γ : Γ ↦ ({(γ : G)} : Set G) := by
  have hd : IsDiscrete (Γ : Set G) := isDiscrete_iff_discreteTopology.mpr inferInstance
  obtain ⟨U, hU, -, hsep⟩ := hd.exists_nhds_eq_one_of_image_mulRight_inter_nonempty
  intro x
  have hx : (fun y ↦ x⁻¹ * y) ⁻¹' U ∈ 𝓝 x :=
    (continuous_const_mul x⁻¹).continuousAt.preimage_mem_nhds (by simpa using hU)
  refine ⟨_, hx, Set.Subsingleton.finite ?_⟩
  rintro a ⟨_, rfl, ha⟩ b ⟨_, rfl, hb⟩
  apply Subtype.ext
  exact inv_mul_eq_one.mp (hsep _ (Γ.mul_mem (Γ.inv_mem a.property) b.property)
    ⟨x⁻¹ * b, ⟨x⁻¹ * a, ha, by simp [mul_assoc]⟩, hb⟩)

/-- A discrete subgroup meets every compact set in a finite set. -/
@[to_additive /-- A discrete additive subgroup meets every compact set in a finite set. -/]
theorem finite_preimage_coe_of_isCompact [IsTopologicalGroup G] {K : Set G} (hK : IsCompact K) :
    ((↑) ⁻¹' K : Set Γ).Finite :=
  tendsto_cofinite_cocompact_iff.mp
    (Γ.tendsto_coe_cofinite_of_isDiscrete (isDiscrete_iff_discreteTopology.mpr ‹_›)) K hK

/-- A compact subset of a topological group contains boundedly many points of each right coset of a
discrete subgroup. -/
@[to_additive /-- A compact subset of a topological additive group contains boundedly many points of
each right coset of a discrete subgroup. -/]
theorem exists_forall_encard_smul_mem_le [IsTopologicalGroup G] {K : Set G} (hK : IsCompact K) :
    ∃ N : ℕ, ∀ x : G, {g : Γ | g • x ∈ K}.encard ≤ N := by
  have hfin := Γ.finite_preimage_coe_of_isCompact (hK.mul hK.inv)
  refine ⟨hfin.toFinset.card, fun x ↦ ?_⟩
  rw [← Set.encard_coe_eq_coe_finsetCard, hfin.coe_toFinset]
  rcases Set.eq_empty_or_nonempty {g : Γ | g • x ∈ K} with h | ⟨g₀, hg₀⟩
  · simp [h]
  · refine Set.encard_le_encard_of_injOn (f := (· * g₀⁻¹)) (fun g hg ↦ ?_)
      (mul_left_injective g₀⁻¹).injOn
    refine Set.mem_mul.2 ⟨g • x, hg, (g₀ • x)⁻¹, Set.inv_mem_inv.2 hg₀, ?_⟩
    simp [Subgroup.smul_def, mul_assoc]

/-- A discrete subgroup of a σ-compact `T₁` topological group is countable. -/
@[to_additive /-- A discrete additive subgroup of a σ-compact `T₁` topological additive group is
countable. -/]
theorem countable_of_discreteTopology [IsTopologicalGroup G] [SigmaCompactSpace G] [T1Space G] :
    Countable Γ :=
  have : SigmaCompactSpace Γ := Γ.isClosed_of_discreteTopology.sigmaCompactSpace
  countable_of_Lindelof_of_discrete

end Trace

end Subgroup

namespace IsOpenMap

variable {G G' : Type*} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
  [SeparatelyContinuousMul G']

/-- A subgroup `K` of a group with separately continuous multiplication is discrete as soon as its
preimage under an open group homomorphism `f` is discrete: the image under `f` of a neighbourhood
isolating the identity in the preimage isolates the identity in `K`. -/
theorem discreteTopology_of_subgroup_comap {f : G →* G'} (hf : IsOpenMap f) {K : Subgroup G'}
    [DiscreteTopology (K.comap f)] : DiscreteTopology K := by
  have : SeparatelyContinuousMul K := K.toSubmonoid.separatelyContinuousMul
  have h1 : (K : Set G').restrictPreimage f '' ({1} : Set (K.comap f)) = {1} := by
    refine Set.image_singleton.trans (congrArg _ (Subtype.ext ?_))
    -- `restrictPreimage` is defined on `f ⁻¹' K`, which agrees with `K.comap f` only up to
    -- unfolding, so its value `f 1` at `1` is read off by definition rather than rewritten
    exact map_one f
  exact discreteTopology_of_isOpen_singleton_one
    (h1 ▸ hf.restrictPreimage (K : Set G') _ (isOpen_discrete ({1} : Set (K.comap f))))

end IsOpenMap
