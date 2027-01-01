/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Topology.Algebra.ConstMulAction.Support
import TauCeti.Topology.DiscreteSubset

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

The image of a discrete subgroup under a homomorphism need not be discrete: a line of irrational
slope in `ℝ²` projects `ℤ²` onto a dense subgroup of `ℝ`. It is discrete when the source is
Hausdorff and the homomorphism is a closed map
(`IsClosedMap.discreteTopology_subgroup_map`), for instance when it is proper, such as the
projection modulo a compact normal subgroup.

If a continuous homomorphism `f` to a Hausdorff group maps `Γ` into a discrete subgroup, then
`ker f · Γ` is a closed subgroup (`MonoidHom.isClosed_ker_sup`), in which `ker f` is open
(`MonoidHom.isOpen_ker_subgroupOf_ker_sup`).

Conjugating a discrete subgroup gives a discrete subgroup. So if `U` is a subset of `G` such that,
for every discrete subgroup `Δ`, the elements of `Δ` in `U` generate a nilpotent group (for instance
a Zassenhaus neighbourhood of `1`), then every conjugate `h U h⁻¹` has the same property
(`Subgroup.isNilpotent_closure_inter_image_conj`).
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
  have := Γ.properlyDiscontinuousSMul_of_tendsto_cofinite
    (Γ.tendsto_coe_cofinite_of_isDiscrete (isDiscrete_iff_discreteTopology.mpr ‹_›))
  exact MulAction.exists_forall_encard_smul_mem_le hK

/-- A discrete subgroup of a σ-compact `T₁` topological group is countable. -/
@[to_additive /-- A discrete additive subgroup of a σ-compact `T₁` topological additive group is
countable. -/]
theorem countable_of_discreteTopology [IsTopologicalGroup G] [SigmaCompactSpace G] [T1Space G] :
    Countable Γ :=
  have : SigmaCompactSpace Γ := Γ.isClosed_of_discreteTopology.sigmaCompactSpace
  countable_of_Lindelof_of_discrete

end Trace

section Conj

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- The property of a Zassenhaus neighbourhood passes to its conjugates: if the elements of
every discrete subgroup lying in `U` generate a nilpotent group, so do those lying in `h U h⁻¹`. -/
theorem isNilpotent_closure_inter_image_conj {U : Set G}
    (hZ : ∀ Δ : Subgroup G, DiscreteTopology Δ →
      Group.IsNilpotent (Subgroup.closure ((Δ : Set G) ∩ U)))
    (h : G) (Δ : Subgroup G) [DiscreteTopology Δ] :
    Group.IsNilpotent (Subgroup.closure ((Δ : Set G) ∩ MulAut.conj h '' U)) := by
  set c := MulAut.conj h
  -- The conjugate `h⁻¹ Δ h` is discrete, and conjugation by `h` maps its part in `U` onto the
  -- part of `Δ` in `h U h⁻¹`.
  set Δ' := Δ.comap c.toMonoidHom
  have hc : Continuous c :=
    (IsTopologicalGroup.continuous_conj h).congr fun g ↦ (MulAut.conj_apply h g).symm
  have hΔ' : DiscreteTopology Δ' :=
    DiscreteTopology.preimage_of_continuous_injective (Δ : Set G) hc c.injective
  have := hZ Δ' hΔ'
  have e : Subgroup.closure ((Δ : Set G) ∩ c '' U) =
      (Subgroup.closure ((Δ' : Set G) ∩ U)).map c.toMonoidHom := by
    rw [MonoidHom.map_closure, Subgroup.coe_comap]
    exact congrArg Subgroup.closure (Set.image_preimage_inter _ _ _).symm
  rw [e]
  exact Group.nilpotent_of_surjective _ (c.toMonoidHom.subgroupMap_surjective _)

end Conj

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

/-- A homomorphism from a Hausdorff topological group that is a closed map carries discrete
subgroups to discrete subgroups. -/
theorem IsClosedMap.discreteTopology_subgroup_map {G G' : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [Group G'] [TopologicalSpace G'] {f : G →* G'}
    (hf : IsClosedMap f) {Γ : Subgroup G} [DiscreteTopology Γ] : DiscreteTopology (Γ.map f) :=
  SetLike.isDiscrete_iff_discreteTopology.1 <|
    (SetLike.isDiscrete_iff_discreteTopology.2 ‹_›).image_of_isClosedMap
      Γ.isClosed_of_discreteTopology hf

section KerSup

variable {G G' : Type*} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
  {f : G →* G'} {Γ : Subgroup G} {Γ' : Subgroup G'} [DiscreteTopology Γ']

/-- If a continuous homomorphism `f` to a `T₁` topological group maps the subgroup `Γ` into a
discrete subgroup, then the subgroup `ker f · Γ` is closed. -/
theorem MonoidHom.isClosed_ker_sup [IsTopologicalGroup G'] [T1Space G'] (hf : Continuous f)
    (hΓ : Γ.map f ≤ Γ') : IsClosed ((f.ker ⊔ Γ : Subgroup G) : Set G) := by
  have : DiscreteTopology (Γ.map f) := .of_subset ‹DiscreteTopology Γ'› hΓ
  rw [sup_comm, ← Subgroup.comap_map_eq]
  exact (Γ.map f).isClosed_of_discreteTopology.preimage hf

/-- If a continuous homomorphism `f` maps the subgroup `Γ` into a discrete subgroup, then `ker f` is
open in `ker f · Γ`. -/
theorem MonoidHom.isOpen_ker_subgroupOf_ker_sup (hf : Continuous f) (hΓ : Γ.map f ≤ Γ') :
    IsOpen (f.ker.subgroupOf (f.ker ⊔ Γ) : Set ↥(f.ker ⊔ Γ)) := by
  have hS (x : ↥(f.ker ⊔ Γ)) : f x ∈ Γ' := by
    refine hΓ (Subgroup.mem_comap.1 ?_)
    rw [Subgroup.comap_map_eq, sup_comm]
    exact x.property
  convert (isOpen_discrete {(1 : Γ')}).preimage
    (by fun_prop : Continuous fun x : ↥(f.ker ⊔ Γ) ↦ (⟨f x, hS x⟩ : Γ'))
  ext x
  simp [Subgroup.mem_subgroupOf]

end KerSup
