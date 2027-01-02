/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Tactic.Group
import TauCeti.Topology.Algebra.Group.Quotient.RightRel
import TauCeti.Topology.Algebra.GroupAction.SliceChart

/-!
# Open cells of topological groups

Let `P` and `N` be subgroups of a topological group `G` and `w` an element of `G`. The set `P w N`
is an *open cell* if `(p, n) ↦ p * w * n` is a homeomorphism of `P × N` onto an open subset of `G`.
The main example is the cell `P N⁻`, for a parabolic subgroup `P` of a reductive group over a local
field and the unipotent radical `N⁻` of an opposite parabolic subgroup.

## Main results

* `Subgroup.isClosed_mul_of_isOpen_of_isCompact`: if `P K` is open and `K` is compact, then `P K` is
  closed.
* `Subgroup.isOpenEmbedding_mul_of_forall_nhds`: if `P` and `N` meet trivially and there are
  arbitrarily small neighbourhoods of `1` whose elements factor in `P N` with small factors, then
  `P N` is an open cell.
* `Subgroup.isOpenEmbedding_mk_inv_of_isOpenEmbedding_mul`: if `P w N` is an open cell, then
  `n ↦ (w * n)⁻¹ P` is an open embedding of `N` in `G ⧸ P`.
-/

public section

open Filter Set Topology
open scoped Pointwise

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- If `P` is a subgroup and `K` a compact set such that `P K` is open, then `P K` is closed. The
subgroup `P` need not be closed. -/
theorem isClosed_mul_of_isOpen_of_isCompact (P : Subgroup G) {K : Set G} (hK : IsCompact K)
    (ho : IsOpen ((P : Set G) * K)) : IsClosed ((P : Set G) * K) := by
  -- Some neighbourhood `V` of `1` satisfies `K V ⊆ P K`, and then `P K V ⊆ P K`.
  obtain ⟨V, hV, hKV⟩ := compact_open_separated_mul_right hK ho
    fun k hk ↦ ⟨1, P.one_mem, k, hk, one_mul k⟩
  refine isClosed_of_closure_subset fun x hx ↦ ?_
  have hnhds : (fun y : G ↦ y⁻¹ * x) ⁻¹' V ∈ 𝓝 x :=
    (continuous_inv.mul_const x).continuousAt.preimage_mem_nhds (by simpa using hV)
  obtain ⟨_, hy, p, hp, k, hk, rfl⟩ := mem_closure_iff_nhds.1 hx _ hnhds
  obtain ⟨p', hp', k', hk', e⟩ := hKV ⟨k, hk, _, hy, rfl⟩
  refine ⟨p * p', P.mul_mem hp hp', k', hk', ?_⟩
  simp only [mul_assoc] at e ⊢
  rw [e]
  group

/-- **A criterion for an open cell.** Let `P` and `N` be subgroups of a topological group `G` that
meet trivially. If for every neighbourhood `V` of `1` the products of an element of `P ∩ V` and of
an element of `N ∩ V` form a neighbourhood of `1`, then `(p, n) ↦ p * n` is an open embedding of
`P × N` in `G`. -/
theorem isOpenEmbedding_mul_of_forall_nhds {P N : Subgroup G} (hPN : Disjoint P N)
    (h : ∀ V ∈ 𝓝 (1 : G), ((P : Set G) ∩ V) * ((N : Set G) ∩ V) ∈ 𝓝 1) :
    IsOpenEmbedding fun x : P × N ↦ (x.1 : G) * x.2 := by
  refine .of_continuous_injective_isOpenMap (by fun_prop)
    (mul_injective_of_disjoint hPN) (IsOpenMap.of_nhds_le fun ⟨p, n⟩ ↦ ?_)
  intro S hS
  -- Translate the preimage of `S` to a neighbourhood of `(1, 1)`, which contains a box.
  have hS' : ∀ᶠ x : P × N in 𝓝 1, (p * x.1 : G) * (x.2 * n) ∈ S := by
    have hc : Tendsto (fun x : P × N ↦ (p * x.1, x.2 * n)) (𝓝 1) (𝓝 (p, n)) :=
      ((continuous_const_mul p).prodMap (continuous_mul_const n)).tendsto' _ _
        (Prod.ext (mul_one p) (one_mul n))
    exact hc.eventually hS
  obtain ⟨B, hB, C, hC, hBC⟩ := mem_nhds_prod_iff.1 hS'
  obtain ⟨V₁, hV₁, hB'⟩ := (mem_nhds_subtype _ _ _).1 hB
  obtain ⟨V₂, hV₂, hC'⟩ := (mem_nhds_subtype _ _ _).1 hC
  have hpn : Tendsto (fun g : G ↦ (p : G)⁻¹ * g * (n : G)⁻¹) (𝓝 (p * n)) (𝓝 1) :=
    Continuous.tendsto' (by fun_prop) _ _ (by group)
  filter_upwards [hpn (h _ (inter_mem hV₁ hV₂))] with g hg
  obtain ⟨a, ⟨ha, haV⟩, b, ⟨hb, hbV⟩, hab⟩ := hg
  have key : (p * a : G) * (b * n) ∈ S :=
    hBC (show ((⟨a, ha⟩, ⟨b, hb⟩) : P × N) ∈ B ×ˢ C from ⟨hB' haV.1, hC' hbV.2⟩)
  have e : (p * a : G) * (b * n) = g := by
    simp only at hab
    rw [mul_assoc (p : G), ← mul_assoc a, hab]
    group
  rwa [e] at key

/-- If `(p, n) ↦ p * w * n` is an open embedding of `P × N` in `G`, then `n ↦ (w * n)⁻¹ P` is an
open embedding of `N` in `G ⧸ P`. -/
theorem isOpenEmbedding_mk_inv_of_isOpenEmbedding_mul {P N : Subgroup G} {w : G}
    (h : IsOpenEmbedding fun x : P × N ↦ (x.1 : G) * w * x.2) :
    IsOpenEmbedding fun n : N ↦ (((w * n : G)⁻¹ : G) : G ⧸ P) := by
  have he : IsOpenEmbedding fun x : P × N ↦ x.1 • (w * x.2) := by
    simpa only [Subgroup.smul_def, smul_eq_mul, mul_assoc] using h
  -- `n ↦ w * n` is a slice for left multiplication by `P`, whose orbits are the right cosets.
  convert (QuotientGroup.quotientRightRelHomeomorphQuotientLeftRel P).isOpenEmbedding.comp <|
    (TauCeti.MulAction.isOpenEmbedding_quotientMk_slice (σ := fun n : N ↦ w * (n : G)) isOpen_univ
      he.injective.injOn (he.isLocalHomeomorph.isLocalHomeomorphOn.mono (Set.subset_univ _))).comp
        (Homeomorph.Set.univ N).symm.isOpenEmbedding using 1
  exact funext fun n ↦
    (QuotientGroup.quotientRightRelHomeomorphQuotientLeftRel_mk P (w * n : G)).symm

end Subgroup
