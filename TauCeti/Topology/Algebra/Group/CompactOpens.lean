/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Sets.Compacts
public import TauCeti.Topology.ContinuousMap.CocompactMap
public import TauCeti.Topology.Sets.CompactOpens
import TauCeti.GroupTheory.Coset.Card
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact

/-!
# Translates of compact open sets and compact open subgroups

For a group `G` acting on a topological space `α` by homeomorphisms (`ContinuousConstSMul G α`),
the translate `g • K` of a compact open set `K` is again compact open. This file records the
resulting pointwise action of `G` on `TopologicalSpace.CompactOpens α`, scoped to `Pointwise` like
Mathlib's pointwise actions on sets and subgroups, and the compact open set underlying a compact
open subgroup. Together they describe the left cosets `g • U` of a compact open subgroup `U` as
compact open sets, which is how finitely additive invariant volumes on the compact open subsets of a
locally profinite group are computed.

## Main definitions

* `TopologicalSpace.CompactOpens.subgroupInvTransporter`: for a closed subgroup `H`, the compact
  open set of the `h ∈ H` with `h⁻¹ x ∈ S`.
* `TopologicalSpace.CompactOpens.pointwiseMulAction`: the action `g • K` of `G` on compact open
  sets, an instance in the `Pointwise` scope.
* `OpenSubgroup.toCompactOpens`: a compact open subgroup as a compact open set.

## Main results

* `TopologicalSpace.CompactOpens.smulCommClass`: commuting actions on `α` commute on its compact
  open sets.
* `TopologicalSpace.CompactOpens.swap_smul`: exchanging the factors of a translate `x • K` of a
  compact open set in a product group, `(x • K).swap = x.swap • K.swap`.
* `TopologicalSpace.CompactOpens.exists_openSubgroup_le_forall_mul_mem`: a compact open set is a
  union of left cosets of an open subgroup contained in a given open subgroup.
* `TopologicalSpace.CompactOpens.exists_isCompact_openSubgroup_forall_mul_mem`: a nonempty compact
  open set is a union of left cosets of a compact open subgroup.
* `OpenSubgroup.forall_mul_mem_toCompactOpens`: a compact open subgroup `U` is a union of left
  cosets of each open subgroup `W ≤ U`.
* `OpenSubgroup.op_smul_toCompactOpens`, `OpenSubgroup.smul_toCompactOpens`: a compact open subgroup
  is stable under right and left translation by its elements.
* `OpenSubgroup.mem_out_smul_toCompactOpens_iff`,
  `OpenSubgroup.pairwiseDisjoint_out_smul_toCompactOpens`: the translates of `U` by coset
  representatives are the cosets, pairwise disjoint.
* `OpenSubgroup.ncard_image_mk_toCompactOpens`: a compact open subgroup `U` meets `[U : W ⊓ U]`
  left cosets of a subgroup `W`.
-/

public section

open Set
open scoped Pointwise

namespace TopologicalSpace.CompactOpens

variable {G α : Type*} [Group G] [MulAction G α] [TopologicalSpace α] [ContinuousConstSMul G α]

/-- The pointwise action of a group on the compact open subsets of a space on which it acts by
homeomorphisms: `g • K` is the translate of `K` by `g`. This is available in the `Pointwise`
scope. -/
@[instance_reducible, expose]
protected def pointwiseMulAction : MulAction G (CompactOpens α) where
  smul g K := ⟨⟨g • (K : Set α), K.isCompact.smul g⟩, K.isOpen.smul g⟩
  one_smul K := CompactOpens.ext (one_smul G (K : Set α))
  mul_smul g h K := CompactOpens.ext (mul_smul g h (K : Set α))

scoped[Pointwise] attribute [instance] TopologicalSpace.CompactOpens.pointwiseMulAction

@[simp, norm_cast]
theorem coe_smul (g : G) (K : CompactOpens α) :
    ((g • K : CompactOpens α) : Set α) = g • (K : Set α) :=
  (rfl)

theorem mem_smul_iff_inv_smul_mem {g : G} {K : CompactOpens α} {x : α} : x ∈ g • K ↔ g⁻¹ • x ∈ K :=
  Set.mem_smul_set_iff_inv_smul_mem

@[simp]
theorem smul_bot (g : G) : g • (⊥ : CompactOpens α) = ⊥ :=
  CompactOpens.ext Set.smul_set_empty

@[simp]
theorem smul_sup (g : G) (K L : CompactOpens α) : g • (K ⊔ L) = g • K ⊔ g • L :=
  CompactOpens.ext Set.smul_set_union

/-- Commuting actions on a space give commuting actions on its compact open sets, for instance the
left and right translations of a group on itself. -/
instance smulCommClass {H : Type*} [Group H] [MulAction H α] [ContinuousConstSMul H α]
    [SMulCommClass G H α] : SMulCommClass G H (CompactOpens α) where
  smul_comm g h K := CompactOpens.ext (smul_comm g h (K : Set α))

/-- Exchanging the factors of a translate of a compact open set in a product of groups:
`(x • K).swap = x.swap • K.swap`. -/
@[simp]
theorem swap_smul {G H : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G] [Group H]
    [TopologicalSpace H] [ContinuousMul H] (x : G × H) (K : CompactOpens (G × H)) :
    (x • K).swap = x.swap • K.swap :=
  CompactOpens.ext (Set.ext fun y ↦ by
    simp only [coe_swap, coe_smul, Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem,
      smul_eq_mul, Prod.swap_mul, Prod.swap_inv, Prod.swap_swap])

/-- In a topological group, every compact open set `K` is a union of left cosets of some open
subgroup contained in a given open subgroup `U₀`, namely of the intersection of `U₀` with the right
translation stabilizer of `K`. -/
theorem exists_openSubgroup_le_forall_mul_mem {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K : CompactOpens G) (U₀ : OpenSubgroup G) :
    ∃ W : OpenSubgroup G, W ≤ U₀ ∧ ∀ k ∈ K, ∀ w ∈ W, k * w ∈ K := by
  -- The right translation stabilizer of `K` is the left translation stabilizer of `K⁻¹`.
  let S : OpenSubgroup G :=
    ⟨MulAction.stabilizer G (K : Set G)⁻¹, K.isCompact.inv.isOpen_stabilizer K.isOpen.inv⟩
  refine ⟨U₀ ⊓ S, inf_le_left, fun k hk w hw ↦ ?_⟩
  have hw' : w⁻¹ ∈ MulAction.stabilizer G (K : Set G)⁻¹ := inv_mem (Subgroup.mem_inf.1 hw).2
  have : w⁻¹ * k⁻¹ ∈ (K : Set G)⁻¹ := by
    rw [← MulAction.mem_stabilizer_iff.1 hw']
    exact Set.smul_mem_smul_set (by simpa using hk)
  simpa [mul_inv_rev] using this

/-- In a topological group, every nonempty compact open set `K` is a union of left cosets of some
compact open subgroup. -/
theorem exists_isCompact_openSubgroup_forall_mul_mem {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {K : CompactOpens G} (hK : (K : Set G).Nonempty) :
    ∃ W : OpenSubgroup G, IsCompact (W : Set G) ∧ ∀ k ∈ K, ∀ w ∈ W, k * w ∈ K := by
  obtain ⟨W, -, hW⟩ := K.exists_openSubgroup_le_forall_mul_mem ⊤
  obtain ⟨k, hk⟩ := hK
  -- `W` is a closed subset of the compact set `k⁻¹ • K`
  refine ⟨W, (K.isCompact.smul k⁻¹).of_isClosed_subset W.isClosed fun w hw ↦ ?_, hW⟩
  simpa [Set.mem_smul_set_iff_inv_smul_mem] using hW k hk w hw

end TopologicalSpace.CompactOpens

namespace OpenSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A compact open subgroup, as a compact open subset. -/
def toCompactOpens (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) :
    TopologicalSpace.CompactOpens G :=
  ⟨⟨U, hU⟩, U.isOpen⟩

@[simp]
theorem coe_toCompactOpens (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) :
    (U.toCompactOpens hU : Set G) = U :=
  (rfl)

@[simp]
theorem mem_toCompactOpens {U : OpenSubgroup G} {hU : IsCompact (U : Set G)} {g : G} :
    g ∈ U.toCompactOpens hU ↔ g ∈ U :=
  Iff.rfl

/-- A compact open subgroup is stable under right translation by its elements. -/
@[simp]
theorem op_smul_toCompactOpens [ContinuousConstSMul Gᵐᵒᵖ G] {U : OpenSubgroup G}
    (hU : IsCompact (U : Set G)) {u : G} (hu : u ∈ U) :
    MulOpposite.op u • U.toCompactOpens hU = U.toCompactOpens hU :=
  TopologicalSpace.CompactOpens.ext <| by simpa using op_smul_coe_set (s := U) hu

/-- A compact open subgroup is stable under left translation by its elements. -/
@[simp]
theorem smul_toCompactOpens [ContinuousConstSMul G G] {U : OpenSubgroup G}
    (hU : IsCompact (U : Set G)) {u : G} (hu : u ∈ U) :
    u • U.toCompactOpens hU = U.toCompactOpens hU :=
  TopologicalSpace.CompactOpens.ext <| by simpa using smul_coe_set (s := U) hu

/-- A compact open subgroup `U` is a union of left cosets of each open subgroup `W ≤ U`. -/
theorem forall_mul_mem_toCompactOpens {U W : OpenSubgroup G} (hU : IsCompact (U : Set G))
    (h : W ≤ U) : ∀ k ∈ U.toCompactOpens hU, ∀ w ∈ W, k * w ∈ U.toCompactOpens hU :=
  fun _ hk _ hw ↦ mem_toCompactOpens.2 (U.mul_mem (mem_toCompactOpens.1 hk) (h hw))

/-- A compact open subgroup `U` meets exactly `[U : W ⊓ U]` left cosets of a subgroup `W`. -/
theorem ncard_image_mk_toCompactOpens {U : OpenSubgroup G} (hU : IsCompact (U : Set G))
    (W : Subgroup G) :
    (((↑) : G → G ⧸ W) '' (U.toCompactOpens hU)).ncard = W.relIndex U :=
  W.ncard_image_mk_eq_relIndex U

/-- A point lies in the translate `q.out • U` of a compact open subgroup `U` exactly when it lies in
the left coset `q`. -/
theorem mem_out_smul_toCompactOpens_iff [ContinuousConstSMul G G] (U : OpenSubgroup G)
    (hU : IsCompact (U : Set G)) (q : G ⧸ (U : Subgroup G)) (x : G) :
    x ∈ q.out • U.toCompactOpens hU ↔ (x : G ⧸ (U : Subgroup G)) = q :=
  calc x ∈ q.out • U.toCompactOpens hU ↔ q.out⁻¹ * x ∈ (U : Subgroup G) := by
        rw [TopologicalSpace.CompactOpens.mem_smul_iff_inv_smul_mem, mem_toCompactOpens,
          smul_eq_mul, ← mem_toSubgroup]
    _ ↔ (q.out : G ⧸ (U : Subgroup G)) = x := QuotientGroup.eq.symm
    _ ↔ (x : G ⧸ (U : Subgroup G)) = q := by rw [QuotientGroup.out_eq', eq_comm]

/-- The translates `q.out • U` of a compact open subgroup `U` by representatives of distinct left
cosets are pairwise disjoint. -/
theorem pairwiseDisjoint_out_smul_toCompactOpens [ContinuousConstSMul G G] (U : OpenSubgroup G)
    (hU : IsCompact (U : Set G)) (s : Set (G ⧸ (U : Subgroup G))) :
    s.PairwiseDisjoint fun q ↦
      ((q.out • U.toCompactOpens hU : TopologicalSpace.CompactOpens G) : Set G) :=
  fun q _ q' _ hqq' ↦ Set.disjoint_left.2 fun x hx hx' ↦
    hqq' (((U.mem_out_smul_toCompactOpens_iff hU q x).1 hx).symm.trans
      ((U.mem_out_smul_toCompactOpens_iff hU q' x).1 hx'))

end OpenSubgroup

namespace TopologicalSpace.CompactOpens

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {H : Subgroup G} (hH : IsClosed (H : Set G))

/-- The compact open set of the `h ∈ H` with `h⁻¹ x ∈ S`, for a closed subgroup `H`. -/
def subgroupInvTransporter (S : CompactOpens G) (x : G) : CompactOpens H :=
  comap ((H.mulRightCocompactMap hH x).comp (Homeomorph.inv H).toCocompactMap) S

@[simp]
theorem mem_subgroupInvTransporter {S : CompactOpens G} {x : G} {h : H} :
    h ∈ subgroupInvTransporter hH S x ↔ (h : G)⁻¹ * x ∈ S := by
  rw [subgroupInvTransporter, mem_comap]
  simp

/-- Left translation of the point `x` by `h ∈ H` translates the set of the `y ∈ H` with `y⁻¹ x ∈ S`
by `h`. -/
@[simp]
theorem subgroupInvTransporter_mul_left (S : CompactOpens G) (h : H) (x : G) :
    subgroupInvTransporter hH S (h * x) = h • subgroupInvTransporter hH S x :=
  CompactOpens.ext <| Set.ext fun y ↦ by
    simp only [SetLike.mem_coe, mem_smul_iff_inv_smul_mem, smul_eq_mul, mem_subgroupInvTransporter,
      Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv, mul_assoc]

/-- Right translation of the point by `y` amounts to right translation of the set by `y⁻¹`. -/
theorem subgroupInvTransporter_mul_right (S : CompactOpens G) (x y : G) :
    subgroupInvTransporter hH S (x * y) = subgroupInvTransporter hH (MulOpposite.op y⁻¹ • S) x :=
  CompactOpens.ext <| Set.ext fun h ↦ by
    simp only [SetLike.mem_coe, mem_subgroupInvTransporter, mem_smul_iff_inv_smul_mem,
      ← MulOpposite.op_inv, inv_inv, op_smul_eq_mul, mul_assoc]

/-- For a compact open subgroup `K`, the `h ∈ H` with `h⁻¹ g ∈ g K` form the trace
`H ∩ g K g⁻¹`. -/
theorem mem_subgroupInvTransporter_smul_toCompactOpens {K : OpenSubgroup G}
    (hK : IsCompact (K : Set G)) {g : G} {h : H} :
    h ∈ subgroupInvTransporter hH (g • K.toCompactOpens hK) g ↔ g⁻¹ * h * g ∈ K := by
  rw [mem_subgroupInvTransporter, mem_smul_iff_inv_smul_mem, OpenSubgroup.mem_toCompactOpens,
    smul_eq_mul, ← inv_mem_iff]
  simp [mul_assoc]

end TopologicalSpace.CompactOpens
