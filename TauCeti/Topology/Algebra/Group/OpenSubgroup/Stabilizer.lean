/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Pointwise.Stabilizer
public import TauCeti.Topology.Algebra.Group.Quotient.Basic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Cosets
import TauCeti.Topology.LocallyConstant.Compact

/-!
# Subsets of a group with open translation stabilizer

Let `G` be a group with a topology for which the multiplication is separately continuous. The left
translation stabilizer of a subset `S` of `G` is the subgroup of all `g` with `g S = S`. It is open
exactly when `S` is a union of right cosets of some open subgroup. An example is the support of a
function on `G` that is invariant under left translation by an open subgroup, such as a matrix
coefficient of a smooth linear form. This file proves properties of such sets for which one
otherwise needs a topological group, or a separation axiom. The inversion of `G` need not be
continuous.

Conversely, a compact open set has open stabilizer if the multiplication is jointly continuous and
the inversion is continuous (`IsCompact.isOpen_stabilizer`).

## Main results

* `OpenSubgroup.isOpen_stabilizer_support_of_forall_mul_eq`: the support of a function that is
  invariant under left multiplication by an open subgroup has open stabilizer.
* `IsClopen.of_isOpen_stabilizer`: a set with open stabilizer is clopen.
* `IsCompact.inv_of_isOpen_stabilizer`: the inverse of a compact set with open stabilizer is
  compact.
* `QuotientGroup.isClopen_image_mk_of_isOpen_stabilizer`: the image of a set with open stabilizer in
  the coset space of any subgroup is clopen. The special cases of an open subgroup and of the
  inverse of a coset of one are `OpenSubgroup.isClopen_image_mk` and
  `QuotientGroup.isClopen_image_mk_inv_mul_openSubgroup`.
* `QuotientGroup.isCompact_image_mk_of_isOpen_stabilizer_of_subset_mul`: if a set with open
  stabilizer is contained in `C * N` for a compact set `C` and a subgroup `N`, then its image in
  `G ⧸ N` is compact.
* `QuotientGroup.isOpen_stabilizer_image_mk`: the image of a set with open stabilizer in the
  quotient by a normal subgroup has open stabilizer.

All results have additive versions.
-/

public section

open Function Set
open scoped Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] {S : Set G}

/-- If a function on `G` is invariant under left multiplication by an open subgroup, then the left
translation stabilizer of its support is open. -/
@[to_additive OpenAddSubgroup.isOpen_addStabilizer_support_of_forall_add_eq /-- If a function on `G`
is invariant under left addition by an open additive subgroup, then the left translation stabilizer
of its support is open. -/]
theorem OpenSubgroup.isOpen_stabilizer_support_of_forall_mul_eq (K : OpenSubgroup G) {M : Type*}
    [Zero M] {f : G → M} (hf : ∀ u ∈ K, ∀ g, f (u * g) = f g) :
    IsOpen (MulAction.stabilizer G (support f) : Set G) := by
  refine Subgroup.isOpen_mono (H₁ := K.toSubgroup) (fun u hu ↦ ?_) K.isOpen
  exact MulAction.mem_stabilizer_set.2 fun g ↦ by
    rw [mem_support, mem_support, smul_eq_mul, hf u hu]

/-- A set whose left translation stabilizer is open is clopen. -/
@[to_additive IsClopen.of_isOpen_addStabilizer /-- A set whose left translation stabilizer is open
is clopen. -/]
theorem IsClopen.of_isOpen_stabilizer (h : IsOpen (MulAction.stabilizer G S : Set G)) :
    IsClopen S := by
  have hS : IsLocallyConstant (· ∈ S) :=
    OpenSubgroup.isLocallyConstant_of_forall_mul_eq ⟨_, h⟩ fun _ hu g ↦
      propext (MulAction.mem_stabilizer_set.1 hu g)
  simpa using hS.isClopen_fiber True

/-- A compact set whose left translation stabilizer is open has compact inverse, even if the
inversion is not continuous. -/
@[to_additive IsCompact.neg_of_isOpen_addStabilizer /-- A compact set whose left translation
stabilizer is open has compact negation, even if the negation map is not continuous. -/]
theorem IsCompact.inv_of_isOpen_stabilizer (hS : IsCompact S)
    (h : IsOpen (MulAction.stabilizer G S : Set G)) : IsCompact S⁻¹ := by
  let K : OpenSubgroup G := ⟨_, h⟩
  -- For `x ∈ S` the coset `K x` is a closed subset of `S`, so `K` is compact.
  have hK (x) (hx : x ∈ S) : IsCompact (K : Set G) := by
    refine (Homeomorph.mulRight x).isCompact_image.1 <| hS.of_isClosed_subset
      ((Homeomorph.mulRight x).isClosed_image.2 K.isClosed) (image_subset_iff.2 fun k hk ↦ ?_)
    exact (MulAction.mem_stabilizer_set.1 hk x).2 hx
  -- `S⁻¹` is a union of left cosets `x⁻¹ K` with `x ∈ S`. They are finitely many, since `S` is
  -- compact and `x ↦ x⁻¹ K` is locally constant.
  have hc := (K.isLocallyConstant_mk_inv.finite_image_of_isCompact hS).isCompact_biUnion
    (f := fun y ↦ (QuotientGroup.mk : G → G ⧸ K.toSubgroup) ⁻¹' {y}) <| forall_mem_image.2
      fun x hx ↦ by
        rw [← image_singleton, QuotientGroup.preimage_image_mk_eq_mul, singleton_mul]
        exact (hK x hx).smul x⁻¹
  rwa [biUnion_preimage_singleton, ← image_image, image_inv_eq_inv,
    QuotientGroup.preimage_image_mk_eq_mul, ← inv_coe_set, ← mul_inv_rev,
    MulAction.stabilizer_mul_self] at hc

/-- If the left translation stabilizer of a subset of `G` is open, then the image of the subset in
the coset space `G ⧸ N` is clopen, for every subgroup `N`. -/
@[to_additive QuotientAddGroup.isClopen_image_mk_of_isOpen_addStabilizer /-- If the left translation
stabilizer of a subset of `G` is open, then the image of the subset in the coset space `G ⧸ N` is
clopen, for every additive subgroup `N`. -/]
theorem QuotientGroup.isClopen_image_mk_of_isOpen_stabilizer (N : Subgroup G)
    (h : IsOpen (MulAction.stabilizer G S : Set G)) : IsClopen ((mk : G → G ⧸ N) '' S) := by
  -- The preimage `S * N` of the image is stable under the stabilizer of `S`.
  rw [← (isQuotientMap_mk N).isClopen_preimage, preimage_image_mk_eq_mul]
  refine .of_isOpen_stabilizer (Subgroup.isOpen_mono (fun g hg ↦ ?_) h)
  rw [MulAction.mem_stabilizer_iff, ← smul_mul_assoc, MulAction.mem_stabilizer_iff.1 hg]

/-- Let `S` be a subset of `G` with open left translation stabilizer. If `S` is contained in `C * N`
for a compact set `C` and a subgroup `N`, then the image of `S` in `G ⧸ N` is compact. -/
@[to_additive QuotientAddGroup.isCompact_image_mk_of_isOpen_addStabilizer_of_subset_add /-- Let `S`
be a subset of `G` with open left translation stabilizer. If `S` is contained in `C + N` for a
compact set `C` and an additive subgroup `N`, then the image of `S` in `G ⧸ N` is compact. -/]
theorem QuotientGroup.isCompact_image_mk_of_isOpen_stabilizer_of_subset_mul {C : Set G}
    {N : Subgroup G} (h : IsOpen (MulAction.stabilizer G S : Set G)) (hC : IsCompact C)
    (hS : S ⊆ C * (N : Set G)) : IsCompact ((mk : G → G ⧸ N) '' S) := by
  refine (hC.image QuotientGroup.continuous_mk).of_isClosed_subset
    (QuotientGroup.isClopen_image_mk_of_isOpen_stabilizer N h).isClosed (image_subset_iff.2 ?_)
  rwa [QuotientGroup.preimage_image_mk_eq_mul]

/-- If the left translation stabilizer of a subset of `G` is open, then so is that of its image in
the quotient by a normal subgroup. -/
@[to_additive QuotientAddGroup.isOpen_addStabilizer_image_mk /-- If the left translation stabilizer
of a subset of `G` is open, then so is that of its image in the quotient by a normal additive
subgroup. -/]
theorem QuotientGroup.isOpen_stabilizer_image_mk {N : Subgroup G} [N.Normal]
    (h : IsOpen (MulAction.stabilizer G S : Set G)) :
    IsOpen (MulAction.stabilizer (G ⧸ N) ((mk : G → G ⧸ N) '' S) : Set (G ⧸ N)) := by
  refine Subgroup.isOpen_mono (H₁ := (MulAction.stabilizer G S).map (mk' N)) ?_ ?_
  · simpa only [coe_mk'] using MulAction.map_stabilizer_le (mk' N) S
  · rw [Subgroup.coe_map, coe_mk']
    exact isOpenMap_coe _ h
