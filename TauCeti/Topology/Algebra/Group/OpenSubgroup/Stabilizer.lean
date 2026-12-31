/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Pointwise.Stabilizer
public import TauCeti.Topology.Algebra.Group.Quotient.Basic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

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
* `OpenSubgroup.isLocallyConstant_mk_inv`: the function `g ↦ g⁻¹ K` with values in the cosets of an
  open subgroup `K` is locally constant, as it is invariant under left multiplication by `K`.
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

/-- For an open subgroup `K`, the function `g ↦ g⁻¹ K` is locally constant, even if the inversion is
not continuous. -/
@[to_additive /-- For an open additive subgroup `K`, the function `g ↦ -g + K` is locally constant,
even if the negation map is not continuous. -/]
theorem OpenSubgroup.isLocallyConstant_mk_inv (K : OpenSubgroup G) :
    IsLocallyConstant fun g : G ↦ ((g⁻¹ : G) : G ⧸ K.toSubgroup) :=
  K.isLocallyConstant_of_forall_mul_eq fun u hu g ↦ by simpa [QuotientGroup.eq] using hu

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
  -- `S` is the union of finitely many cosets `K x`, so `S⁻¹` is the union of the sets `x⁻¹ K`.
  obtain ⟨t, ht, hSt⟩ := hS.elim_nhds_subcover (fun x ↦ (· * x⁻¹) ⁻¹' (K : Set G)) fun x _ ↦
    (K.isOpen.preimage (continuous_mul_const _)).mem_nhds (by simp)
  convert t.isCompact_biUnion fun x hx ↦ (hK x (ht x hx)).smul x⁻¹ using 1
  ext g
  simp only [mem_inv, mem_iUnion, mem_smul_set_iff_inv_smul_mem, inv_inv, exists_prop,
    smul_eq_mul, SetLike.mem_coe]
  refine ⟨fun hg ↦ ?_, fun ⟨x, hx, hxg⟩ ↦ ?_⟩
  · obtain ⟨x, hx, hxg⟩ := mem_iUnion₂.1 (hSt hg)
    exact ⟨x, hx, by simpa using K.inv_mem hxg⟩
  · simpa using (MulAction.mem_stabilizer_set.1 (K.inv_mem hxg) x).2 (ht x hx)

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
  · rintro _ ⟨g, hg, rfl⟩
    rw [MulAction.mem_stabilizer_iff, ← coe_mk', ← image_smul_distrib,
      MulAction.mem_stabilizer_iff.1 hg]
  · rw [Subgroup.coe_map, coe_mk']
    exact isOpenMap_coe _ h
