/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Right cosets and left cosets as topological spaces

For a subgroup `K` of a group `G` with continuous inversion, inversion `g ↦ g⁻¹` sends the right
coset `K g` to the left coset `g⁻¹ K`. Mathlib's bijection
`QuotientGroup.quotientRightRelEquivQuotientLeftRel` between the two coset spaces is therefore a
homeomorphism for their quotient topologies
(`QuotientGroup.quotientRightRelHomeomorphQuotientLeftRel`). The right coset space is the orbit
space of the action of `K` on `G` by left multiplication, so this transfers results about orbit
spaces of group actions to the coset space `G ⧸ K`.

The composite `g ↦ g⁻¹ K` of the two maps `G → K \ G → G ⧸ K` has the right cosets `K g` as its
fibres (`QuotientGroup.mk_inv_eq_mk_inv_iff`) and is an open quotient map
(`QuotientGroup.isOpenQuotientMap_mk_inv`). The preimage of a subset of `G ⧸ K` under it is
`Subgroup.invCosetPreimage`; the preimage of the base point is `K`
(`Subgroup.mem_invCosetPreimage_singleton_one_iff`). Every preimage is stable under left
multiplication by `K`, and under right multiplication by a subgroup `Q` if the subset is stable
under `Q`.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G]

/-- The preimage of a subset `Z` of `G ⧸ K` under the map `g ↦ g⁻¹ K`, whose fibres are the cosets
`K g`. -/
abbrev invCosetPreimage (K : Subgroup G) (Z : Set (G ⧸ K)) : Set G :=
  (fun g : G ↦ ((g⁻¹ : G) : G ⧸ K)) ⁻¹' Z

-- Not a `simp` lemma: `simp` already proves it from `QuotientGroup.mk_eq_one_iff`.
/-- The preimage of the base point of `G ⧸ K` under `g ↦ g⁻¹ K` is `K`. -/
theorem mem_invCosetPreimage_singleton_one_iff {K : Subgroup G} {x : G} :
    x ∈ K.invCosetPreimage {((1 : G) : G ⧸ K)} ↔ x ∈ K := by
  simp

/-- The preimage of a subset of `G ⧸ K` is stable under left multiplication by `K`. -/
theorem mul_mem_invCosetPreimage_left_iff (K : Subgroup G) (k : K) {x : G} {Z : Set (G ⧸ K)} :
    (k * x : G) ∈ K.invCosetPreimage Z ↔ x ∈ K.invCosetPreimage Z := by
  have h : (((k * x : G)⁻¹ : G) : G ⧸ K) = ((x⁻¹ : G) : G ⧸ K) := by simp
  rw [Set.mem_preimage, Set.mem_preimage, h]

/-- The preimage of a `Q`-stable subset of `G ⧸ K` is stable under right multiplication by `Q`. -/
theorem mul_mem_invCosetPreimage_right_iff {K Q : Subgroup G} (Z : SubMulAction Q (G ⧸ K)) {x : G}
    {q : Q} :
    x * q ∈ K.invCosetPreimage (Z : Set (G ⧸ K)) ↔ x ∈ K.invCosetPreimage (Z : Set (G ⧸ K)) := by
  have h : (((x * q)⁻¹ : G) : G ⧸ K) = q⁻¹ • ((x⁻¹ : G) : G ⧸ K) := by
    rw [mul_inv_rev, Subgroup.smul_def, Subgroup.coe_inv, MulAction.Quotient.smul_coe, smul_eq_mul]
  rw [Set.mem_preimage, Set.mem_preimage, h]
  exact Z.smul_mem_iff' q⁻¹

end Subgroup

namespace QuotientGroup

/-- The left cosets of `x⁻¹` and `y⁻¹` agree exactly when the right cosets `K x` and `K y` do. -/
@[to_additive /-- The left cosets of `-x` and `-y` agree exactly when the right cosets `K + x` and
`K + y` do. -/]
theorem mk_inv_eq_mk_inv_iff {G : Type*} [Group G] {K : Subgroup G} {x y : G} :
    ((x⁻¹ : G) : G ⧸ K) = ((y⁻¹ : G) : G ⧸ K) ↔ x * y⁻¹ ∈ K := by
  rw [QuotientGroup.eq, inv_inv]

variable {G : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G] (K : Subgroup G)

/-- The bijection `[g] ↦ [g⁻¹]` between right and left cosets, as a homeomorphism of the
quotient topologies. -/
@[to_additive /-- The bijection `[g] ↦ [-g]` between right and left cosets, as a homeomorphism of
the quotient topologies. -/]
def quotientRightRelHomeomorphQuotientLeftRel : Quotient (rightRel K) ≃ₜ G ⧸ K where
  toEquiv := quotientRightRelEquivQuotientLeftRel K
  continuous_toFun := continuous_inv.quotient_map' fun _ _ h ↦ by
    rw [rightRel_apply] at h
    rw [leftRel_apply, inv_inv]
    simpa using K.inv_mem h
  continuous_invFun := continuous_inv.quotient_map' fun _ _ h ↦ by
    rw [leftRel_apply] at h
    rw [rightRel_apply, inv_inv]
    simpa using K.inv_mem h

@[to_additive (attr := simp)]
theorem quotientRightRelHomeomorphQuotientLeftRel_mk (g : G) :
    quotientRightRelHomeomorphQuotientLeftRel K (Quotient.mk _ g) = (g⁻¹ : G) :=
  (rfl)

@[to_additive (attr := simp)]
theorem quotientRightRelHomeomorphQuotientLeftRel_symm_mk (g : G) :
    (quotientRightRelHomeomorphQuotientLeftRel K).symm (g : G ⧸ K) = Quotient.mk _ g⁻¹ :=
  (rfl)

variable {K} in
/-- The map `g ↦ g⁻¹ K` is an open quotient map. -/
@[to_additive /-- The map `g ↦ -g + K` is an open quotient map. -/]
theorem isOpenQuotientMap_mk_inv [SeparatelyContinuousMul G] :
    IsOpenQuotientMap fun g : G ↦ ((g⁻¹ : G) : G ⧸ K) :=
  isOpenQuotientMap_mk.comp (Homeomorph.inv G).isOpenQuotientMap

/-- For an open subgroup `K`, the image of `g K` under `x ↦ x⁻¹ H` is open and closed. -/
theorem isClopen_image_mk_inv_mul_openSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {H : Subgroup G} (g : G) (K : OpenSubgroup G) :
    IsClopen ((fun x : G ↦ ((x⁻¹ : G) : G ⧸ H)) '' ((g * ·) '' (K : Set G))) := by
  have hπ : IsOpenQuotientMap fun x : G ↦ ((x⁻¹ : G) : G ⧸ H) := isOpenQuotientMap_mk_inv
  refine ⟨?_, hπ.isOpenMap _ (isOpenMap_mul_left g _ K.isOpen)⟩
  -- The preimage in `G` of the image of `g K` is `H g K`, whose complement is open.
  rw [← hπ.isQuotientMap.isCoinducing.isClosed_preimage, ← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  refine Filter.mem_of_superset ((isOpenMap_mul_left x _ K.isOpen).mem_nhds
    ⟨1, one_mem K, mul_one x⟩) ?_
  rintro _ ⟨k, hk, rfl⟩ ⟨_, ⟨k', hk', rfl⟩, h⟩
  refine hx ⟨_, ⟨k' * k⁻¹, mul_mem hk' (inv_mem hk), rfl⟩, ?_⟩
  simpa [QuotientGroup.eq, mul_assoc] using h

end QuotientGroup
