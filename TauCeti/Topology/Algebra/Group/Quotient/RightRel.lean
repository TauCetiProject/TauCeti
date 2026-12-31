/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.ContinuousMap.Basic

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
fibres and is an open quotient map (`QuotientGroup.isOpenQuotientMap_mk_inv`). It sends the left
cosets of an open subgroup to open and closed subsets of `G ⧸ K`
(`QuotientGroup.isClopen_image_mk_inv_mul_openSubgroup`).

If `G` has continuous inversion, composition with `g ↦ g⁻¹ K` sends a continuous map `g : X → G` to
`ContinuousMap.invCoset K g : X → G ⧸ K`. If `G` is a topological group, two continuous
maps have the same image if and only if they differ by left multiplication by a continuous map to
`K` (`ContinuousMap.invCoset_eq_invCoset_iff`), and every continuous map to `G ⧸ K` is an image if
`K` is open (`ContinuousMap.invCoset_surjective`).
-/

public section

namespace QuotientGroup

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
@[to_additive /-- For an open additive subgroup `K`, the image of `g + K` under `x ↦ -x + H` is open
and closed. -/]
theorem isClopen_image_mk_inv_mul_openSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] {H : Subgroup G} (g : G) (K : OpenSubgroup G) :
    IsClopen ((fun x : G ↦ ((x⁻¹ : G) : G ⧸ H)) '' ((g * ·) '' (K : Set G))) := by
  -- A subset of `G ⧸ H` stable under the open subgroup `K` is open.
  have h (T : Set (G ⧸ H)) (hT : ∀ k ∈ K, ∀ q ∈ T, k • q ∈ T) : IsOpen T := by
    rw [← (isQuotientMap_mk H).isCoinducing.isOpen_preimage, isOpen_iff_mem_nhds]
    intro x hx
    refine Filter.mem_of_superset ((isOpenMap_mul_right x _ K.isOpen).mem_nhds
      ⟨1, one_mem K, one_mul x⟩) ?_
    rintro _ ⟨k, hk, rfl⟩
    exact hT k hk _ hx
  -- The image of `g K` is stable under `K`, hence so is its complement.
  have hS : ∀ k ∈ K, ∀ q ∈ (fun x : G ↦ ((x⁻¹ : G) : G ⧸ H)) '' ((g * ·) '' (K : Set G)),
      k • q ∈ (fun x : G ↦ ((x⁻¹ : G) : G ⧸ H)) '' ((g * ·) '' (K : Set G)) := by
    rintro k hk _ ⟨_, ⟨k', hk', rfl⟩, rfl⟩
    refine ⟨_, ⟨k' * k⁻¹, mul_mem hk' (inv_mem hk), rfl⟩, ?_⟩
    simp [mul_assoc]
  refine ⟨isOpen_compl_iff.1 (h _ fun k hk q hq hkq ↦ hq ?_), h _ hS⟩
  simpa using hS k⁻¹ (inv_mem hk) _ hkq

end QuotientGroup

namespace ContinuousMap

variable {X G : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]

section ContinuousInv

variable [ContinuousInv G] (K : Subgroup G)

/-- The continuous map `x ↦ (g x)⁻¹ K` to the coset space, for a continuous map `g` to `G`. -/
@[to_additive /-- The continuous map `x ↦ -(g x) + K` to the coset space, for a continuous map `g`
to `G`. -/]
def invCoset (g : C(X, G)) : C(X, G ⧸ K) :=
  ⟨fun x ↦ ((g x)⁻¹ : G), QuotientGroup.continuous_mk.comp g.continuous.inv⟩

@[to_additive (attr := simp)]
theorem invCoset_apply (g : C(X, G)) (x : X) : invCoset K g x = ((g x)⁻¹ : G) :=
  (rfl)

/-- The map `ContinuousMap.invCoset K` commutes with precomposition. -/
@[to_additive (attr := simp) /-- The map `ContinuousMap.negCoset K` commutes with
precomposition. -/]
theorem invCoset_comp {Y : Type*} [TopologicalSpace Y] (g : C(X, G)) (f : C(Y, X)) :
    invCoset K (g.comp f) = (invCoset K g).comp f :=
  (rfl)

variable {K}

/-- If `K` is open, every continuous map to `G ⧸ K` is the image of a continuous map to `G`, because
`G ⧸ K` is discrete. -/
@[to_additive /-- If `K` is open, every continuous map to `G ⧸ K` is the image of a continuous map
to `G`, because `G ⧸ K` is discrete. -/]
theorem invCoset_surjective [SeparatelyContinuousMul G] (hK : IsOpen (K : Set G)) :
    Function.Surjective (invCoset K : C(X, G) → C(X, G ⧸ K)) := fun φ ↦ by
  have : DiscreteTopology (G ⧸ K) := QuotientGroup.discreteTopology hK
  refine ⟨⟨fun x ↦ (φ x).out⁻¹,
    (continuous_of_discreteTopology (f := fun q : G ⧸ K ↦ q.out⁻¹)).comp φ.continuous⟩, ?_⟩
  ext x
  simp

end ContinuousInv

variable [IsTopologicalGroup G] {K : Subgroup G}

/-- Two continuous maps `g` and `g'` to `G` have the same image under `ContinuousMap.invCoset K` if
and only if they differ by left multiplication by a continuous map to `K`. -/
@[to_additive /-- Two continuous maps `g` and `g'` to `G` have the same image under
`ContinuousMap.negCoset K` if and only if they differ by adding a continuous map to `K` on the
left. -/]
theorem invCoset_eq_invCoset_iff {g g' : C(X, G)} :
    invCoset K g = invCoset K g' ↔ ∃ k : C(X, K), ∀ x, (k x : G) * g x = g' x := by
  simp only [ContinuousMap.ext_iff, invCoset_apply, QuotientGroup.eq, inv_inv]
  refine ⟨fun h ↦ ⟨⟨fun x ↦ ⟨g' x * (g x)⁻¹, by simpa using K.inv_mem (h x)⟩, by fun_prop⟩,
    fun x ↦ inv_mul_cancel_right (g' x) (g x)⟩, fun ⟨k, hk⟩ x ↦ ?_⟩
  rw [← hk, mul_inv_rev, mul_inv_cancel_left]
  exact K.inv_mem (k x).property

end ContinuousMap
