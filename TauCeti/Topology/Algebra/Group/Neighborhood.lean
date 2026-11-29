/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Neighborhood

/-!
# Identity neighbourhoods under translation

Continuous left translations transport identity-neighbourhood descriptions to every point of a
group. In particular, a group homomorphism is inducing exactly when it induces the neighbourhood
filter at the identity. A local parametrisation of a subgroup likewise transports to every point
of the subgroup, for use both in exponential charts and in subgroup atlases.

## Main results

* `TauCeti.isInducing_iff_nhds_one` characterises inducing group homomorphisms by the neighbourhood
  filters at the identity, assuming only continuous left translations on both groups.
* `TauCeti.isInducing_iff_nhds_zero` is the additive counterpart.
* `TauCeti.preimage_mul_mem_nhds_one` and `TauCeti.frontier_preimage_mul` move a neighbourhood
  of `p` to one of the identity, and a frontier, along left multiplication by `p`;
  `TauCeti.preimage_add_mem_nhds_zero` and `TauCeti.frontier_preimage_add` are the additive
  counterparts.
* `TauCeti.lebesgue_number_lemma_nhds_one`: a compact set covered by neighbourhoods of its points
  has a single identity neighbourhood `V` such that each translate `x * V`, `x ∈ K`, lies in
  a member of the cover that may depend on `x`; `TauCeti.lebesgue_number_lemma_nhds_zero` is
  the additive counterpart.
* `Subgroup.eventually_mem_iff_exists_mul_eq_of_mem` transports an eventual identity-neighbourhood
  characterisation `f y = x` to the translated form `g * f y = x` near `g ∈ K`.
* `AddSubgroup.eventually_mem_iff_exists_add_eq_of_mem` is the additive counterpart.

The only regularity required is continuity of left translations (`ContinuousConstSMul G G`, or
`ContinuousConstVAdd G G` additively); in a group this already makes every left translation a
homeomorphism. The Lebesgue number lemma also uses continuity of multiplication at the identity.
-/

public section

open Filter
open scoped Topology

variable {G : Type*} [TopologicalSpace G] [Group G] [ContinuousConstSMul G G]

namespace TauCeti

/-- A homomorphism between groups with continuous left translations is inducing exactly when it
induces the neighbourhood filter at the identity.

This generalises Mathlib's `IsTopologicalGroup.isInducing_iff_nhds_one`. -/
@[to_additive
  /-- A homomorphism between additive groups with continuous left translations is inducing exactly
  when it induces the neighbourhood filter at zero.

  This generalises Mathlib's `IsTopologicalAddGroup.isInducing_iff_nhds_zero`. -/]
theorem isInducing_iff_nhds_one {H : Type*} [Group H] [TopologicalSpace H]
    [ContinuousConstSMul H H] {F : Type*} [FunLike F G H] [MonoidHomClass F G H] {f : F} :
    Topology.IsInducing f ↔ 𝓝 (1 : G) = (𝓝 (1 : H)).comap f := by
  rw [Topology.isInducing_iff_nhds]
  refine ⟨(map_one f ▸ · 1), fun hf x ↦ ?_⟩
  -- Left-translation homeomorphisms identify the neighbourhoods of `x` and `f x` with those of `1`.
  have hG : 𝓝 x = comap (x⁻¹ * ·) (𝓝 (1 : G)) := by
    simpa only [smul_eq_mul, inv_mul_cancel] using
      (isHomeomorph_smul (α := G) x⁻¹).isInducing.nhds_eq_comap x
  have hH : 𝓝 (f x) = comap ((f x)⁻¹ * ·) (𝓝 (1 : H)) := by
    simpa only [smul_eq_mul, inv_mul_cancel] using
      (isHomeomorph_smul (α := H) (f x)⁻¹).isInducing.nhds_eq_comap (f x)
  rw [hG, hH, comap_comap, hf, comap_comap]
  congr 1
  ext y
  simp

/-- The preimage of a neighbourhood of `p` under left multiplication by `p` is a neighbourhood of
the identity. -/
@[to_additive
  /-- The preimage of a neighbourhood of `p` under left addition of `p` is a neighbourhood of
  zero. -/]
theorem preimage_mul_mem_nhds_one {s : Set G} {p : G} (hp : s ∈ 𝓝 p) :
    (p * ·) ⁻¹' s ∈ 𝓝 (1 : G) :=
  (continuous_const_smul p).continuousAt.preimage_mem_nhds (by simpa using hp)

/-- The frontier of the preimage of `s` under left multiplication by `p` is the preimage of the
frontier of `s`. -/
@[to_additive
  /-- The frontier of the preimage of `s` under left addition of `p` is the preimage of the
  frontier of `s`. -/]
theorem frontier_preimage_mul (s : Set G) (p : G) :
    frontier ((p * ·) ⁻¹' s) = (p * ·) ⁻¹' frontier s :=
  ((Homeomorph.smul p).preimage_frontier s).symm

omit [ContinuousConstSMul G G] in
/-- **The Lebesgue number lemma in a group.** If every point `x` of a compact set `K` has a
neighbourhood `U x`, then a single neighbourhood `V` of the identity works for all of `K`: for
each `x ∈ K` the translate `x * V` lies in `U y` for some `y ∈ K`. -/
@[to_additive
  /-- **The Lebesgue number lemma in an additive group.** If every point `x` of a compact set `K`
  has a neighbourhood `U x`, then a single neighbourhood `V` of zero works for all of `K`: for each
  `x ∈ K` the translate `x + V` lies in `U y` for some `y ∈ K`. -/]
theorem lebesgue_number_lemma_nhds_one [ContinuousMul G] {K : Set G} (hK : IsCompact K)
    {U : G → Set G} (hU : ∀ x ∈ K, U x ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 (1 : G), ∀ x ∈ K, ∃ y ∈ K, ∀ v ∈ V, x * v ∈ U y := by
  -- Around each `y ∈ K` choose `W y` with `y * (a * b) ∈ U y` for `a, b ∈ W y`.
  choose! W hW hWU using fun y hy ↦ exists_nhds_one_split (preimage_mul_mem_nhds_one (hU y hy))
  have hcov (y : G) (hy : y ∈ K) : (y⁻¹ * ·) ⁻¹' W y ∈ 𝓝 y :=
    (continuous_const_smul y⁻¹).continuousAt.preimage_mem_nhds (by simpa using hW y hy)
  -- Finitely many of the sets `y * W y` cover `K`; `V` is the intersection of their `W y`.
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover _ hcov
  refine ⟨⋂ y ∈ t, W y, (biInter_finset_mem t).2 fun y hy ↦ hW y (htK y hy), fun x hx ↦ ?_⟩
  obtain ⟨y, hyt, hxy⟩ := Set.mem_iUnion₂.1 (hKt hx)
  refine ⟨y, htK y hyt, fun v hv ↦ ?_⟩
  simpa [mul_assoc] using hWU y (htK y hyt) _ hxy v (Set.mem_iInter₂.1 hv y hyt)

end TauCeti

namespace Subgroup

/-- A local parametrisation of a subgroup at the identity translates to every point of the
subgroup. The parameter set and map are arbitrary, so the statement applies directly to local
exponential charts. -/
@[to_additive
  /-- A local parametrisation of an additive subgroup at zero translates to every point of the
  subgroup. -/]
theorem eventually_mem_iff_exists_mul_eq_of_mem
    (K : Subgroup G) {ι : Type*} {s : Set ι} {f : ι → G} {g : G} (hg : g ∈ K)
    (h : ∀ᶠ x in 𝓝 (1 : G), x ∈ K ↔ ∃ y ∈ s, f y = x) :
    ∀ᶠ x in 𝓝 g, x ∈ K ↔ ∃ y ∈ s, g * f y = x := by
  have hmap : Tendsto (g⁻¹ * ·) (𝓝 g) (𝓝 (1 : G)) := by
    simpa only [smul_eq_mul, inv_mul_cancel] using (continuous_const_smul g⁻¹).tendsto g
  filter_upwards [hmap.eventually h] with x hx
  rw [← K.mul_mem_cancel_left (K.inv_mem hg), hx]
  simp_rw [eq_inv_mul_iff_mul_eq]

end Subgroup

end
