/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Neighborhood
import TauCeti.Topology.Compactness.Compact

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
* `TauCeti.continuous_of_tendsto_nhds_one` proves continuity of a homomorphism from a group to a
  monoid tending to `1` at `1`, assuming only continuous left translations on both domain and
  codomain; `TauCeti.continuous_of_tendsto_nhds_zero` is the additive counterpart, with an additive
  group as domain.
* `TauCeti.preimage_mul_mem_nhds_one` and `TauCeti.frontier_preimage_mul` move a neighbourhood
  of `p` to one of the identity, and a frontier, along left multiplication by `p`;
  `TauCeti.preimage_add_mem_nhds_zero` and `TauCeti.frontier_preimage_add` are the additive
  counterparts.
* `Topology.IsOpenEmbedding.isOpen_iff_forall_isOpen_preimage_mul`: if `f : H → G` is an open
  embedding of a nonempty space into a group, a subset of `G` is open if and only if its preimages
  under all maps `h ↦ g * f h` are open;
  `Topology.IsOpenEmbedding.isOpen_iff_forall_isOpen_preimage_add` is the additive counterpart.
* `Topology.IsOpenEmbedding.topology_unique_of_continuousConstSMul`: `G` has at most one topology
  with continuous left translations for which `f` is an open embedding;
  `Topology.IsOpenEmbedding.topology_unique_of_continuousConstVAdd` is the additive counterpart.
* `IsCompact.lebesgue_number_lemma_nhds_one`: a compact set covered by neighbourhoods of its points
  has a single identity neighbourhood `V` such that each translate `x * V`, `x ∈ K`, lies in
  a member of the cover that may depend on `x`; `IsCompact.lebesgue_number_lemma_nhds_zero` is
  the additive counterpart.
* `MonoidHom.isClosedEmbedding_of_domRestrict`: a continuous homomorphism is a closed embedding if
  its restriction to the preimage of some open subgroup is one;
  `AddMonoidHom.isClosedEmbedding_of_domRestrict` is the additive counterpart.
* `Subgroup.eventually_mem_iff_exists_mul_eq_of_mem` transports an eventual identity-neighbourhood
  characterisation `f y = x` to the translated form `g * f y = x` near `g ∈ K`.
* `AddSubgroup.eventually_mem_iff_exists_add_eq_of_mem` is the additive counterpart.

For the translation lemmas the only regularity required is continuity of left translations
(`ContinuousConstSMul G G`, or `ContinuousConstVAdd G G` additively); in a group this already
makes every left translation a homeomorphism. The Lebesgue number lemmas instead require joint
continuity of multiplication (`ContinuousMul M`, or `ContinuousAdd M` additively) on a
`[MulOneClass M]` (or `[AddZeroClass M]`); they specialise
`IsCompact.lebesgue_number_lemma_of_tendsto` to `F (x, v) = x * v`.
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

/-- A monoid homomorphism from a group with continuous left translations to a monoid with
continuous left translations is continuous provided it tends to `1` at `1`.

This generalises Mathlib's `continuous_of_tendsto_nhds_one`. -/
@[to_additive
  /-- An additive monoid homomorphism from an additive group with continuous left translations to
  an additive monoid with continuous left translations is continuous provided it tends to `0` at
  `0`.

  This generalises Mathlib's `continuous_of_tendsto_nhds_zero`. -/]
theorem continuous_of_tendsto_nhds_one {M hom : Type*} [MulOneClass M] [TopologicalSpace M]
    [ContinuousConstSMul M M] [FunLike hom G M] [MonoidHomClass hom G M] (f : hom)
    (hf : Tendsto f (𝓝 1) (𝓝 1)) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun g ↦ ?_
  have hmap : Filter.map (Homeomorph.smul (α := G) g) (𝓝 (1 : G)) = 𝓝 g := by
    simpa only [Homeomorph.smul_apply, smul_eq_mul, mul_one] using
      (Homeomorph.smul (α := G) g).map_nhds_eq (1 : G)
  simpa only [ContinuousAt, ← hmap, tendsto_map'_iff, Function.comp_def, Homeomorph.smul_apply,
    smul_eq_mul, map_mul, mul_one] using
    ((continuous_const_smul (f g)).continuousAt (x := 1)).tendsto.comp hf

end TauCeti

/-- Let `f : H → G` be an open embedding of a nonempty space into a group. A subset of `G` is open
if and only if its preimages under the maps `h ↦ g * f h` are open. -/
@[to_additive
  /-- Let `f : H → G` be an open embedding of a nonempty space into an additive group. A subset of
  `G` is open if and only if its preimages under the maps `h ↦ g + f h` are open. -/]
theorem Topology.IsOpenEmbedding.isOpen_iff_forall_isOpen_preimage_mul {H : Type*}
    [TopologicalSpace H] [Nonempty H] {f : H → G} (hf : IsOpenEmbedding f) {U : Set G} :
    IsOpen U ↔ ∀ g, IsOpen ((fun h ↦ g * f h) ⁻¹' U) := by
  have hf' (g : G) : IsOpenEmbedding fun h ↦ g * f h := (Homeomorph.smul g).isOpenEmbedding.comp hf
  obtain ⟨h₀⟩ := ‹Nonempty H›
  refine ⟨fun hU g ↦ hU.preimage (hf' g).continuous, fun h ↦ isOpen_iff_mem_nhds.2 fun g hg ↦ ?_⟩
  -- The translate by `g * (f h₀)⁻¹` sends `h₀` to `g`.
  exact mem_of_superset
    (((hf' (g * (f h₀)⁻¹)).isOpenMap _ (h _)).mem_nhds ⟨h₀, by simpa using hg, by simp⟩)
    (Set.image_preimage_subset _ _)

/-- A group `G` has at most one topology with continuous left translations for which a given
map `f : H → G` from a nonempty space is an open embedding. -/
@[to_additive
  /-- An additive group `G` has at most one topology with continuous left translations for which a
  given map `f : H → G` from a nonempty space is an open embedding. -/]
theorem Topology.IsOpenEmbedding.topology_unique_of_continuousConstSMul {H G : Type*}
    [TopologicalSpace H] [Nonempty H] [Group G] {f : H → G} {t t' : TopologicalSpace G}
    (ht : @ContinuousConstSMul G G t _) (ht' : @ContinuousConstSMul G G t' _)
    (hf : @Topology.IsOpenEmbedding H G _ t f) (hf' : @Topology.IsOpenEmbedding H G _ t' f) :
    t = t' :=
  -- The topologies are explicit arguments because `G` has two of them here.
  TopologicalSpace.ext_iff.2 fun _ ↦
    (@Topology.IsOpenEmbedding.isOpen_iff_forall_isOpen_preimage_mul G t _ ht H _ _ f hf _).trans
      (@Topology.IsOpenEmbedding.isOpen_iff_forall_isOpen_preimage_mul G t' _ ht' H _ _ f hf'
        _).symm

namespace IsCompact

/-- **The Lebesgue number lemma in a space with continuous multiplication.** If every point `x` of
a compact set `K` has a neighbourhood `U x`, then a single neighbourhood `V` of the identity works
for all of `K`: for each `x ∈ K` the translate `x * V` lies in `U y` for some `y ∈ K`. -/
@[to_additive
  /-- **The Lebesgue number lemma in a space with continuous addition.** If every point `x` of a
  compact set `K` has a neighbourhood `U x`, then a single neighbourhood `V` of zero works for all
  of `K`: for each `x ∈ K` the translate `x + V` lies in `U y` for some `y ∈ K`. -/]
theorem lebesgue_number_lemma_nhds_one {M : Type*} [MulOneClass M] [TopologicalSpace M]
    [ContinuousMul M] {K : Set M} (hK : IsCompact K) {U : M → Set M} (hU : ∀ x ∈ K, U x ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 (1 : M), ∀ x ∈ K, ∃ y ∈ K, ∀ v ∈ V, x * v ∈ U y :=
  hK.lebesgue_number_lemma_of_tendsto (F := fun p : M × M ↦ p.1 * p.2) (l := 𝓝 (1 : M))
    (fun x _ ↦ by simpa [← nhds_prod_eq] using continuous_mul.tendsto (x, (1 : M))) hU

end IsCompact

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

/-- **A closed embedding of groups is detected on an open subgroup.** Let `f : G →* H` be a
continuous homomorphism and `U` an open subgroup of `H`. If the restriction of `f` to `f⁻¹(U)` is a
closed embedding, then so is `f`. -/
@[to_additive
  /-- **A closed embedding of additive groups is detected on an open subgroup.** Let `f : G →+ H` be
  a continuous homomorphism and `U` an open additive subgroup of `H`. If the restriction of `f` to
  `f⁻¹(U)` is a closed embedding, then so is `f`. -/]
theorem MonoidHom.isClosedEmbedding_of_domRestrict {H : Type*} [Group H] [TopologicalSpace H]
    [ContinuousConstSMul H H] {f : G →* H} (hf : Continuous f) {U : Subgroup H}
    (hU : IsOpen (U : Set H)) (h : Topology.IsClosedEmbedding (f.domRestrict (U.comap f))) :
    Topology.IsClosedEmbedding f := by
  have hinj : Function.Injective f := (injective_iff_map_eq_one f).2 fun x hx ↦
    congrArg Subtype.val (h.injective (a₁ := ⟨x, by simp [hx]⟩) (a₂ := 1) (by simp [hx]))
  refine .of_continuous_injective_isClosedMap hf hinj fun C hC ↦ ?_
  refine isClosed_of_closure_subset fun y hy ↦ ?_
  have hV : IsOpen ((y⁻¹ • ·) ⁻¹' (U : Set H)) := hU.preimage (continuous_const_smul _)
  obtain ⟨_, hcU, c, _, rfl⟩ := mem_closure_iff.1 hy _ hV (by simp)
  -- Near `y`, the set `f(C)` is a translate of the image of a closed subset of `f⁻¹(U)`.
  let C' : Set (U.comap f) := {x | c • (x : G) ∈ C}
  have hC' : IsClosed ((f c • ·) '' (f.domRestrict (U.comap f) '' C')) :=
    (Homeomorph.smul (f c)).isClosedMap _ <| h.isClosedMap _ <|
      hC.preimage ((continuous_const_smul c).comp continuous_subtypeVal)
  have hsub : f '' C ∩ (y⁻¹ • ·) ⁻¹' (U : Set H) ⊆
      (f c • ·) '' (f.domRestrict (U.comap f) '' C') := by
    rintro _ ⟨⟨d, hd, rfl⟩, hdU⟩
    have hdc : c⁻¹ * d ∈ U.comap f := by
      simpa [mul_assoc] using U.mul_mem (U.inv_mem hcU) hdU
    exact ⟨_, ⟨⟨c⁻¹ * d, hdc⟩, by simpa [C'] using hd, rfl⟩, by simp⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, h'⟩ := closure_minimal hsub hC' (hV.closure_inter ⟨hy, by simp⟩)
  exact ⟨c * x, hx, by simpa using h'⟩

end
