/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.Group.Extension
public import Mathlib.Topology.Algebra.Group.OpenMapping
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Maps.Strict.Group
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import TauCeti.Topology.Algebra.Group.Cocompact
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Homeomorph.Prod

/-!
# Strict and proper homomorphisms of topological groups

A continuous homomorphism of topological groups is *strict* (Mathlib's `Topology.IsStrictMap`)
when it is open onto its range. This file proves the basic facts about strict homomorphisms, for
groups that need not be commutative. Most of them concern a locally compact source.

* The range of a strict homomorphism from a (weakly) locally compact group to a Hausdorff group is
  closed, because it is homeomorphic to the locally compact quotient by the kernel, and a locally
  compact subgroup of a Hausdorff group is closed. Equivalently, `f` is strict exactly when the
  injection `G ⧸ ker f → H` is a closed embedding, so that a strict `f` is an open surjection onto
  `G ⧸ ker f` followed by a closed embedding.
* **The open mapping theorem.** A continuous homomorphism from a σ-compact group to a locally
  compact Hausdorff group is strict as soon as its range is closed: the range is then a locally
  compact, hence Baire, group, and Mathlib's `MonoidHom.isOpenMap_of_sigmaCompact` applies to the
  corestriction. For a locally compact σ-compact source, strictness is equivalent to closedness of
  the range. In particular a continuous isomorphism from a σ-compact group to a Hausdorff Baire
  group has a continuous inverse.
* A continuous homomorphism from a locally compact group to a Hausdorff group is a proper map
  exactly when it is strict with compact kernel. Without local compactness, a strict homomorphism
  with closed range and compact kernel is proper, so a quotient homomorphism is proper exactly when
  its kernel is compact.
* A pair of homomorphisms `A → B → C` is a strict short exact sequence (Mathlib's
  `TopologicalGroup.IsSES`) exactly when the first map is an injective strict homomorphism with
  closed range, the second a surjective strict homomorphism, and the kernel of the second is the
  range of the first. The induced isomorphism `B ⧸ ker ψ ≃ₜ* C` is
  `ContinuousMulEquiv.quotientKerEquivOfSurjective`.

Compact subsets of a quotient of a locally compact group lift to compact subsets of the group
(`IsOpenMap.exists_isCompact_subset_image`), and the projection onto the quotient by a compact
subgroup is proper (`QuotientGroup.isProperMap_mk_of_isCompact`).

## Main statements

* `MonoidHom.isClosed_range_of_isStrictMap`: a strict homomorphism from a weakly locally compact
  group to a `T₀` group has closed range.
* `MonoidHom.isStrictMap_iff_isClosedEmbedding_kerLift`: such a homomorphism is strict if and only
  if its kernel lift is a closed embedding.
* `MonoidHom.isStrictMap_of_sigmaCompact_of_isClosed_range`: the open mapping theorem: a continuous
  homomorphism with closed range from a σ-compact group to a locally compact Hausdorff group is
  strict.
* `MonoidHom.isStrictMap_iff_isClosed_range`: for a locally compact σ-compact source and a locally
  compact Hausdorff target, a continuous homomorphism is strict if and only if its range is closed.
* `MulEquiv.continuous_symm_of_sigmaCompact`: the inverse of a continuous isomorphism from a
  σ-compact group to a Hausdorff Baire group is continuous.
* `MonoidHom.isProperMap_of_isStrictMap_of_isClosed_range`: a strict homomorphism with closed range
  and compact kernel is proper, with no local compactness.
* `MonoidHom.isProperMap_iff_isStrictMap_and_isCompact_ker`: a homomorphism from a weakly locally
  compact group to a `T₀` group is proper if and only if it is strict with compact kernel.
* `MonoidHom.isProperMap_iff_isCompact_ker`: a quotient homomorphism is proper if and
  only if its kernel is compact, with no local compactness.
* `MonoidHom.isProperMap_of_comp_of_finiteIndex`: a continuous homomorphism is proper if its
  composite with a continuous homomorphism onto a subgroup of finite index is.
* `MonoidHom.isProperMap_of_comp_of_compactSpace_quotient`: the same for a cocompact subgroup
  of a topological group.
* `Subgroup.isClosed_sup_of_isProperMap`: the product `Z A` of a closed subgroup `Z` and a normal
  subgroup `A` is closed if a continuous homomorphism trivial on `Z` restricts to a proper map on
  `A`, with no local compactness.
* `TopologicalGroup.isSES_iff`: strict short exact sequences in terms of strict homomorphisms.

## References

* N. Bourbaki, *General Topology*, Chapters 1–4, Springer (1989), Chapter III, § 2, no. 8.
* E. Hewitt and K. A. Ross, *Abstract Harmonic Analysis I*, Springer (1963), § 5.
-/

public section

open Filter Topology Set

/-- **The open mapping theorem for isomorphisms.** A continuous isomorphism from a σ-compact group
to a Hausdorff group that is a Baire space, for instance a locally compact one, has a continuous
inverse. -/
@[to_additive /-- **The open mapping theorem for isomorphisms.** A continuous isomorphism from a
σ-compact additive group to a Hausdorff additive group that is a Baire space, for instance a locally
compact one, has a continuous inverse. -/]
theorem MulEquiv.continuous_symm_of_sigmaCompact {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SigmaCompactSpace G] [Group H] [TopologicalSpace H] [ContinuousMul H]
    [BaireSpace H] [T2Space H] (e : G ≃* H) (he : Continuous e) : Continuous e.symm :=
  e.toEquiv.continuous_symm_iff.2 (e.toMonoidHom.isOpenMap_of_sigmaCompact e.surjective he)

namespace MonoidHom

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H] {f : G →* H}

/-- The range of a strict homomorphism from a weakly locally compact group to a `T₀` group is
closed. -/
@[to_additive /-- The range of a strict homomorphism from a weakly locally compact additive group
to a `T₀` additive group is closed. -/]
theorem isClosed_range_of_isStrictMap [WeaklyLocallyCompactSpace G] [T0Space H]
    (hf : IsStrictMap f) : IsClosed (Set.range f) := by
  -- The range is the image of the open quotient map `rangeRestrict`, so it is weakly locally
  -- compact, and a weakly locally compact subgroup of a `T₀` group is closed.
  have : WeaklyLocallyCompactSpace f.range :=
    (MonoidHom.isStrictMap_iff_isOpenQuotientMap_rangeRestrict.mp hf).weaklyLocallyCompactSpace
  simpa only [coe_range] using f.range.isClosed_of_weaklyLocallyCompactSpace

/-- A homomorphism from a weakly locally compact group to a `T₀` group is strict if and only if
its kernel lift `G ⧸ ker f → H` is a closed embedding. In that case `f` is the open quotient map
`G → G ⧸ ker f` followed by a closed embedding. -/
@[to_additive /-- An additive homomorphism from a weakly locally compact additive group to a `T₀`
additive group is strict if and only if its kernel lift `G ⧸ ker f → H` is a closed embedding. -/]
theorem isStrictMap_iff_isClosedEmbedding_kerLift [WeaklyLocallyCompactSpace G] [T0Space H] :
    IsStrictMap f ↔ IsClosedEmbedding (QuotientGroup.kerLift f) := by
  rw [isClosedEmbedding_iff, TauCeti.QuotientGroup.range_kerLift,
    ← MonoidHom.isStrictMap_iff_isEmbedding_kerLift]
  exact ⟨fun hf ↦ ⟨hf, isClosed_range_of_isStrictMap hf⟩, And.left⟩

omit [IsTopologicalGroup H] in
/-- **The open mapping theorem.** A continuous homomorphism with closed range from a σ-compact
group to a locally compact Hausdorff group is strict. -/
@[to_additive /-- **The open mapping theorem.** A continuous additive homomorphism with closed
range from a σ-compact additive group to a locally compact Hausdorff additive group is
strict. -/]
theorem isStrictMap_of_sigmaCompact_of_isClosed_range [SigmaCompactSpace G] [ContinuousMul H]
    [LocallyCompactSpace H] [T2Space H] (hf : Continuous f) (hr : IsClosed (Set.range f)) :
    IsStrictMap f := by
  -- The range is a closed subgroup of a locally compact group, hence a locally compact Hausdorff
  -- group, hence a Baire space, so the corestriction to it is open.
  have : LocallyCompactSpace f.range := by
    rw [← coe_range] at hr
    exact hr.locallyCompactSpace
  have hc : Continuous f.rangeRestrict := hf.subtype_mk _
  exact MonoidHom.isStrictMap_iff_isOpenQuotientMap_rangeRestrict.mpr
    ⟨f.rangeRestrict_surjective, hc,
      f.rangeRestrict.isOpenMap_of_sigmaCompact f.rangeRestrict_surjective hc⟩

/-- A continuous homomorphism from a locally compact σ-compact group to a locally compact
Hausdorff group is strict if and only if its range is closed. -/
@[to_additive /-- A continuous additive homomorphism from a locally compact σ-compact additive
group to a locally compact Hausdorff additive group is strict if and only if its range is
closed. -/]
theorem isStrictMap_iff_isClosed_range [LocallyCompactSpace G] [SigmaCompactSpace G]
    [LocallyCompactSpace H] [T2Space H] (hf : Continuous f) :
    IsStrictMap f ↔ IsClosed (Set.range f) :=
  ⟨isClosed_range_of_isStrictMap, isStrictMap_of_sigmaCompact_of_isClosed_range hf⟩

omit [IsTopologicalGroup H] in
/-- A strict homomorphism with closed range and compact kernel is a proper map. Neither group has to
be locally compact or Hausdorff. -/
@[to_additive /-- A strict additive homomorphism with closed range and compact kernel is a proper
map. Neither group has to be locally compact or Hausdorff. -/]
theorem isProperMap_of_isStrictMap_of_isClosed_range (hf : IsStrictMap f)
    (hr : IsClosed (Set.range f)) (hk : IsCompact (f.ker : Set G)) : IsProperMap f := by
  -- `f` is the proper projection onto `G ⧸ ker f` followed by the closed embedding `kerLift f`.
  rw [← TauCeti.QuotientGroup.range_kerLift] at hr
  rw [← TauCeti.QuotientGroup.kerLift_comp_mk f]
  exact (IsClosedEmbedding.isProperMap
    ⟨MonoidHom.isStrictMap_iff_isEmbedding_kerLift.mp hf, hr⟩).comp
      (QuotientGroup.isProperMap_mk_of_isCompact hk)

/-- A homomorphism from a weakly locally compact group to a `T₀` group is a proper map if and only
if it is strict and its kernel is compact. -/
@[to_additive /-- An additive homomorphism from a weakly locally compact additive group to a `T₀`
additive group is a proper map if and only if it is strict and its kernel is compact. -/]
theorem isProperMap_iff_isStrictMap_and_isCompact_ker [WeaklyLocallyCompactSpace G]
    [T0Space H] : IsProperMap f ↔ IsStrictMap f ∧ IsCompact (f.ker : Set G) := by
  refine ⟨fun hf ↦ ⟨hf.isClosedMap.isStrictMap hf.continuous, ?_⟩, fun ⟨hf, hk⟩ ↦
    isProperMap_of_isStrictMap_of_isClosed_range hf (isClosed_range_of_isStrictMap hf) hk⟩
  rw [coe_ker]
  exact hf.isCompact_preimage isCompact_singleton

omit [IsTopologicalGroup H] in
/-- A quotient homomorphism of topological groups is a proper map if and only if its kernel is
compact. Neither group has to be locally compact or Hausdorff. -/
@[to_additive /-- A quotient homomorphism of topological additive groups is a proper map if and only
if its kernel is compact. Neither group has to be locally compact or Hausdorff. -/]
theorem isProperMap_iff_isCompact_ker (hf : IsQuotientMap f) :
    IsProperMap f ↔ IsCompact (f.ker : Set G) := by
  refine ⟨fun h ↦ ?_, isProperMap_of_isStrictMap_of_isClosed_range hf.isStrictMap
    (hf.surjective.range_eq ▸ isClosed_univ)⟩
  rw [coe_ker]
  exact h.isCompact_preimage isCompact_singleton

/-- Let `j : N → G` be a continuous homomorphism whose range has finite index. A continuous
homomorphism `f` from `G` is a proper map if `f ∘ j` is, because `G` is the union of finitely many
cosets of the range of `j`. -/
@[to_additive /-- Let `j : N → G` be a continuous additive homomorphism whose range has finite
index. A continuous additive homomorphism `f` from `G` is a proper map if `f ∘ j` is, because `G` is
the union of finitely many cosets of the range of `j`. -/]
theorem isProperMap_of_comp_of_finiteIndex {N G H : Type*} [Group N] [Group G] [Group H]
    [TopologicalSpace N] [TopologicalSpace G] [TopologicalSpace H]
    [SeparatelyContinuousMul G] [SeparatelyContinuousMul H] {j : N →* G} [j.range.FiniteIndex]
    {f : G →* H} (hj : Continuous j) (hf : Continuous f) (h : IsProperMap (f.comp j)) :
    IsProperMap f := by
  let _ : TopologicalSpace (G ⧸ j.range) := ⊥
  have : DiscreteTopology (G ⧸ j.range) := ⟨rfl⟩
  -- `(q, n) ↦ q.out * j n` maps the product of the finite discrete space `G ⧸ j.range` with `N`
  -- onto `G`, and its composite with `f` is proper.
  refine isProperMap_of_comp_of_surj (f := fun p : (G ⧸ j.range) × N ↦ p.1.out * j p.2)
    (continuous_prod_of_discrete_left.2 fun q ↦ hj.const_mul q.out) hf ?_ fun g ↦ ?_
  · let e : (G ⧸ j.range) × H ≃ₜ (G ⧸ j.range) × H :=
      .prodShear (.refl _) (fun q ↦ Equiv.mulLeft (f q.out))
        (continuous_prod_of_discrete_left.2 fun q ↦ continuous_const_mul (f q.out))
        (continuous_prod_of_discrete_left.2 fun q ↦ continuous_const_mul (f q.out)⁻¹)
    convert isProperMap_snd_of_compactSpace.comp
      (e.isProperMap.comp ((Homeomorph.refl (G ⧸ j.range)).isProperMap.prodMap h)) using 1
    exact funext fun p ↦ map_mul f _ _
  · obtain ⟨n, hn⟩ := QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : G ⧸ j.range))
    exact ⟨(g, n), by simp [hn]⟩

/-- Let `j : N → G` be a continuous homomorphism whose range is cocompact. A continuous homomorphism
`f` from `G` is a proper map if `f ∘ j` is. None of the groups has to be locally compact or
Hausdorff. -/
@[to_additive /-- Let `j : N → G` be a continuous additive homomorphism whose range is cocompact. A
continuous additive homomorphism `f` from `G` is a proper map if `f ∘ j` is. None of the groups has
to be locally compact or Hausdorff. -/]
theorem isProperMap_of_comp_of_compactSpace_quotient {N G H : Type*} [Group N] [Group G] [Group H]
    [TopologicalSpace N] [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G]
    [ContinuousMul H] {j : N →* G} [CompactSpace (G ⧸ j.range)] {f : G →* H} (hj : Continuous j)
    (hf : Continuous f) (h : IsProperMap (f.comp j)) : IsProperMap f := by
  refine isProperMap_iff_ultrafilter.2 ⟨hf, fun 𝒰 y hy ↦ ?_⟩
  obtain ⟨q, -, hq⟩ := isCompact_univ.ultrafilter_le_nhds
    (𝒰.map ((↑) : G → G ⧸ j.range)) (by simp)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rw [Ultrafilter.coe_map] at hq
  -- an ultrafilter on `G × N` which lies over `𝒰` along `(u, n) ↦ u` and tends to `g` along
  -- `(u, n) ↦ u * (j n)⁻¹`
  let ℱ : Filter (G × N) := comap (fun p ↦ p.1 * (j p.2)⁻¹) (𝓝 g) ⊓ comap Prod.fst 𝒰
  have hℱ : ℱ.NeBot := by
    refine ((basis_sets _).comap _ |>.inf ((basis_sets _).comap _)).neBot_iff.2 ?_
    rintro ⟨V, U⟩ ⟨hV, hU⟩
    obtain ⟨u, hu, v, hv, hvu⟩ := 𝒰.nonempty_of_mem (inter_mem hU
      (mem_map.1 (hq (QuotientGroup.isOpenMap_coe.image_mem_nhds hV))))
    obtain ⟨n, hn⟩ := QuotientGroup.eq.1 hvu
    exact ⟨(u, n), by simpa [hn] using hv, hu⟩
  let 𝒱 := Ultrafilter.of ℱ
  have h1 : Tendsto (fun p : G × N ↦ p.1 * (j p.2)⁻¹) 𝒱 (𝓝 g) :=
    tendsto_comap.mono_left ((Ultrafilter.of_le ℱ).trans inf_le_left)
  have h2 : Tendsto Prod.fst (𝒱 : Filter (G × N)) 𝒰 :=
    tendsto_comap.mono_left ((Ultrafilter.of_le ℱ).trans inf_le_right)
  -- so `f (j n)` tends to `(f g)⁻¹ * y`, and `n` converges
  have h3 : Tendsto (f.comp j) (𝒱.map Prod.snd) (𝓝 (f g⁻¹ * y)) := by
    rw [Ultrafilter.coe_map, tendsto_map'_iff]
    refine (((hf.tendsto _).comp h1.inv).mul (hy.comp h2)).congr fun p ↦ ?_
    simp
  obtain ⟨n, hn, hn'⟩ := (isProperMap_iff_ultrafilter.1 h).2 h3
  rw [Ultrafilter.coe_map] at hn'
  refine ⟨g * j n, by simpa using congrArg (f g * ·) hn, ?_⟩
  have h4 : Tendsto Prod.fst (𝒱 : Filter (G × N)) (𝓝 (g * j n)) :=
    (h1.mul ((hj.tendsto n).comp (tendsto_map.mono_right hn'))).congr fun p ↦ by simp
  have h5 : 𝒱.map Prod.fst = 𝒰 := Ultrafilter.eq_of_le <| by
    rwa [Ultrafilter.coe_map, map_le_iff_le_comap, ← tendsto_iff_comap]
  rwa [← h5, Ultrafilter.coe_map, map_le_iff_le_comap, ← tendsto_iff_comap]

end MonoidHom

namespace Subgroup

/-- **Closedness of a product with a normal subgroup.** Let `Z` be a closed subgroup of a
topological group `G` and `A` a normal subgroup. If some continuous homomorphism that is trivial on
`Z` restricts to a proper map on `A`, then `Z A` is closed. -/
@[to_additive /-- **Closedness of a sum with a normal subgroup.** Let `Z` be a closed subgroup of an
additive topological group `G` and `A` a normal subgroup. If some continuous homomorphism that is
trivial on `Z` restricts to a proper map on `A`, then `Z + A` is closed. -/]
theorem isClosed_sup_of_isProperMap {G M : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulOneClass M] [TopologicalSpace M] {Z A : Subgroup G} [A.Normal]
    (hZ : IsClosed (Z : Set G)) {π : G →* M} (hπ : Continuous π) (hZπ : Z ≤ π.ker)
    (hAπ : IsProperMap fun a : A ↦ π a) : IsClosed (↑(Z ⊔ A) : Set G) := by
  -- `(g, a) ↦ (g, π a)` is a closed map on `G × A`, and `Z A` is the preimage under `g ↦ (g, π g)`
  -- of the image of the closed set of all `(g, a)` with `g a⁻¹ ∈ Z`.
  have hC : IsClosed {p : G × A | p.1 * (p.2 : G)⁻¹ ∈ Z} := hZ.preimage (by fun_prop)
  convert ((isProperMap_id.prodMap hAπ).isClosedMap _ hC).preimage
    (continuous_id.prodMk hπ) using 1
  ext g
  rw [SetLike.mem_coe, mem_sup_of_normal_right]
  constructor
  · rintro ⟨z, hz, a, ha, rfl⟩
    exact ⟨(z * a, ⟨a, ha⟩), by simpa using hz, by simp [MonoidHom.mem_ker.1 (hZπ hz)]⟩
  · rintro ⟨⟨_, a⟩, hp, h⟩
    obtain rfl := congrArg Prod.fst h
    exact ⟨_, hp, a, a.property, inv_mul_cancel_right _ _⟩

end Subgroup

namespace TopologicalGroup

variable {A B C : Type*} [Group A] [Group B] [Group C] [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace C] [ContinuousMul B] {φ : A →* B} {ψ : B →* C}

/-- A pair of homomorphisms `A → B → C` is a strict short exact sequence of topological groups if
and only if `φ` is an injective strict homomorphism with closed range, `ψ` is a surjective strict
homomorphism, and the kernel of `ψ` is the range of `φ`. -/
@[to_additive TopologicalAddGroup.isSES_iff /-- A pair of additive homomorphisms `A → B → C` is a
strict short exact sequence of topological additive groups if and only if `φ` is an injective
strict homomorphism with closed range, `ψ` is a surjective strict homomorphism, and the kernel of
`ψ` is the range of `φ`. -/]
theorem isSES_iff :
    IsSES φ ψ ↔ (IsStrictMap φ ∧ Function.Injective φ ∧ IsClosed (range φ)) ∧
      (IsStrictMap ψ ∧ Function.Surjective ψ) ∧ ψ.ker = φ.range := by
  have h : IsSES φ ψ ↔ IsClosedEmbedding φ ∧ IsOpenQuotientMap ψ ∧ Function.MulExact φ ψ :=
    ⟨fun h ↦ ⟨h.isClosedEmbedding, h.isOpenQuotientMap, h.mulExact⟩,
      fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩
  rw [h, isClosedEmbedding_iff, isEmbedding_iff_isStrictMap_injective,
    MonoidHom.isOpenQuotientMap_iff_isQuotientMap, isQuotientMap_iff_isStrictMap_surjective,
    MonoidHom.mulExact_iff]
  simp only [and_assoc]

end TopologicalGroup
