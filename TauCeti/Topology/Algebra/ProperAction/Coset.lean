/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ProperAction.Basic
import TauCeti.Topology.Algebra.Group.Cocompact
import TauCeti.Topology.Algebra.GroupAction.Transitive

/-!
# The action of a topological group on the cosets of a compact subgroup

Let `K` be a compact subgroup of a topological group `G`. The action of `G` on `G ⧸ K` by left
translation is proper (`QuotientGroup.properSMul_of_isCompact`): it is transitive, and the orbit map
of the coset `K` is the projection `G → G ⧸ K`, which is proper. The stabilizer of the coset `g K`
is `g K g⁻¹` (`TauCeti.stabilizer_quotientGroup_mk K g`), for any subgroup `K`.

Consequently an action for which some orbit map `g ↦ g • x` is a quotient map onto the whole space
is proper as soon as the stabilizer of `x` is compact
(`Topology.IsQuotientMap.properSMul_of_isCompact_stabilizer`).

A subgroup `N` of `G` may act properly on `G ⧸ K` even if `K` is not compact. This holds when
`G = N K`, the intersection `N ∩ K` is compact and the open mapping theorem applies to the orbit map
`N → G ⧸ K` (`QuotientGroup.properSMul_of_mul_eq_univ_of_isCompact_inf`): then `G ⧸ K` is the
quotient of `N` by `N ∩ K`. An example is `G = ℝ × ℝ` with `K = 0 × ℝ` and `N` a line other than
`K`.

The condition `G = N K` is not needed if `N` is the kernel of a continuous homomorphism `f : G → A`
which is a proper map on `K` (`QuotientGroup.properSMul_ker_of_isProperMap`). If `n y k` and `y`
stay in compact sets, for `n ∈ N`, `y ∈ G` and `k ∈ K`, then so does `f k = f (y⁻¹ (n y k))`, and
hence also `k` and `n`. Here `G` can be any topological group.
-/

public section

namespace QuotientGroup

variable {G : Type*} [Group G] {K : Subgroup G}

/-- **A topological group acts properly on the cosets of a compact subgroup.** -/
theorem properSMul_of_isCompact [TopologicalSpace G] [IsTopologicalGroup G]
    (hK : IsCompact (K : Set G)) : ProperSMul G (G ⧸ K) :=
  MulAction.properSMul_of_proper_orbitMap (x := ((1 : G) : G ⧸ K)) <| by
    simpa only [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one] using
      isProperMap_mk_of_isCompact hK

end QuotientGroup

open Topology in
/-- **Homogeneous spaces with compact stabilizer.** If the orbit map `g ↦ g • x` of a topological
group `G` is a quotient map onto `X` and the stabilizer of `x` is compact, then `G` acts properly on
`X`. -/
theorem Topology.IsQuotientMap.properSMul_of_isCompact_stabilizer {G X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X] [TopologicalSpace X] {x : X}
    (hq : IsQuotientMap fun g : G ↦ g • x)
    (hx : IsCompact (MulAction.stabilizer G x : Set G)) : ProperSMul G X := by
  have := hq.continuousSMul
  have := (MulAction.isPretransitive_iff_base (G := G) x).2 hq.surjective
  have h (a b : G) : b • x = a • x ↔ a⁻¹ * b ∈ MulAction.stabilizer G x := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
  refine MulAction.properSMul_of_proper_orbitMap (x := x) ?_
  convert (hq.quotientGroupHomeomorph h).isProperMap.comp
    (QuotientGroup.isProperMap_mk_of_isCompact hx) using 1
  ext g
  simp

open MulAction in
open scoped Pointwise in
/-- **Proper actions of a complementary subgroup.** Let `N` and `K` be subgroups of a topological
group `G` with `N K = G` and `N ∩ K` compact. Suppose that `N` is σ-compact and that `G ⧸ K` is a
Hausdorff Baire space; the second condition holds if `G` is locally compact and `K` is closed. Then
`N` acts properly on `G ⧸ K`. -/
theorem QuotientGroup.properSMul_of_mul_eq_univ_of_isCompact_inf {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {N K : Subgroup G} [SigmaCompactSpace N]
    [BaireSpace (G ⧸ K)] [T2Space (G ⧸ K)] (h : (N : Set G) * (K : Set G) = Set.univ)
    (hNK : IsCompact ((N ⊓ K : Subgroup G) : Set G)) : ProperSMul N (G ⧸ K) := by
  have : IsPretransitive N (G ⧸ K) := by
    refine (isPretransitive_iff_base ((1 : G) : G ⧸ K)).2 (QuotientGroup.mk_surjective.forall.2 ?_)
    intro g
    obtain ⟨n, hn, k, hk, rfl⟩ := Set.mem_mul.1 (h ▸ Set.mem_univ g)
    exact ⟨⟨n, hn⟩, by simp [Subgroup.smul_def, QuotientGroup.mk_mul_of_mem n hk]⟩
  refine (TauCeti.isOpenQuotientMap_smul_of_sigmaCompact (G := N)
    ((1 : G) : G ⧸ K)).isQuotientMap.properSMul_of_isCompact_stabilizer ?_
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  convert hNK
  ext n
  simp [Subgroup.smul_def, and_comm]

open Filter Topology in
/-- **The kernel of a homomorphism that is proper on a subgroup acts properly on the cosets.** Let
`f : G → A` be a continuous homomorphism from a topological group and let `L` be a subgroup of `G`
such that `f` is a proper map on `L`. Then the kernel of `f` acts properly on `G ⧸ L`. Here `L` need
not be compact or closed, `f` need not be surjective on `L`, and `G` need not be locally compact. No
compatibility of the topology of `A` with its multiplication is used. -/
theorem QuotientGroup.properSMul_ker_of_isProperMap {G A : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group A] [TopologicalSpace A] {f : G →* A} {L : Subgroup G}
    (hf : Continuous f) (hL : IsProperMap fun l : L ↦ f l) :
    ProperSMul f.ker (G ⧸ L) := by
  refine properSMul_iff_continuousSMul_ultrafilter_tendsto.2 ⟨inferInstance, fun 𝒰 p q h𝒰 ↦ ?_⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
  rw [nhds_prod_eq, tendsto_prod_iff'] at h𝒰
  -- An ultrafilter on the triples `(n, y, l)` which lies over `𝒰` along `(n, y, l) ↦ (n, y L)`,
  -- such that `n y l` tends to `a` and `y` tends to `b`.
  let ℱ : Filter (f.ker × G × L) := comap (fun t ↦ (t.1, (t.2.1 : G ⧸ L))) 𝒰 ⊓
    comap (fun t ↦ ((t.1 : G) * t.2.1 * t.2.2, t.2.1)) (𝓝 a ×ˢ 𝓝 b)
  have hℱ : ℱ.NeBot := by
    refine ((basis_sets _).comap _ |>.inf
      (((basis_sets _).prod (basis_sets _)).comap _)).neBot_iff.2 ?_
    rintro ⟨U, V, W⟩ ⟨hU, hV, hW⟩
    obtain ⟨⟨n, _⟩, ⟨hn, x, hx, hxn⟩, y, hy, rfl⟩ := 𝒰.nonempty_of_mem (inter_mem (inter_mem hU
      (h𝒰.1 (QuotientGroup.isOpenMap_coe.image_mem_nhds hV)))
        (h𝒰.2 (QuotientGroup.isOpenMap_coe.image_mem_nhds hW)))
    have hl : ((n : G) * y)⁻¹ * x ∈ L := QuotientGroup.eq.1 hxn.symm
    exact ⟨(n, y, ⟨_, hl⟩), hn, by simpa [mul_assoc] using hx, hy⟩
  let 𝒱 := Ultrafilter.of ℱ
  have h1 : Tendsto (fun t : f.ker × G × L ↦ (t.1, (t.2.1 : G ⧸ L))) 𝒱 𝒰 :=
    tendsto_comap.mono_left ((Ultrafilter.of_le ℱ).trans inf_le_left)
  have h2 : Tendsto (fun t : f.ker × G × L ↦ ((t.1 : G) * t.2.1 * t.2.2, t.2.1)) 𝒱
      (𝓝 a ×ˢ 𝓝 b) :=
    tendsto_comap.mono_left ((Ultrafilter.of_le ℱ).trans inf_le_right)
  rw [tendsto_prod_iff'] at h2
  obtain ⟨h2, h3⟩ := h2
  -- So `f l = f (y⁻¹ (n y l))` tends to `f (b⁻¹ a)`, and `l` converges.
  have h4 : Tendsto (fun l : L ↦ f l) (𝒱.map fun t ↦ t.2.2) (𝓝 (f (b⁻¹ * a))) := by
    rw [Ultrafilter.coe_map, tendsto_map'_iff]
    refine ((hf.tendsto _).comp (h3.inv.mul h2)).congr fun t ↦ ?_
    simp [f.mem_ker.1 t.1.property]
  obtain ⟨l, hl, hl'⟩ := (isProperMap_iff_ultrafilter.1 hL).2 h4
  rw [Ultrafilter.coe_map] at hl'
  have hker : a * (l : G)⁻¹ * b⁻¹ ∈ f.ker := by simp [MonoidHom.mem_ker, hl]
  refine ⟨⟨_, hker⟩, ?_, ?_⟩
  · simp [Subgroup.smul_def]
  · -- The limit of `n = (n y l) l⁻¹ y⁻¹` along `𝒱` is its limit along `𝒰`.
    have h5 : Tendsto (fun t : f.ker × G × L ↦ t.1) 𝒱 (𝓝 ⟨_, hker⟩) := by
      refine tendsto_subtype_rng.2 ((h2.mul ((continuous_subtypeVal.tendsto l).comp
        (tendsto_map.mono_right hl')).inv).mul h3.inv |>.congr fun t ↦ ?_)
      simp
    have h6 : 𝒱.map (fun t ↦ (t.1, (t.2.1 : G ⧸ L))) = 𝒰 := Ultrafilter.eq_of_le h1
    rw [← h6, Ultrafilter.coe_map, tendsto_map'_iff]
    exact h5
