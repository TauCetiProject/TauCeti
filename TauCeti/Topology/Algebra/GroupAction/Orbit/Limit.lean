/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupAction.Quotient
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Recovering a space from its orbit spaces by small subgroups

Let a topological group `G` act on a space `X`, and let `H i` be a family of subgroups of `G`. This
file compares `X` with the compatible families of points of the orbit spaces `X ⧸ H i`:

* a compatible family of orbits comes from a point of `X` when the family of subgroups is monotone
  and codirected, all `H i` are open and one of them is compact. This uses no topology on `X`
  (`TauCeti.MulAction.exists_forall_mk_eq`);
* the topology of `X` is induced from the orbit spaces when the action is continuous and every
  neighbourhood of `1` contains some `H i`, without any compactness
  (`TauCeti.MulAction.isInducing_pi_mk`). In particular a map to `X` is continuous exactly when its
  composites with the projections to all `X ⧸ H i` are.

The space `X` need not be Hausdorff. Two points with the same orbits are inseparable, so the T0
axiom is what makes the point above a compatible family unique.

For the right translation action of `H i` on `X = G` the orbit spaces are the coset spaces
`G ⧸ H i`; see `TauCeti.Topology.Algebra.Group.OpenSubgroup.Limit`. The orbit spaces are organised
into a functor to `TopCat` in `TauCeti.Topology.Algebra.GroupAction.LevelTower.Basic`.

## Main results

* `TauCeti.MulAction.isInducing_pi_mk`, `TauCeti.MulAction.continuous_iff_forall_continuous_mk`:
  the topology of `X` in terms of the orbit spaces. If `X` is T0, the inducing map to their product
  is an embedding (`Topology.IsInducing.isEmbedding`).
* `TauCeti.MulAction.inseparable_of_forall_mk_eq`: points with the same orbits are inseparable.
* `TauCeti.MulAction.exists_forall_mk_eq`: a compatible family of orbits comes from a point.
* `TauCeti.MulAction.existsUnique_continuousMap_forall_mk_eq`: a compatible family of continuous
  maps to the orbit spaces comes from a unique continuous map to `X`.

## References

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343 (2017), Lemma 10.13 and its proof: a
  torsor for a locally profinite group is the limit of its quotients by the open subgroups.
  `TauCeti.MulAction.exists_forall_mk_eq` and
  `TauCeti.MulAction.existsUnique_continuousMap_forall_mk_eq` are the corresponding statements for a
  group acting on a topological space.
* L. Ribes, P. Zalesskii, *Profinite Groups*, Proposition 1.1.4, for the directed intersection of
  closed subsets of a compact set in the proof of `TauCeti.MulAction.exists_forall_mk_eq`, in the
  case of inverse limits of compact spaces.
-/

public section

open Topology

namespace TauCeti

namespace MulAction

variable {G X ι : Type*} [Group G] [TopologicalSpace G] [MulAction G X] {H : ι → Subgroup G}

section Points

variable [TopologicalSpace X]

/-- **The topology of `X` is induced from the orbit spaces.** For a continuous action of `G` on `X`
and a family of subgroups `H i`, every neighbourhood of `1` containing one of them, the map from `X`
to the product of the orbit spaces `X ⧸ H i` is inducing. If `X` is T0 it is an embedding, by
`Topology.IsInducing.isEmbedding`. -/
theorem isInducing_pi_mk (hbasis : ∀ s ∈ 𝓝 (1 : G), ∃ i, (H i : Set G) ⊆ s) [ContinuousSMul G X] :
    IsInducing fun (x : X) i ↦ (Quotient.mk _ x : MulAction.orbitRel.Quotient (H i) X) := by
  refine isInducing_iff_nhds.2 fun x ↦ le_antisymm ?_ fun U hU ↦ ?_
  · exact (continuous_pi fun i ↦ continuous_quot_mk).continuousAt.tendsto.le_comap
  have hU' : (fun p : G × X ↦ p.1 • p.2) ⁻¹' U ∈ 𝓝 ((1 : G), x) :=
    continuous_smul.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨s, hs, W, hW, hsW⟩ := mem_nhds_prod_iff.1 hU'
  obtain ⟨i, hi⟩ := hbasis s hs
  have hopen : IsOpenMap (Quotient.mk (MulAction.orbitRel (H i) X)) :=
    MulAction.isOpenQuotientMap_quotientMk.isOpenMap
  refine Filter.mem_comap.2 ⟨_, (continuous_apply i).continuousAt.preimage_mem_nhds
    (hopen.image_mem_nhds hW), ?_⟩
  rintro y ⟨w, hw, hwy⟩
  obtain ⟨g, rfl⟩ := Quotient.exact hwy.symm
  exact hsW (Set.mk_mem_prod (hi g.property) hw)

/-- **Points with the same orbit at every level are inseparable**, for a continuous action of `G`
and a family of subgroups `H i` such that every neighbourhood of `1` contains one of them. -/
theorem inseparable_of_forall_mk_eq (hbasis : ∀ s ∈ 𝓝 (1 : G), ∃ i, (H i : Set G) ⊆ s)
    [ContinuousSMul G X] {x y : X}
    (h : ∀ i, (Quotient.mk _ x : MulAction.orbitRel.Quotient (H i) X) = Quotient.mk _ y) :
    Inseparable x y :=
  (isInducing_pi_mk hbasis).inseparable_iff.1 (.of_eq (funext h))

/-- **Continuity is detected on the orbit spaces.** For a continuous action of `G` on `X` and a
family of subgroups `H i`, every neighbourhood of `1` containing one of them, a map to `X` is
continuous exactly when all its composites with the projections `X → X ⧸ H i` are. -/
theorem continuous_iff_forall_continuous_mk
    (hbasis : ∀ s ∈ 𝓝 (1 : G), ∃ i, (H i : Set G) ⊆ s) [ContinuousSMul G X]
    {S : Type*} [TopologicalSpace S] {f : S → X} :
    Continuous f ↔
      ∀ i, Continuous fun s ↦ (Quotient.mk _ (f s) : MulAction.orbitRel.Quotient (H i) X) :=
  (isInducing_pi_mk hbasis).continuous_iff.trans continuous_pi_iff

end Points

variable [Preorder ι] [IsCodirectedOrder ι]

/-- **A compatible family of orbits comes from a point.** Let the multiplication of `G` be
separately continuous, and let `H` be a monotone codirected family of open subgroups of `G`, at
least one of them compact. Then every family of orbits `φ i ∈ X ⧸ H i` compatible with the
projections is the family of orbits of some point of `X`. There is no topology on `X`. -/
theorem exists_forall_mk_eq [SeparatelyContinuousMul G] (hmono : Monotone H)
    (hopen : ∀ i, IsOpen (H i : Set G)) {i₀ : ι} (hcomp : IsCompact (H i₀ : Set G))
    (φ : ∀ i, MulAction.orbitRel.Quotient (H i) X)
    (hφ : ∀ ⦃i j⦄ (hij : i ≤ j),
      Setoid.map_of_le (orbitRel_le_of_subgroup_le (hmono hij)) (φ i) = φ j) :
    ∃ x : X, ∀ i, Quotient.mk _ x = φ i := by
  obtain ⟨x₀, hx₀⟩ := Quotient.exists_rep (φ i₀)
  have hmap {i j : ι} (hij : i ≤ j) {x : X} (hx : Quotient.mk _ x = φ i) :
      Quotient.mk _ x = φ j := by
    rw [← hφ hij, ← hx]
    exact (Setoid.map_of_le_mk _ x).symm
  -- The elements of `H i₀` which move `x₀` into the orbit prescribed at the level `i`.
  let S (i : Set.Iic i₀) : Set G := {g | Quotient.mk _ (g • x₀) = φ i} ∩ H i₀
  have hclosed (i : ι) : IsClosed {g : G | Quotient.mk _ (g • x₀) = φ i} := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun g hg ↦ ?_)
    have hnhds : (· * g⁻¹) ⁻¹' (H i : Set G) ∈ 𝓝 g :=
      ((hopen i).preimage (continuous_mul_const _)).mem_nhds (by simp)
    refine Filter.mem_of_superset hnhds fun k hk hkφ ↦ hg (.trans ?_ hkφ)
    exact quotientMk_eq_quotientMk_iff_exists_smul_eq.2
      ⟨⟨k * g⁻¹, hk⟩, by simp [Subgroup.smul_def, smul_smul]⟩
  have hne (i : Set.Iic i₀) : (S i).Nonempty := by
    obtain ⟨y, hy⟩ := Quotient.exists_rep (φ i)
    obtain ⟨g, hg⟩ := Quotient.exact ((hmap i.property hy).trans hx₀.symm)
    exact ⟨g, (congrArg _ hg).trans hy, g.property⟩
  have hdir : Directed (· ⊇ ·) S := by
    intro i j
    obtain ⟨k, hki, hkj⟩ := exists_le_le (i : ι) j
    exact ⟨⟨k, hki.trans i.property⟩, fun g hg ↦ ⟨hmap hki hg.1, hg.2⟩,
      fun g hg ↦ ⟨hmap hkj hg.1, hg.2⟩⟩
  have : Nonempty (Set.Iic i₀) := ⟨⟨i₀, le_rfl⟩⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S hdir hne
    (fun i ↦ hcomp.inter_left (hclosed i))
    (fun i ↦ (hclosed i).inter ((H i₀).isClosed_of_isOpen (hopen i₀)))
  refine ⟨g • x₀, fun i ↦ ?_⟩
  obtain ⟨k, hki, hk₀⟩ := exists_le_le i i₀
  exact hmap hki (Set.mem_iInter.1 hg ⟨k, hk₀⟩).1

variable [TopologicalSpace X]

/-- **The universal property of the tower of orbit spaces.** Let `G` have separately continuous
multiplication and act continuously on a T0 space `X`, and let `H` be a monotone codirected family
of open subgroups of `G`, at least one of them compact, such that every neighbourhood of `1`
contains one. Then every compatible family of continuous maps `φ i : S → X ⧸ H i` comes from a
unique continuous map `S → X`. -/
theorem existsUnique_continuousMap_forall_mk_eq [SeparatelyContinuousMul G] [ContinuousSMul G X]
    [T0Space X] (hmono : Monotone H) (hopen : ∀ i, IsOpen (H i : Set G)) {i₀ : ι}
    (hcomp : IsCompact (H i₀ : Set G)) (hbasis : ∀ s ∈ 𝓝 (1 : G), ∃ i, (H i : Set G) ⊆ s)
    {S : Type*} [TopologicalSpace S] (φ : ∀ i, C(S, MulAction.orbitRel.Quotient (H i) X))
    (hφ : ∀ ⦃i j⦄ (hij : i ≤ j) (s : S),
      Setoid.map_of_le (orbitRel_le_of_subgroup_le (hmono hij)) (φ i s) = φ j s) :
    ∃! f : C(S, X), ∀ i s, Quotient.mk _ (f s) = φ i s := by
  choose f hf using fun s ↦
    exists_forall_mk_eq hmono hopen hcomp (φ · s) fun _ _ hij ↦ hφ hij s
  refine ⟨⟨f, (continuous_iff_forall_continuous_mk hbasis).2 fun i ↦ ?_⟩, fun i s ↦ hf s i,
    fun f' hf' ↦ ?_⟩
  · simpa only [hf] using (φ i).continuous
  · ext s
    exact (inseparable_of_forall_mk_eq hbasis fun i ↦ (hf' i s).trans (hf s i).symm).eq

end MulAction

end TauCeti
