/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.AllDegrees
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Sylow
import TauCeti.GroupTheory.Index.Basic

/-!
# Reduction of cohomology membership to normal steps of prime index

Let `G` be a topological group, `W ◁ G` an open normal subgroup of finite index, and `S` a
subgroup of a continuous cohomology group of `G` with coefficients in `M`. If `x` vanishes on `W`,
and whenever `x - s` (`s ∈ S`) vanishes on `V` for `W ≤ V ≤ U` with `V` normal of prime index in
`U` there is `s' ∈ S` with `x - s'` vanishing on `U`, then `x ∈ S`. The proof climbs a chain of
`l`-subgroups of `G ⧸ W` for each prime `l` dividing the order of `x` modulo `S`, using
`cor ∘ res = [G : U]` and Sylow's theorem.

## Main results

* `TauCeti.ContCohomology.mem_of_prime_step_of_index_smul_eq_zero`: abstract Sylow-climbing
  reduction to normal steps of prime index.
* `TauCeti.ContCohomology.mem_H1_of_prime_step`: prime-index step reduction in explicit `H¹`.
* `TauCeti.ContCohomology.mem_H2_of_prime_step`: prime-index step reduction in explicit `H²`.
* `TauCeti.ContinuousCohomology.mem_of_prime_step`: prime-index step reduction in
  `continuousCohomology n` for every degree `n`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/ClassField/GaloisCohomology/ShapiroCorestriction.lean`
(`New.DiscreteModule.mem_of_prime_step`).
-/

public section

open Subgroup

namespace TauCeti.ContCohomology

section Abstract
variable {G : Type*} [Group G] {A : Type*} [AddCommGroup A]

/-- **Sylow reduction to normal steps of prime index.** If `P U y` implies `[G : U] • y = 0`,
`P W x` holds for a normal finite-index subgroup `W ◁ G`, and vanishing of `x - s` (`s ∈ S`) lifts
across every normal step `W ≤ V ≤ U` of prime index, then `x ∈ S`. -/
theorem mem_of_prime_step_of_index_smul_eq_zero
    (P : Subgroup G → A → Prop) (S : AddSubgroup A) {x : A}
    {W : Subgroup G} [W.Normal] [W.FiniteIndex] (hW : P W x)
    (h_kills : ∀ U : Subgroup G, W ≤ U → ∀ y : A, P U y → U.index • y = 0)
    (h_step : ∀ U V : Subgroup G, W ≤ V → V ≤ U → (V.subgroupOf U).Normal →
      (V.relIndex U).Prime → ∀ s ∈ S, P V (x - s) → ∃ s' ∈ S, P U (x - s')) : x ∈ S := by
  suffices addOrderOf (QuotientAddGroup.mk' S x) = 1 by simpa using this
  refine (addOrderOf (QuotientAddGroup.mk' S x)).eq_one_iff_not_exists_prime_dvd.mpr
    fun l hl hdvd => ?_
  let q := QuotientGroup.mk' W
  let Good : Set (Subgroup (G ⧸ W)) :=
    {L | ∃ n : ℕ, (∃ s ∈ S, P (L.comap q) (x - s)) ∧ Nat.card L = l ^ n}
  have hW_bot : P ((⊥ : Subgroup (G ⧸ W)).comap q) (x - 0) := by
    rwa [MonoidHom.comap_bot, QuotientGroup.ker_mk', sub_zero]
  obtain ⟨K, ⟨n, ⟨s, hs, hK⟩, card_K⟩, K_max⟩ :=
    Good.toFinite.exists_maximal ⟨⊥, 0, ⟨0, S.zero_mem, hW_bot⟩, by simp⟩
  have h_kills_K : K.index • QuotientAddGroup.mk' S x = 0 := by
    have h_idx : (K.comap q).index = K.index :=
      Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective W)
    have hs0 : QuotientAddGroup.mk' S s = 0 := (QuotientAddGroup.eq_zero_iff s).mpr hs
    calc K.index • QuotientAddGroup.mk' S x
        = QuotientAddGroup.mk' S ((K.comap q).index • (x - s)) := by
            rw [map_nsmul, map_sub, hs0, sub_zero, h_idx]
      _ = 0 := by rw [h_kills _ (QuotientGroup.le_comap_mk' W K) _ hK, map_zero]
  have pow_dvd : l ^ (n + 1) ∣ Nat.card (G ⧸ W) :=
    calc l ^ (n + 1) = Nat.card K * l := by rw [pow_succ, card_K]
      _ ∣ Nat.card K * K.index :=
        mul_dvd_mul_left (Nat.card K) (hdvd.trans (addOrderOf_dvd_of_nsmul_eq_zero h_kills_K))
      _ = Nat.card (G ⧸ W) := K.card_mul_index
  obtain ⟨L, card_L, K_le⟩ := Sylow.exists_subgroup_card_pow_succ (hp := ⟨hl⟩) pow_dvd card_K
  have h_rel : K.relIndex L = l :=
    TauCeti.index_eq_of_natCard_eq_mul (pow_pos hl.pos n)
      ((Nat.card_congr (subgroupOfEquivOfLe K_le).toEquiv).trans card_K)
      (card_L.trans (pow_succ l n))
  have hK_norm : (K.subgroupOf L).Normal :=
    normal_of_index_eq_minFac_card (h_rel.trans (by simp [card_L, hl.pow_minFac]))
  have hV_norm : ((K.comap q).subgroupOf (L.comap q)).Normal :=
    hK_norm.comap (MonoidHom.subgroupComap q L)
  have hV_prime : ((K.comap q).relIndex (L.comap q)).Prime := by
    rwa [relIndex_comap, map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective W), h_rel]
  have hL_dies := h_step (L.comap q) (K.comap q) (QuotientGroup.le_comap_mk' W K)
    (comap_mono K_le) hV_norm hV_prime s hs hK
  exact hl.ne_one (h_rel.symm.trans (relIndex_eq_one.mpr (K_max ⟨n + 1, hL_dies, card_L⟩ K_le)))

end Abstract

section Explicit
variable {G M : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- **Reduction to normal steps of prime index in `H¹`.** -/
theorem mem_H1_of_prime_step (S : AddSubgroup (H1 G M)) {x : H1 G M}
    {W : Subgroup G} [W.Normal] (hW_open : IsOpen (W : Set G)) [W.FiniteIndex]
    (hW : explicitRes1 G M W x = 0)
    (h_step : ∀ U V : Subgroup G, W ≤ V → V ≤ U → (V.subgroupOf U).Normal →
      (V.relIndex U).Prime → ∀ s ∈ S, explicitRes1 G M V (x - s) = 0 →
        ∃ s' ∈ S, explicitRes1 G M U (x - s') = 0) : x ∈ S := by
  refine mem_of_prime_step_of_index_smul_eq_zero (fun U y => explicitRes1 G M U y = 0) S hW
    (fun U hWU y hy => ?_) h_step
  have _ : U.FiniteIndex := Subgroup.finiteIndex_of_le hWU
  rw [← explicitCor1_comp_res1 G M U (Subgroup.isOpen_mono hWU hW_open) y, hy, map_zero]

/-- **Reduction to normal steps of prime index in `H²`.** -/
theorem mem_H2_of_prime_step (S : AddSubgroup (H2 G M)) {x : H2 G M}
    {W : Subgroup G} [W.Normal] (hW_open : IsOpen (W : Set G)) [W.FiniteIndex]
    (hW : explicitRes2 G M W x = 0)
    (h_step : ∀ U V : Subgroup G, W ≤ V → V ≤ U → (V.subgroupOf U).Normal →
      (V.relIndex U).Prime → ∀ s ∈ S, explicitRes2 G M V (x - s) = 0 →
        ∃ s' ∈ S, explicitRes2 G M U (x - s') = 0) : x ∈ S := by
  refine mem_of_prime_step_of_index_smul_eq_zero (fun U y => explicitRes2 G M U y = 0) S hW
    (fun U hWU y hy => ?_) h_step
  have _ : U.FiniteIndex := Subgroup.finiteIndex_of_le hWU
  rw [← explicitCor2_comp_res2 G M U (Subgroup.isOpen_mono hWU hW_open) y, hy, map_zero]

end Explicit
end TauCeti.ContCohomology

namespace TauCeti.ContinuousCohomology
open TauCeti.ContCohomology
universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  {M : Type u} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- **Reduction to normal steps of prime index in every degree.** -/
theorem mem_of_prime_step (n : ℕ)
    (S : AddSubgroup (continuousCohomology n (ofDiscreteModule ℤ G M)))
    {x : continuousCohomology n (ofDiscreteModule ℤ G M)}
    {W : Subgroup G} [W.Normal] (hW_open : IsOpen (W : Set G)) [W.FiniteIndex]
    (hW : res W (ofDiscreteModule ℤ G M) n x = 0)
    (h_step : ∀ U V : Subgroup G, W ≤ V → V ≤ U → (V.subgroupOf U).Normal →
      (V.relIndex U).Prime → ∀ s ∈ S, res V (ofDiscreteModule ℤ G M) n (x - s) = 0 →
        ∃ s' ∈ S, res U (ofDiscreteModule ℤ G M) n (x - s') = 0) : x ∈ S := by
  refine mem_of_prime_step_of_index_smul_eq_zero
    (fun U y => res U (ofDiscreteModule ℤ G M) n y = 0) S hW (fun U hWU y hy => ?_) h_step
  have _ : U.FiniteIndex := Subgroup.finiteIndex_of_le hWU
  rw [← corestriction_res U M (Subgroup.isOpen_mono hWU hW_open) n y, hy]
  exact (corestriction U M (Subgroup.isOpen_mono hWU hW_open) n).hom.map_zero

end TauCeti.ContinuousCohomology
