/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.CompactSystem
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Topology.Order.Compact

import TauCeti.Order.CountableSupClosed
import TauCeti.Order.SupClosed

/-!
# Examples of compact systems, and projections along a compact system

The finite sets of a type form a compact system, and so do the closed intervals of a Hausdorff
space with a preorder for which they are compact. Compact systems on the summands of a sigma type
over a finite type give a compact system on the sigma type. The traces of the cylinders of
`Π n, E n` on a closed set form a compact system (`PiNat.isCompactSystem_cylinder_inter`).

If `q` is a compact system of `𝓚`, the projection `𝓧 × 𝓚 → 𝓧` commutes with the intersection of
a decreasing sequence of sets whose fibres belong to `q`
(`IsCompactSystem.fst_image_iInter_of_fiber`), in particular of a decreasing sequence of sets which
are each the union of a nonempty finite family of products `A ×ˢ K` with `K ∈ q`
(`IsCompactSystem.fst_image_iInter`). No condition is imposed on the sets `A`, and `𝓧` carries no
topology: this is the analogue for abstract pavings of the fact that the projection along a compact
space is a closed map.

If moreover the sets `A` belong to a family `p` which contains `∅` and is closed under binary
unions, the intersection of a nonempty countable family of such unions projects onto the
intersection of a nonempty countable family of sets of `p`
(`TauCeti.fst_image_mem_countableInfClosure`).

## References

* S. He, J. Wang and J. Yan, *Semimartingale theory and stochastic calculus*, CRC Press, 1992,
  equation (35.1) in the proof of Theorem 1.35.
* PlanetMath, *extending a capacity to a Cartesian product* and its proof, by user gel,
  https://planetmath.org/extendingacapacitytoacartesianproduct and
  https://planetmath.org/proofofextendingacapacitytoacartesianproduct, for the compactness argument
  on the fibres and for `TauCeti.fst_image_mem_countableInfClosure`.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: files
`BrownianMotion/Choquet/CompactSystem.lean` by Rémy Degenne, declarations `isCompactSystem_finite`,
`isCompactSystem_insert_empty_Icc`, `IsCompactSystem.univ_sigma` and
`IsCompactSystem.fst_image_iInter`, `BrownianMotion/Choquet/AnalyticSetPolish.lean` by Rémy
Degenne, declaration `PiNat.isCompactSystem_cylinder_inter`, and
`BrownianMotion/Choquet/Capacity.lean` by Rémy Degenne, with code by Yongxi Lin, declaration
`fst_image_mem_countableInfClosure`.
-/

public section

open Filter Set Topology

variable {𝓧 𝓚 : Type*} {p : Set (Set 𝓧)} {q : Set (Set 𝓚)}

namespace TauCeti

/-- The finite sets form a compact system. -/
theorem isCompactSystem_finite (𝓚 : Type*) : IsCompactSystem {t : Set 𝓚 | t.Finite} :=
  letI : TopologicalSpace 𝓚 := ⊥
  haveI : DiscreteTopology 𝓚 := ⟨rfl⟩
  (isCompactSystem_isCompact 𝓚).mono fun _ ht ↦ ht.isCompact

/-- In a Hausdorff space with a preorder whose closed intervals are compact, the closed intervals
form a compact system. -/
theorem isCompactSystem_Icc (α : Type*) [TopologicalSpace α] [T2Space α] [Preorder α]
    [CompactIccSpace α] : IsCompactSystem {t : Set α | ∃ a b, Icc a b = t} :=
  (isCompactSystem_isCompact α).mono fun _ ⟨_, _, h⟩ ↦ h ▸ isCompact_Icc

end TauCeti

namespace PiNat

/-- The intersections of the cylinders of `Π n, E n` with a closed set form a compact system. -/
theorem isCompactSystem_cylinder_inter {E : ℕ → Type*} [∀ n, TopologicalSpace (E n)]
    {S : Set (∀ n, E n)} (hS : IsClosed S) :
    IsCompactSystem {s : Set (∀ n, E n) | ∃ x n, cylinder x n ∩ S = s} := by
  refine IsCompactSystem.of_nonempty_iInter fun C hC h_ne ↦ ?_
  choose x n hC using hC
  choose z hz using h_ne
  have hz_mem {N i : ℕ} (hi : i ≤ N) : z N ∈ cylinder (x i) (n i) ∩ S :=
    (hC i).symm ▸ mem_dissipate.mp (hz N) i hi
  -- two cylinders of the family agree on the coordinates where both are defined
  have h_compat {i i' j : ℕ} (hj : j < n i) (hj' : j < n i') : x i j = x i' j := by
    rw [← (hz_mem (le_max_left i i')).1 j hj, (hz_mem (le_max_right i i')).1 j hj']
  by_cases h_bdd : BddAbove (range n)
  · -- the longest cylinder of the family is contained in all the others
    obtain ⟨i₀, hi₀⟩ := Nat.sSup_mem (range_nonempty n) h_bdd
    have h_le i : n i ≤ n i₀ := hi₀ ▸ le_csSup h_bdd (mem_range_self i)
    refine ⟨z i₀, mem_iInter.mpr fun i ↦ hC i ▸ ⟨fun j hj ↦ ?_, (hz_mem (le_refl i₀)).2⟩⟩
    rw [(hz_mem (le_refl i₀)).1 j (hj.trans_le (h_le i)), h_compat (hj.trans_le (h_le i)) hj]
  · -- the cylinders glue into a sequence, which belongs to `S` since `S` is closed
    have h_long k : ∃ i, k < n i := by
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := not_bddAbove_iff.mp h_bdd k
      exact ⟨i, hi⟩
    choose i hi using h_long
    let y : ∀ j, E j := fun j ↦ x (i j) j
    have hy m : y ∈ cylinder (x m) (n m) := fun j hj ↦ h_compat (hi j) hj
    have hyS : y ∈ S := by
      refine hS.mem_of_tendsto (f := fun k ↦ z (i k)) (b := atTop)
        (tendsto_pi_nhds.mpr fun j ↦ tendsto_const_nhds.congr' ?_)
        (.of_forall fun k ↦ (hz_mem (le_refl (i k))).2)
      filter_upwards [eventually_gt_atTop j] with k hk
      have hj : j < n (i k) := hk.trans (hi k)
      rw [hy (i k) j hj, (hz_mem (le_refl (i k))).1 j hj]
    exact ⟨y, mem_iInter.mpr fun m ↦ hC m ▸ ⟨hy m, hyS⟩⟩

end PiNat

namespace IsCompactSystem

/-- Let `C i` be a compact system on `α i` for each `i` in a finite type. The sets
`univ.sigma t` of `Σ i, α i` with `t i ∈ C i` for all `i` form a compact system. -/
theorem univ_sigma {ι : Type*} [Finite ι] {α : ι → Type*} {C : ∀ i, Set (Set (α i))}
    (hC : ∀ i, IsCompactSystem (C i)) : IsCompactSystem (univ.sigma '' univ.pi C) := by
  have := Fintype.ofFinite ι
  exact (IsCompactSystem.sigma hC).mono fun _ hS ↦ ⟨Finset.univ, by rwa [Finset.coe_univ]⟩

/-- If `q` is a compact system, the projection on the first coordinate commutes with the
intersection of a decreasing sequence of sets whose fibres belong to `q`. -/
theorem fst_image_iInter_of_fiber (hq : IsCompactSystem q) {B : ℕ → Set (𝓧 × 𝓚)}
    (hB_anti : Antitone B) (hB : ∀ x n, Prod.mk x ⁻¹' B n ∈ q) :
    Prod.fst '' (⋂ n, B n) = ⋂ n, Prod.fst '' B n := by
  refine subset_antisymm (image_iInter_subset _ _) fun x hx ↦ ?_
  -- the fibres over `x` are nonempty and decreasing
  have h_nonempty n : (dissipate (fun n ↦ Prod.mk x ⁻¹' B n) n).Nonempty := by
    obtain ⟨⟨x', k⟩, hk, rfl⟩ := mem_iInter.mp hx n
    exact ⟨k, mem_dissipate.mpr fun i hi ↦ hB_anti hi hk⟩
  obtain ⟨k, hk⟩ := hq.nonempty_iInter (hB x) h_nonempty
  exact ⟨(x, k), mem_iInter.mpr fun n ↦ mem_iInter.mp hk n, rfl⟩

/-- If `q` is a compact system, the projection on the first coordinate commutes with the
intersection of a decreasing sequence of sets which are each the union of a nonempty finite family
of products `A ×ˢ K` with `K ∈ q`. -/
theorem fst_image_iInter (hq : IsCompactSystem q) {B : ℕ → Set (𝓧 × 𝓚)} (hB_anti : Antitone B)
    (hB : ∀ n, B n ∈ supClosure (image2 (· ×ˢ ·) p q)) :
    Prod.fst '' (⋂ n, B n) = ⋂ n, Prod.fst '' B n := by
  -- the fibres of the sets `B n` are finite unions of sets of `insert ∅ q`
  refine hq.insert_empty.supClosure.fst_image_iInter_of_fiber hB_anti fun x n ↦ ?_
  refine supClosure_min (t := {t | Prod.mk x ⁻¹' t ∈ supClosure (insert ∅ q)}) ?_
    (fun t ht t' ht' ↦ ?_) (hB n)
  · rintro _ ⟨A, -, K, hK, rfl⟩
    refine subset_supClosure ?_
    by_cases hxA : x ∈ A
    · exact mem_insert_of_mem _ (by simpa [mk_preimage_prod_right hxA] using hK)
    · exact Or.inl (mk_preimage_prod_right_eq_empty hxA)
  · rw [mem_ofPred_eq, preimage_union]
    exact supClosed_supClosure ht ht'

end IsCompactSystem

/-- Let `p` be a family of sets which contains `∅` and is closed under binary unions, and let `q` be
a compact system. If `t` is the intersection of a nonempty countable family of sets which are each
the union of a nonempty finite family of products `A ×ˢ K` with `A ∈ p` and `K ∈ q`, then the
projection of `t` is the intersection of a nonempty countable family of sets of `p`. The hypothesis
`∅ ∈ p` is needed because `A ×ˢ ∅` projects onto `∅`. -/
theorem TauCeti.fst_image_mem_countableInfClosure (hp_empty : ∅ ∈ p) (hp_union : SupClosed p)
    (hq : IsCompactSystem q) {t : Set (𝓧 × 𝓚)}
    (ht : t ∈ countableInfClosure (supClosure (image2 (· ×ˢ ·) p q))) :
    Prod.fst '' t ∈ countableInfClosure p := by
  -- replace `p` and `q` by their closures under binary intersections, so that the products form a
  -- family closed under binary intersections
  replace ht := countableInfClosure_mono
    (supClosure_mono (image2_subset subset_infClosure subset_infClosure)) ht
  rw [(infClosed_infClosure.image2_prod
    infClosed_infClosure).supClosure.mem_countableInfClosure_iff_antitone] at ht
  obtain ⟨A, hA, hA_anti, rfl⟩ := ht
  rw [iInf_eq_iInter, hq.infClosure.fst_image_iInter hA_anti hA]
  refine countableInfClosure_min infClosure_subset_countableInfClosure
    countableInfClosed_countableInfClosure (iInf_mem_countableInfClosure fun n ↦ ?_)
  exact insert_eq_of_mem (subset_infClosure hp_empty) ▸
    hp_union.infClosure.fst_image_mem_insert_empty_of_mem_supClosure_image2_prod (hA n)
