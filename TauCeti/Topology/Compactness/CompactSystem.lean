/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.SupClosed
public import Mathlib.Topology.Compactness.CompactSystem
public import Mathlib.Topology.Order.Compact

/-!
# Examples of compact systems, and projections along a compact system

The finite sets of a type form a compact system, and so do the closed intervals of a Hausdorff
space with a preorder for which they are compact.

If `q` is a compact system of `𝓚`, the projection `𝓧 × 𝓚 → 𝓧` commutes with the intersection of
a decreasing sequence of finite unions of products `A ×ˢ K` with `K ∈ q`
(`IsCompactSystem.fst_image_iInter`). No condition is imposed on the sets `A`, and `𝓧` carries no
topology: this is the analogue for abstract pavings of the fact that the projection along a compact
space is a closed map.

## References

* S. He, J. Wang and J. Yan, *Semimartingale theory and stochastic calculus*, CRC Press, 1992,
  equation (35.1) in the proof of Theorem 1.35.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Choquet/CompactSystem.lean` by Rémy Degenne, declarations `isCompactSystem_finite`,
`isCompactSystem_insert_empty_Icc` and `IsCompactSystem.fst_image_iInter`.
-/

public section

open Set

variable {𝓧 𝓚 : Type*}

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

/-- If `q` is a compact system, the projection on the first coordinate commutes with the
intersection of a decreasing sequence of finite unions of products `A ×ˢ K` with `K ∈ q`. -/
theorem IsCompactSystem.fst_image_iInter {p : Set (Set 𝓧)} {q : Set (Set 𝓚)}
    (hq : IsCompactSystem q) {B : ℕ → Set (𝓧 × 𝓚)} (hB_anti : Antitone B)
    (hB : ∀ n, B n ∈ supClosure (image2 (· ×ˢ ·) p q)) :
    Prod.fst '' (⋂ n, B n) = ⋂ n, Prod.fst '' B n := by
  refine subset_antisymm (image_iInter_subset _ _) fun x hx ↦ ?_
  -- the fibres of the sets `B n` over `x` are finite unions of sets of `insert ∅ q`
  have h_fiber n : Prod.mk x ⁻¹' B n ∈ supClosure (insert ∅ q) := by
    refine supClosure_min (t := {t | Prod.mk x ⁻¹' t ∈ supClosure (insert ∅ q)}) ?_
      (fun t ht t' ht' ↦ supClosed_supClosure ht ht') (hB n)
    rintro _ ⟨A, -, K, hK, rfl⟩
    refine subset_supClosure ?_
    by_cases hxA : x ∈ A
    · exact mem_insert_of_mem _ (by simpa [mk_preimage_prod_right hxA] using hK)
    · exact Or.inl (mk_preimage_prod_right_eq_empty hxA)
  -- the fibres are nonempty and decreasing, and `supClosure (insert ∅ q)` is a compact system
  have h_nonempty n : (dissipate (fun n ↦ Prod.mk x ⁻¹' B n) n).Nonempty := by
    obtain ⟨⟨x', k⟩, hk, rfl⟩ := mem_iInter.mp hx n
    exact ⟨k, mem_dissipate.mpr fun i hi ↦ hB_anti hi hk⟩
  obtain ⟨k, hk⟩ := hq.insert_empty.supClosure.nonempty_iInter h_fiber h_nonempty
  exact ⟨(x, k), mem_iInter.mpr fun n ↦ mem_iInter.mp hk n, rfl⟩
