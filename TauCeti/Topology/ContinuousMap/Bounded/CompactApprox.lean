/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Countable norm-controlled approximation of bounded continuous functions on compact sets

On any topological space `E`, any countable family of second-countable compact sets `K i ⊆ E`
admits a single countable family `ℱ ⊆ E →ᵇ ℝ` that approximates every `f : E →ᵇ ℝ` uniformly on
each `K i` within `ε` by some `g ∈ ℱ` satisfying `‖g‖ ≤ ‖f‖ + ε`
(`BoundedContinuousFunction.exists_countable_approx_on_compacts`).

## Main results

* `BoundedContinuousFunction.exists_countable_approx_on_compacts`: existence of a countable family
  in `E →ᵇ ℝ` uniformly approximating every bounded continuous function on countably many
  second-countable compact sets with sup-norm control.
-/

public section

open Filter Set Topology TopologicalSpace
open scoped BoundedContinuousFunction

namespace BoundedContinuousFunction

/-- Given a countable family of second-countable compact sets `K i` in a topological space `E`,
there exists a countable family `ℱ ⊆ E →ᵇ ℝ` that approximates every `f : E →ᵇ ℝ` uniformly on
each `K i` within `ε` by some `g ∈ ℱ` with `‖g‖ ≤ ‖f‖ + ε`. -/
theorem exists_countable_approx_on_compacts {E ι : Type*} [TopologicalSpace E]
    [Countable ι] (K : ι → Set E) (hK : ∀ i, IsCompact (K i))
    (hK_sc : ∀ i, SecondCountableTopology (K i)) :
    ∃ ℱ : Set (E →ᵇ ℝ), ℱ.Countable ∧
      ∀ (i : ι) (f : E →ᵇ ℝ) {ε : ℝ}, 0 < ε →
        ∃ g ∈ ℱ, (∀ x ∈ K i, |f x - g x| < ε) ∧ ‖g‖ ≤ ‖f‖ + ε := by
  have hex (i : ι) : ∃ D : Set (E →ᵇ ℝ), D.Countable ∧
      ∀ (f : E →ᵇ ℝ) {ε : ℝ}, 0 < ε →
        ∃ g ∈ D, (∀ x ∈ K i, |f x - g x| < ε) ∧ ‖g‖ ≤ ‖f‖ + ε := by
    have : CompactSpace (K i) := isCompact_iff_compactSpace.1 (hK i)
    have : SecondCountableTopology (K i) := hK_sc i
    have : SecondCountableTopology C(K i, ℝ) :=
      ContinuousMap.secondCountableTopology
        ⟨closure '' countableBasis (K i),
          (countable_countableBasis (K i)).image closure,
          by rintro _ ⟨U, -, rfl⟩; exact isClosed_closure.isCompact,
          fun f V hV x hx ↦ by
            obtain ⟨W, hW_nhds, hW_closed, hWV⟩ := exists_mem_nhds_isClosed_subset (hV.mem_nhds hx)
            obtain ⟨U, hU, hxU, hUW⟩ := (isBasis_countableBasis (K i)).mem_nhds_iff.1
              (f.continuous.continuousAt.preimage_mem_nhds hW_nhds)
            exact ⟨closure U, mem_image_of_mem closure hU,
              mem_of_superset ((isOpen_of_mem_countableBasis hU).mem_nhds hxU) subset_closure,
              (closure_minimal hUW (hW_closed.preimage f.continuous)).trans (preimage_mono hWV)⟩⟩
    let Φ : (E →ᵇ ℝ) → C(K i, ℝ) × ℝ :=
      fun f ↦ (f.toContinuousMap.comp ⟨Subtype.val, continuous_subtypeVal⟩, ‖f‖)
    obtain ⟨S, hS_count, hS_dense⟩ := exists_countable_dense (Set.range Φ)
    choose rep hrep using fun p : Set.range Φ ↦ p.property
    refine ⟨rep '' S, hS_count.image rep, fun f ε hε ↦ ?_⟩
    obtain ⟨p, hpS, hdist⟩ :=
      Metric.mem_closure_iff.1 (hS_dense ⟨Φ f, mem_range_self f⟩) ε hε
    rw [Subtype.dist_eq, Prod.dist_eq, max_lt_iff, ← hrep p] at hdist
    refine ⟨rep p, mem_image_of_mem rep hpS, fun x hx ↦ ?_, ?_⟩
    · rw [← Real.dist_eq]
      exact (ContinuousMap.dist_apply_le_dist ⟨x, hx⟩).trans_lt hdist.1
    · rw [Real.dist_eq, abs_sub_lt_iff] at hdist
      linarith [hdist.2.2]
  choose D hD_count hD_approx using hex
  exact ⟨⋃ i, D i, Set.countable_iUnion hD_count, fun i f ε hε ↦
    let ⟨g, hgD, hfg, hgn⟩ := hD_approx i f hε
    ⟨g, mem_iUnion.2 ⟨i, hgD⟩, hfg, hgn⟩⟩

end BoundedContinuousFunction
