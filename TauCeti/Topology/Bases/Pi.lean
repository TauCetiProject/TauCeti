/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.Constructions
import Mathlib.Topology.Inseparable

/-!
# First countability of product spaces

Mathlib shows that a countable product of first countable spaces is first countable. This file
proves the exact criterion for an arbitrary product of nonempty spaces: it is first countable if and
only if every factor is first countable and only countably many factors carry a nontrivial
(that is, non-indiscrete) topology. Indiscrete factors do not affect the neighbourhood filters
of the product.

In particular a product of uncountably many nontrivial `T₀` spaces is never first countable. For
instance `ℝ → Bool` is a compact Hausdorff totally disconnected space that is not first countable,
so it neither is metrizable nor embeds in Cantor space `ℕ → Bool`.

## Main results

* `TauCeti.firstCountableTopology_pi_of_countable_setOf_nontrivialTopology`: a product of first
  countable spaces of which only countably many have a nontrivial topology is first countable.
* `TauCeti.firstCountableTopology_pi_iff`: a product of nonempty spaces is first countable if and
  only if all factors are first countable and only countably many have a nontrivial topology.

## References

* S. Willard, *General Topology*, Addison-Wesley, 1970, Section 16.
-/

public section

open Set Filter Function Topology

namespace TauCeti

variable {ι : Type*} {π : ι → Type*} [∀ i, TopologicalSpace (π i)]

/-- A product of first countable spaces is first countable as soon as only countably many factors
have a nontrivial topology. This generalizes the instance for countable products: indiscrete
factors, such as subsingletons, may be indexed by an arbitrary type. -/
theorem firstCountableTopology_pi_of_countable_setOf_nontrivialTopology
    [∀ i, FirstCountableTopology (π i)] (hS : {i | NontrivialTopology (π i)}.Countable) :
    FirstCountableTopology (∀ i, π i) := by
  refine ⟨fun x ↦ ?_⟩
  have : Countable {i | NontrivialTopology (π i)} := hS.to_subtype
  -- Indiscrete factors contribute the trivial filter `⊤` to `𝓝 x`.
  have heq : 𝓝 x = ⨅ i : {i | NontrivialTopology (π i)}, comap (eval (i : ι)) (𝓝 (x i)) := by
    rw [nhds_pi, Filter.pi]
    refine le_antisymm (le_iInf fun i ↦ iInf_le _ _) (le_iInf fun i ↦ ?_)
    by_cases hi : NontrivialTopology (π i)
    · exact iInf_le_of_le ⟨i, hi⟩ le_rfl
    · have : IndiscreteTopology (π i) := TopologicalSpace.not_nontrivial_iff.1 hi
      simp [IndiscreteTopology.nhds_eq]
  rw [heq]
  infer_instance

/-- **First countable products.** A product of nonempty topological spaces is first countable if
and only if every factor is first countable and only countably many factors have a nontrivial
topology. In particular a product of uncountably many nontrivial `T₀` spaces, such as `ℝ → Bool`,
is not first countable. -/
theorem firstCountableTopology_pi_iff [∀ i, Nonempty (π i)] :
    FirstCountableTopology (∀ i, π i) ↔
      (∀ i, FirstCountableTopology (π i)) ∧ {i | NontrivialTopology (π i)}.Countable := by
  classical
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, ?_⟩
    · -- Each factor is a retract of the product, hence embeds in it.
      obtain ⟨x⟩ := (inferInstance : Nonempty (∀ i, π i))
      exact (IsInducing.of_comp (continuous_const.update (f := fun _ : π i ↦ x) i continuous_id)
        (continuous_apply i)
        (by simp only [comp_def, update_self]; exact IsInducing.id)).firstCountableTopology
    · -- Choose `x` whose coordinates at nontrivial factors have neighbourhood filters `≠ ⊤`.
      have key : ∀ i, ∃ a : π i, NontrivialTopology (π i) → 𝓝 a ≠ ⊤ := fun i ↦ by
        -- Otherwise all neighbourhood filters are `⊤`, so the topology is indiscrete.
        by_contra! h
        exact TopologicalSpace.not_indiscrete_iff.2 (h (Classical.arbitrary _)).1
          (.of_forall_inseparable fun y z ↦ by rw [inseparable_def, (h y).2, (h z).2])
      choose x hx using key
      -- A countable basis of `𝓝 x` constrains only countably many coordinates.
      obtain ⟨W, hW⟩ := (𝓝 x).exists_antitone_basis
      have hWpi : ∀ n, ∃ I : Set ι, I.Finite ∧ ∃ t : ∀ i, Set (π i),
          (∀ i, t i ∈ 𝓝 (x i)) ∧ I.pi t ⊆ W n := fun n ↦ by
        simpa only [nhds_pi, Filter.mem_pi] using hW.mem n
      choose I hI t ht htW using hWpi
      refine (countable_iUnion fun n ↦ (hI n).countable).mono fun i hi ↦ ?_
      by_contra hiI
      -- Every neighbourhood `U` of `x i` is the whole factor: changing the unconstrained
      -- coordinate `i` of `x` arbitrarily stays in some `W n ⊆ eval i ⁻¹' U`.
      refine hx i hi (top_unique fun U hU ↦ mem_top.2 (eq_univ_of_forall fun z ↦ ?_))
      obtain ⟨n, -, hn⟩ :=
        hW.toHasBasis.mem_iff.1 ((continuous_apply i).continuousAt.preimage_mem_nhds hU)
      have hy : update x i z ∈ W n := htW n fun j hj ↦ by
        have hji : j ≠ i := fun h ↦ hiI (mem_iUnion.2 ⟨n, h ▸ hj⟩)
        simpa [update_of_ne hji] using mem_of_mem_nhds (ht n j)
      simpa using hn hy
  · rintro ⟨_, hS⟩
    exact firstCountableTopology_pi_of_countable_setOf_nontrivialTopology hS

end TauCeti
