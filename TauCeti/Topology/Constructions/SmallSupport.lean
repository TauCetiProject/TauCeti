/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Small.Set
import Mathlib.Basic.Countable.Small
public import TauCeti.Topology.Constructions.Pi

/-!
# Small support in products

A size bound on the support gives a subset of a product that can fail to be closed even
though its inverse image under every continuous map from a small space is closed.

## Main results

* `dense_setOf_small_support` gives density for products of a space with zero.
* `not_isClosed_setOf_small_support` gives nonclosedness for a nontrivial factor and an
  index type exceeding the size bound.
* `Continuous.isClosed_preimage_setOf_small_support` gives closed inverse images for
  continuous maps from small spaces when the factor is T₁.
-/

public section

open Set Function

universe u

namespace TauCeti

/-- Functions with small support are dense in the product topology. -/
theorem dense_setOf_small_support {ι M : Type*} [Zero M] [TopologicalSpace M] :
    Dense {x : ι → M | Small.{u} x.support} := by
  apply dense_setOf_support_finite.mono
  intro x hx
  have : Finite x.support := hx.to_subtype
  exact Countable.toSmall x.support

/-- If the index type is not small and the factor is nontrivial, the small-support
subset of the product is not closed. -/
theorem not_isClosed_setOf_small_support {ι M : Type*} [Zero M] [Nontrivial M]
    [TopologicalSpace M] (hι : ¬Small.{u} ι) :
    ¬IsClosed {x : ι → M | Small.{u} x.support} := by
  intro hc
  obtain ⟨a, ha⟩ := exists_ne (0 : M)
  have heq := hc.dense_iff.mp dense_setOf_small_support
  have hs : Small.{u} (support (fun _ : ι ↦ a)) :=
    eq_univ_iff_forall.mp heq _
  rw [support_const ha] at hs
  exact hι (small_univ_iff.mp hs)

end TauCeti

/-- For a T₁ factor, the inverse image of the small-support subset under a
continuous map from a small space is closed. -/
theorem Continuous.isClosed_preimage_setOf_small_support {ι M S : Type*} [Zero M]
    [TopologicalSpace M] [T1Space M] [TopologicalSpace S] [Small.{u} S]
    {h : S → ι → M} (hh : Continuous h) :
    IsClosed (h ⁻¹' {x | Small.{u} x.support}) := by
  let B := h ⁻¹' {x | Small.{u} x.support}
  let J := ⋃ s : B, (h s).support
  have : ∀ s : B, Small.{u} (h s).support := fun s ↦ s.property
  have : Small.{u} J := small_iUnion _
  have heq : h ⁻¹' {x | Small.{u} x.support} = h ⁻¹' (Set.pi Jᶜ fun _ ↦ {0}) := by
    ext s
    simp only [mem_preimage, mem_ofPred_eq, mem_pi, mem_compl_iff, mem_singleton_iff,
      ← Function.support_subset_iff']
    exact ⟨fun hs ↦ subset_iUnion (fun t : B ↦ (h t).support) ⟨s, hs⟩, fun hs ↦ small_subset hs⟩
  rw [heq]
  exact (isClosed_set_pi fun _ _ ↦ isClosed_singleton).preimage hh
