/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Coherent.CoherentTopology
public import Mathlib.Topology.Category.LightProfinite.EffectiveEpi

import Mathlib.CategoryTheory.EffectiveEpi.Extensive

/-!
# Covering sieves of light profinite sets

A finite jointly surjective family of maps of light profinite sets generates a covering sieve of
the coherent topology (`LightProfinite.ofArrows_mem_coherentTopology`): the family is effective
epimorphic, because its induced map out of the coproduct is surjective.
-/

public section

universe u

open CategoryTheory Limits

/-- A finite jointly surjective family of maps of light profinite sets generates a covering sieve
of the coherent topology. -/
lemma LightProfinite.ofArrows_mem_coherentTopology {α : Type} [Finite α] {S : LightProfinite.{u}}
    {T : α → LightProfinite.{u}} (π : (a : α) → T a ⟶ S) (hπ : ∀ s, ∃ a t, π a t = s) :
    Sieve.ofArrows T π ∈ coherentTopology LightProfinite S := by
  have hfam : EffectiveEpiFamily T π := by
    rw [← effectiveEpi_desc_iff_effectiveEpiFamily, LightProfinite.effectiveEpi_iff_surjective]
    intro s
    obtain ⟨a, t, rfl⟩ := hπ s
    exact ⟨Sigma.ι T a t, by rw [← ConcreteCategory.comp_apply, Sigma.ι_comp_desc]⟩
  exact coherentTopology.mem_sieves_of_hasEffectiveEpiFamily _
    ⟨α, inferInstance, T, π, hfam, fun a ↦ Sieve.ofArrows_mk _ _ a⟩
