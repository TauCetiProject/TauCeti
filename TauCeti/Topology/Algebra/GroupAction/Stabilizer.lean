/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Covering.Quotient
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Discrete stabilizers and local injectivity of orbit maps

Discreteness of the stabilizer passes to each point of the same orbit.
The quotient by a discrete stabilizer gives a covering map, so the orbit
map is locally injective. If the orbit map is open, one neighborhood of
the identity works for all nearby base points.
-/

public section

open Set Topology Filter MulAction

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- Stabilizers along an orbit are conjugate, so they are discrete together. -/
theorem discreteTopology_stabilizer_of_mem_orbit {X : Type*} [MulAction G X]
    {x y : X} [DiscreteTopology (stabilizer G x)] (hy : y ∈ orbit G x) :
    DiscreteTopology (stabilizer G y) := by
  obtain ⟨g, rfl⟩ := hy
  exact discreteTopology_of_conjAct_smul_eq (H := stabilizer G x) (g := g)
    (stabilizer_smul_eq_stabilizer_map_conj g x).symm

/-- Stabilizers at different points of a transitive action are conjugate,
so discreteness at one point suffices. -/
theorem discreteTopology_stabilizer_of_isPretransitive {X : Type*}
    [MulAction G X] [IsPretransitive G X] (x : X) [DiscreteTopology (stabilizer G x)]
    (y : X) : DiscreteTopology (stabilizer G y) :=
  discreteTopology_stabilizer_of_mem_orbit (x := x) (exists_smul_eq G x y)

/-- Every point on a quotient by a discrete subgroup has a discrete stabilizer. -/
theorem _root_.Subgroup.discreteTopology_stabilizer_quotient (Γ : Subgroup G) [DiscreteTopology Γ] :
    ∀ y : G ⧸ Γ, DiscreteTopology (stabilizer G y) := by
  have : DiscreteTopology (stabilizer G (QuotientGroup.mk (1 : G) : G ⧸ Γ)) := by
    rw [stabilizer_quotient]
    infer_instance
  exact discreteTopology_stabilizer_of_isPretransitive (QuotientGroup.mk (1 : G))

section

variable {H X : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MulAction H X] {y : X}

/-- An orbit map with discrete stabilizer is locally injective,
without a topology on the orbit. -/
theorem isLocallyInjective_smul_const [DiscreteTopology (stabilizer H y)] :
    IsLocallyInjective (fun g : H ↦ g • y) := by
  have h := (stabilizer H y).isQuotientCoveringMap
    (isDiscrete_iff_discreteTopology.mpr inferInstance)
  simpa only [Function.comp_def, ofQuotientStabilizer_mk] using
    h.isLocalHomeomorph.isLocallyInjective.comp_left (injective_ofQuotientStabilizer H y)

variable [TopologicalSpace X]

/-- When the orbit map is open, one group neighborhood works for all
base points in some neighborhood of the specified point. -/
theorem _root_.IsOpenMap.exists_uniform_injOn_orbit [DiscreteTopology (stabilizer H y)]
    (ho : IsOpenMap (fun g : H ↦ g • y)) :
    ∃ V ∈ 𝓝 (1 : H), ∃ W ∈ 𝓝 y, ∀ x ∈ W, InjOn (fun g : H ↦ g • x) V := by
  obtain ⟨V, hv, hi⟩ := isLocallyInjective_iff_nhds.mp
    (isLocallyInjective_smul_const (y := y)) (1 : H)
  obtain ⟨A, ha, hmul⟩ := exists_nhds_one_split hv
  have hn := ho.image_mem_nhds ha
  rw [one_smul] at hn
  refine ⟨A, ha, _, hn, ?_⟩
  rintro _ ⟨b, hb', rfl⟩ a ha' c hc' he
  apply mul_right_cancel (b := b)
  exact hi (hmul a ha' b hb') (hmul c hc' b hb') (by simpa only [mul_smul] using he)

end

end TauCeti
