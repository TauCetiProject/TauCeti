/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Topology.Covering.Quotient

/-!
# Stabilizers of points on a quotient by a discrete group
-/

public section

open Set Topology Filter

namespace MulAction

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- Stabilizers at different points of a transitive action are conjugate,
so discreteness at one point suffices. -/
theorem discreteTopology_stabilizer_of_isPretransitive {X : Type*}
    [MulAction G X] [IsPretransitive G X] (x : X) [DiscreteTopology (stabilizer G x)]
    (y : X) : DiscreteTopology (stabilizer G y) := by
  obtain ⟨g, rfl⟩ := exists_smul_eq G x y
  rw [stabilizer_smul_eq_stabilizer_map_conj]
  let e := (Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)
  have hd : IsDiscrete (stabilizer G x : Set G) :=
    isDiscrete_iff_discreteTopology.mpr inferInstance
  exact isDiscrete_iff_discreteTopology.mp (hd.image e.isEmbedding.isInducing)

/-- Every point on a quotient by a discrete subgroup has a discrete stabilizer. -/
theorem discreteTopology_stabilizer_quotient (Γ : Subgroup G) [DiscreteTopology Γ] :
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
    IsLocallyInjective (fun g : H ↦ g • y) :=
  ((stabilizer H y).isQuotientCoveringMap
    (isDiscrete_iff_discreteTopology.mpr inferInstance)).isLocalHomeomorph.isLocallyInjective
      |>.comp_left (injective_ofQuotientStabilizer H y)

variable [TopologicalSpace X]

/-- When the orbit map is open, one group neighborhood works for all
base points in some neighborhood of the specified point. -/
theorem exists_uniform_injOn_orbit [DiscreteTopology (stabilizer H y)]
    (ho : IsOpenMap (fun g : H ↦ g • y)) :
    ∃ V ∈ 𝓝 (1 : H), ∃ W ∈ 𝓝 y, ∀ x ∈ W, InjOn (fun g : H ↦ g • x) V := by
  obtain ⟨V, hv, hi⟩ := isLocallyInjective_iff_nhds.mp
    (isLocallyInjective_smul_const (y := y)) (1 : H)
  have hp : {p : H × H | p.1 * p.2 ∈ V} ∈ 𝓝 (1, 1) :=
    continuous_mul.continuousAt (by simpa using hv)
  obtain ⟨A, ha, B, hb, hab⟩ := mem_nhds_prod_iff.mp hp
  have hn := ho.image_mem_nhds hb
  rw [one_smul] at hn
  refine ⟨A, ha, _, hn, ?_⟩
  rintro _ ⟨b, hb', rfl⟩ a ha' c hc' he
  apply mul_right_cancel (b := b)
  exact hi (hab (show (a, b) ∈ A ×ˢ B from ⟨ha', hb'⟩))
    (hab (show (c, b) ∈ A ×ˢ B from ⟨hc', hb'⟩)) (by simpa only [mul_smul] using he)

end

end MulAction
