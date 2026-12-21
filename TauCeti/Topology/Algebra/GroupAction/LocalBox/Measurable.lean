/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupAction.LocalBox.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Measurability of local box lifts

The orbit map embeds the compact set of representatives `L.K` into a Hausdorff space.
Its inverse, extended by the identity element outside the box, is measurable.
-/

public section

namespace TauCeti

variable {G X : Type*} [Group G] [TopologicalSpace G] [MulAction G X]
  (L : LocalBox G X)

/-- The inverse on the box, extended by one, is measurable. -/
theorem LocalBox.measurable_lift [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [ContinuousSMul G X] : Measurable L.lift := by
  let f (g : L.K) := (g : G) • L.center
  have := isCompact_iff_compactSpace.mp L.isCompact_K
  have hf : Continuous f := continuous_subtypeVal.smul continuous_const
  have hi : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    exact (L.lift_smul p.property).symm.trans ((congrArg L.lift hpq).trans
      (L.lift_smul q.property))
  have he := (hf.isClosedEmbedding hi).measurableEmbedding
  have h : L.lift = Function.extend f Subtype.val (fun _ ↦ 1) := by
    funext x
    by_cases hx : ∃ p, f p = x
    · obtain ⟨p, rfl⟩ := hx
      rw [hi.extend_apply]
      exact L.lift_smul p.property
    · rw [Function.extend_apply' _ _ _ hx]
      refine L.lift_eq_one_of_notMem ?_
      rw [L.mem_domain]
      exact fun ⟨p, hp, he⟩ ↦ hx ⟨⟨p, hp⟩, he⟩
  rw [h]
  exact he.measurable_extend measurable_subtypeVal measurable_const

end TauCeti
