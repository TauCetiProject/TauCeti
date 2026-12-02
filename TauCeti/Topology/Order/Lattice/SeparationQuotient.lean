/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.UniformSpace.Separation

/-!
# Lattice operations on separation quotients

Continuous binary suprema and infima respect inseparability, so they descend to the separation
quotient `SeparationQuotient X`, and the quotient map `SeparationQuotient.mk` preserves them
(`SeparationQuotient.mk_sup`, `SeparationQuotient.mk_inf`). For a topological lattice `X` the
quotient is again a topological lattice, and `SeparationQuotient.mk` is monotone
(`SeparationQuotient.mk_le_mk_of_le`). A bottom element descends as its class
(`SeparationQuotient.mk_bot`).

For uniform spaces, a uniformly continuous map preserving binary suprema, binary infima or the
bottom element induces a map `SeparationQuotient.map f` of the quotients with the same property
(`SeparationQuotient.map_sup`, `SeparationQuotient.map_inf`, `SeparationQuotient.map_bot`).

These are the order-theoretic analogues of the algebraic operations that Mathlib transfers to
`SeparationQuotient`, such as `SeparationQuotient.instMul` for `ContinuousMul`.
-/

public section

open Topology

namespace SeparationQuotient

section Topological

variable {X : Type*} [TopologicalSpace X]

/-- Continuous binary suprema descend to the separation quotient. -/
instance instMax [Max X] [ContinuousSup X] : Max (SeparationQuotient X) where
  max := lift₂ (fun a b ↦ mk (a ⊔ b)) fun _ _ _ _ ha hb ↦
    mk_eq_mk.2 ((ha.prod hb).map continuous_sup)

/-- Continuous binary infima descend to the separation quotient. -/
instance instMin [Min X] [ContinuousInf X] : Min (SeparationQuotient X) where
  min := lift₂ (fun a b ↦ mk (a ⊓ b)) fun _ _ _ _ ha hb ↦
    mk_eq_mk.2 ((ha.prod hb).map continuous_inf)

/-- The class of a bottom element is a bottom element of the separation quotient. -/
instance instBot [Bot X] : Bot (SeparationQuotient X) where
  bot := mk ⊥

@[simp]
theorem mk_sup [Max X] [ContinuousSup X] (a b : X) :
    (mk (a ⊔ b) : SeparationQuotient X) = mk a ⊔ mk b :=
  rfl

@[simp]
theorem mk_inf [Min X] [ContinuousInf X] (a b : X) :
    (mk (a ⊓ b) : SeparationQuotient X) = mk a ⊓ mk b :=
  rfl

@[simp]
theorem mk_bot [Bot X] : (mk ⊥ : SeparationQuotient X) = ⊥ :=
  rfl

instance instContinuousSup [Max X] [ContinuousSup X] : ContinuousSup (SeparationQuotient X) where
  continuous_sup := continuous_lift₂.2 (continuous_mk.comp continuous_sup)

instance instContinuousInf [Min X] [ContinuousInf X] : ContinuousInf (SeparationQuotient X) where
  continuous_inf := continuous_lift₂.2 (continuous_mk.comp continuous_inf)

/-- The separation quotient of a topological lattice is a lattice under the induced suprema and
infima. -/
instance instLattice [Lattice X] [TopologicalLattice X] : Lattice (SeparationQuotient X) :=
  Lattice.mk'
    (surjective_mk.forall₂.2 fun a b ↦ by simp only [← mk_sup, sup_comm])
    (surjective_mk.forall₃.2 fun a b c ↦ by simp only [← mk_sup, sup_assoc])
    (surjective_mk.forall₂.2 fun a b ↦ by simp only [← mk_inf, inf_comm])
    (surjective_mk.forall₃.2 fun a b c ↦ by simp only [← mk_inf, inf_assoc])
    (surjective_mk.forall₂.2 fun a b ↦ by simp only [← mk_sup, ← mk_inf, sup_inf_self])
    (surjective_mk.forall₂.2 fun a b ↦ by simp only [← mk_sup, ← mk_inf, inf_sup_self])

instance instTopologicalLattice [Lattice X] [TopologicalLattice X] :
    TopologicalLattice (SeparationQuotient X) where

/-- The quotient map of a topological lattice to its separation quotient is monotone. -/
theorem mk_le_mk_of_le [Lattice X] [TopologicalLattice X] {a b : X} (h : a ≤ b) :
    (mk a : SeparationQuotient X) ≤ mk b := by
  rw [← sup_eq_right, ← mk_sup, sup_eq_right.2 h]

end Topological

section Uniform

variable {X Y : Type*} [UniformSpace X] [UniformSpace Y] {f : X → Y}

/-- A uniformly continuous map that preserves binary suprema induces a map of the separation
quotients that preserves binary suprema. -/
protected theorem map_sup [Max X] [ContinuousSup X] [Max Y] [ContinuousSup Y]
    (hf : UniformContinuous f) (h : ∀ a b, f (a ⊔ b) = f a ⊔ f b)
    (a b : SeparationQuotient X) : map f (a ⊔ b) = map f a ⊔ map f b := by
  obtain ⟨a, rfl⟩ := surjective_mk a
  obtain ⟨b, rfl⟩ := surjective_mk b
  simp only [← mk_sup, map_mk hf, h]

/-- A uniformly continuous map that preserves binary infima induces a map of the separation
quotients that preserves binary infima. -/
protected theorem map_inf [Min X] [ContinuousInf X] [Min Y] [ContinuousInf Y]
    (hf : UniformContinuous f) (h : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (a b : SeparationQuotient X) : map f (a ⊓ b) = map f a ⊓ map f b := by
  obtain ⟨a, rfl⟩ := surjective_mk a
  obtain ⟨b, rfl⟩ := surjective_mk b
  simp only [← mk_inf, map_mk hf, h]

/-- A uniformly continuous map that sends `⊥` to `⊥` induces a map of the separation quotients
that sends `⊥` to `⊥`. -/
protected theorem map_bot [Bot X] [Bot Y] (hf : UniformContinuous f) (h : f ⊥ = ⊥) :
    map f ⊥ = ⊥ := by
  rw [← mk_bot, map_mk hf, h, mk_bot]

end Uniform

end SeparationQuotient
