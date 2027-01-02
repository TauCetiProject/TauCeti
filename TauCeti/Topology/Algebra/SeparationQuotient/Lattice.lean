/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Inseparable
public import Mathlib.Topology.Order.Lattice

/-!
# Lattice operations on separation quotients

Continuous binary suprema and infima respect inseparability, so they descend to the separation
quotient `SeparationQuotient X`, and the quotient map `SeparationQuotient.mk` preserves them
(`SeparationQuotient.mk_sup`, `SeparationQuotient.mk_inf`). For a topological lattice `X` the
quotient is again a topological lattice (`SeparationQuotient.instLattice`,
`SeparationQuotient.instTopologicalLattice`), and `SeparationQuotient.mk` is monotone
(`SeparationQuotient.monotone_mk`). Bottom and top elements descend as their classes
(`SeparationQuotient.mk_bot`, `SeparationQuotient.mk_top`), and are the least and the greatest
element of the quotient when they are so in `X`.

These are the order-theoretic analogues of the algebraic operations that Mathlib transfers to
`SeparationQuotient`, such as `SeparationQuotient.instMul` for `ContinuousMul`. A typical example is
a pseudometric space of sets, with the measure of the symmetric difference as distance, whose
separation quotient identifies sets that agree up to a null set.
-/

public section

namespace SeparationQuotient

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

/-- The class of a top element is a top element of the separation quotient. -/
instance instTop [Top X] : Top (SeparationQuotient X) where
  top := mk ⊤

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

@[simp]
theorem mk_top [Top X] : (mk ⊤ : SeparationQuotient X) = ⊤ :=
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
theorem monotone_mk [Lattice X] [TopologicalLattice X] :
    Monotone (mk : X → SeparationQuotient X) := fun _ _ h ↦ by
  rw [← sup_eq_right, ← mk_sup, sup_eq_right.2 h]

/-- The class of the least element of a topological lattice is the least element of its separation
quotient. -/
instance instOrderBot [Lattice X] [TopologicalLattice X] [OrderBot X] :
    OrderBot (SeparationQuotient X) where
  bot_le := surjective_mk.forall.2 fun _ ↦ monotone_mk bot_le

/-- The class of the greatest element of a topological lattice is the greatest element of its
separation quotient. -/
instance instOrderTop [Lattice X] [TopologicalLattice X] [OrderTop X] :
    OrderTop (SeparationQuotient X) where
  le_top := surjective_mk.forall.2 fun _ ↦ monotone_mk le_top

end SeparationQuotient
