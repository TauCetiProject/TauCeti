/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Monoid
public import TauCeti.Algebra.Group.AutomorphyFactor.Basic

/-!
# Continuity of constant automorphy factors

A monoid representation defines a factor constant on the base, also after projecting units.
-/

public section

namespace TauCeti.AutomorphicBundles.AutomorphyFactor

/-- A constant automorphy factor is continuous in the base variable. -/
theorem continuous_ofMonoidHom
    {E G H : Type*} [TopologicalSpace E] [Monoid G] [MulAction G E]
    [Monoid H] [TopologicalSpace H] (ρ : G →* H) (g : G) :
    Continuous fun y : E ↦ AutomorphyFactor.ofMonoidHom ρ g y := by
  simp only [ofMonoidHom_apply]
  exact continuous_const

/-- The values of a constant unit-valued automorphy factor depend continuously on the base. -/
theorem continuous_val_ofMonoidHom
    {E G H : Type*} [TopologicalSpace E] [Monoid G] [MulAction G E]
    [Monoid H] [TopologicalSpace H] (ρ : G →* Hˣ) (g : G) :
    Continuous fun y : E ↦ (ofMonoidHom ρ g y).val :=
  Units.continuous_val.comp (continuous_ofMonoidHom (E := E) ρ g)

end TauCeti.AutomorphicBundles.AutomorphyFactor
