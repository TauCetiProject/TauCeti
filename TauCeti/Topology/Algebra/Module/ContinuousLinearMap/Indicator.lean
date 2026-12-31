/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Restriction by an operator-valued indicator

The indicator of the identity operator acts pointwise on functions by restriction to the set.
This identifies sharp operator-valued Fourier cutoffs with ordinary indicators.
-/

public section

/-- Applying the indicator of the identity operator to a varying vector gives the
indicator of the vector-valued function. -/
theorem Set.indicator_continuousLinearMap_id_apply {α R M : Type*} [Semiring R]
    [TopologicalSpace M] [AddCommMonoid M] [Module R M] (s : Set α) (f : α → M) :
    (fun x ↦ s.indicator (fun _ ↦ ContinuousLinearMap.id R M) x (f x)) = s.indicator f := by
  funext x
  rw [ContinuousLinearMap.indicator_apply]
  exact Set.indicator_eq_indicator Iff.rfl (ContinuousLinearMap.id_apply (f x))
