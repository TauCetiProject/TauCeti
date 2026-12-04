/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Alternating.Basic

/-!
# Continuous alternating maps of at most one vector

When the index type is a subsingleton, every family of vectors is constant, so a continuous
alternating map is determined by its values on the constant families `fun _ ↦ v`
(`ContinuousAlternatingMap.ext_of_subsingleton`). For `Fin 1`, these are the one-forms, whose
equality is then checked on single vectors.
-/

public section

namespace ContinuousAlternatingMap

variable {R M N ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  [AddCommMonoid N] [Module R N] [TopologicalSpace N] [Subsingleton ι]

/-- Two continuous alternating maps of a subsingleton family of vectors are equal when they agree
on every constant family `fun _ ↦ v`. -/
theorem ext_of_subsingleton {f g : M [⋀^ι]→L[R] N} (h : ∀ v, f (fun _ ↦ v) = g (fun _ ↦ v)) :
    f = g := by
  ext w
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · rw [Subsingleton.elim w fun _ ↦ 0]
    exact h 0
  · rw [show w = fun _ ↦ w i from funext fun j ↦ by rw [Subsingleton.elim j i]]
    exact h (w i)

end ContinuousAlternatingMap
