/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.WeightedEval.Perturbation
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.TateSeries.Basic

/-!
# The perturbation of the variables of a Tate series ring

The perturbation `θ_ε` of `A⟨T₁, …, T_N⟩` sends each variable `Tᵢ` to `Tᵢ + εᵢ`.

## Main results

* `TauCeti.Huber.perturbX_tateSeries_X`: `θ_ε` sends `Tᵢ` to `Tᵢ + εᵢ`.
-/

public section

namespace TauCeti.Huber

section PerturbX

variable {k : ℕ} {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [NonarchimedeanRing A] [CompleteSpace A] [T2Space A]

/-- `θ_ε` sends the variable `Tᵢ` of `A⟨T⟩` to `Tᵢ + εᵢ`. -/
@[simp]
theorem perturbX_tateSeries_X (ε : Fin k → tateSeries k A) (hε : ∀ i, IsPowerBounded (ε i))
    (i : Fin k) :
    perturbX ε hε (tateSeries.X k A i) = tateSeries.X k A i + ε i := by
  rw [tateSeries.X_eq_weightedX, perturbX_weightedX]

end PerturbX

end TauCeti.Huber
