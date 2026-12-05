/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Right composition with `Fin.succ`

Right composition with `Fin.succ` drops the first entry of a tuple: the bundled continuous
linear map `Pi.compRightL R φ Fin.succ` is `Fin.tail` (`Fin.coe_compRightL_succ`). Rewriting with
this equation lets the derivative of a function of `Fin.tail z` be read off from the derivative
`Pi.compRightL R φ Fin.succ` of the tail.
-/

public section

namespace Fin

variable {R : Type*} [Semiring R] {n : ℕ} {φ : Fin (n + 1) → Type*}
  [∀ i, AddCommMonoid (φ i)] [∀ i, Module R (φ i)] [∀ i, TopologicalSpace (φ i)]

/-- The bundled continuous linear map `Pi.compRightL R φ Fin.succ` is `Fin.tail`. -/
theorem coe_compRightL_succ : ⇑(Pi.compRightL R φ Fin.succ) = Fin.tail := by
  ext z i
  simp [Fin.tail_def]

end Fin
