/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Length
public import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.RingTheory.Length

/-!
# Lengths of subquotients

Let `A` be a ring over a ring `k`, for instance an algebra over a field `k`, and let `P` and `Q` be
submodules of an `A`-module. This file computes with the length over `k` of the subquotient
`Q / (P ∩ Q)` of `A`-modules. The case `k = A` is the usual length.

## Main results

* `Submodule.length_eq_length_inf_add_length_subquotient`: the length of `Q` is the sum of the
  lengths of `P ∩ Q` and `Q / (P ∩ Q)`.
* `Submodule.length_eq_add_length_subquotient`: the case `P ≤ Q`.
* `Submodule.le_of_length_le_length_inf`: if `P` is no longer than `P ∩ Q`, and `P ∩ Q` has finite
  length, then `P ≤ Q`.
-/

public section

namespace Submodule

variable (k : Type*) {A : Type*} [Ring k] [Ring A] [SMul k A] {M : Type*} [AddCommGroup M]
  [Module A M] [Module k M] [IsScalarTower k A M]

/-- The length of `Q` over `k` is the sum of the lengths of `P ∩ Q` and `Q / (P ∩ Q)`. -/
theorem length_eq_length_inf_add_length_subquotient (P Q : Submodule A M) :
    Module.length k Q =
      Module.length k (P ⊓ Q : Submodule A M) + Module.length k (Q.Subquotient P) := by
  rw [inf_comm]
  exact (length_eq_length_add_length_quotient ((P.submoduleOf Q).restrictScalars k)).trans
    (congrArg₂ (· + ·) ((P.submoduleOfEquivInf Q).restrictScalars k).length_eq
      (Quotient.restrictScalarsEquiv k (P.submoduleOf Q)).length_eq)

/-- For `P ≤ Q`, the length of `Q` over `k` is the sum of the lengths of `P` and `Q / P`. -/
theorem length_eq_add_length_subquotient {P Q : Submodule A M} (h : P ≤ Q) :
    Module.length k Q = Module.length k P + Module.length k (Q.Subquotient P) := by
  rw [length_eq_length_inf_add_length_subquotient k P Q, inf_eq_left.mpr h]

/-- If `P` is no longer over `k` than `P ∩ Q`, and `P ∩ Q` has finite length, then `P ≤ Q`. -/
theorem le_of_length_le_length_inf {P Q : Submodule A M}
    (hfin : Module.length k (P ⊓ Q : Submodule A M) ≠ ⊤)
    (hle : Module.length k P ≤ Module.length k (P ⊓ Q : Submodule A M)) : P ≤ Q := by
  have h : (P ⊓ Q).restrictScalars k ≤ P.restrictScalars k := fun _ hx ↦ hx.1
  exact inf_eq_left.mp (restrictScalars_injective k A M
    (eq_of_le_of_length_eq h hfin ((length_mono h).antisymm hle)))

end Submodule
