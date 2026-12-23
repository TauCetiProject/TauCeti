/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.FinTwo
import Mathlib.Topology.Instances.Int

/-!
# The sign of `O(2)` is locally constant

The sign `ε(g) = det g = ±1` of `g ∈ O(2)` is continuous with discrete values, so it is locally
constant on `O(2)`, and so are the characters `g ↦ (det g) ^ δ` built from it.

## Main results

* `TauCeti.isLocallyConstant_orthogonalSign`: the sign `g ↦ det g` is locally constant on `O(2)`.
* `TauCeti.isLocallyConstant_orthogonalSignChar`: the characters `g ↦ (det g) ^ δ` are locally
  constant on `O(2)`.
-/

public section

open Matrix

namespace TauCeti

/-- The sign `g ↦ det g = ±1` is locally constant on `O(2)`. -/
theorem isLocallyConstant_orthogonalSign : IsLocallyConstant orthogonalSign := by
  refine (IsLocallyConstant.iff_continuous _).2
    (Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 ?_)
  have h : ((↑) : ℤ → ℝ) ∘ orthogonalSign =
      fun g : orthogonalGroup (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ).det :=
    funext orthogonalSign_eq_det
  rw [h]
  exact continuous_subtypeVal.matrix_det

/-- The characters `g ↦ (det g) ^ δ` of `O(2)` are locally constant. -/
theorem isLocallyConstant_orthogonalSignChar (δ : ZMod 2) :
    IsLocallyConstant (orthogonalSignChar δ) := by
  have h : Units.val ∘ orthogonalSignChar δ = (fun s : ℤ ↦ (s : ℂ) ^ δ.val) ∘ orthogonalSign :=
    funext (coe_orthogonalSignChar_apply δ)
  exact .desc _ Units.val (h ▸ isLocallyConstant_orthogonalSign.comp _) Units.val_injective

end TauCeti
