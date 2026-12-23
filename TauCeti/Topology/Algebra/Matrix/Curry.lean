/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Instances.Matrix

/-!
# Vectors on a triple product as families of matrices

A vector on `T × R × Q` is the same as a family of `R × Q` matrices indexed by `T`.

## Main definitions

* `Matrix.curryCLE`: the continuous linear equivalence between the two.

## Provenance

Adapted from `New.Exchange.placeMatrices` in `src/New/Determinant/Exchange/RealVectors.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), which treats complex vectors.
-/

public section

namespace Matrix

variable (𝕜 T R Q : Type*) [Semiring 𝕜] [TopologicalSpace 𝕜]

/-- A vector on `T × R × Q`, read as a family of `R × Q` matrices indexed by `T`. -/
def curryCLE : (T × R × Q → 𝕜) ≃L[𝕜] (T → Matrix R Q 𝕜) where
  toFun x w := of fun i j ↦ x (w, i, j)
  invFun y i := y i.1 i.2.1 i.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun _ ↦ continuous_matrix fun _ _ ↦ continuous_apply _
  continuous_invFun := continuous_pi fun i ↦ (continuous_apply i.1).matrix_elem i.2.1 i.2.2

variable {𝕜 T R Q}

@[simp]
theorem curryCLE_apply (x : T × R × Q → 𝕜) (w : T) (i : R) (j : Q) :
    curryCLE 𝕜 T R Q x w i j = x (w, i, j) :=
  (rfl)

@[simp]
theorem curryCLE_symm_apply (y : T → Matrix R Q 𝕜) (i : T × R × Q) :
    (curryCLE 𝕜 T R Q).symm y i = y i.1 i.2.1 i.2.2 :=
  (rfl)

end Matrix
