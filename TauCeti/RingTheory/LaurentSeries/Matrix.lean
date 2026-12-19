/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import TauCeti.RingTheory.LaurentSeries.Rescale

/-!
# Constant matrices over Laurent series

Entrywise rescaling fixes the image of a matrix over the coefficient field.
-/

public section

open scoped LaurentSeries
open TauCeti.LaurentSeries

variable {ι κ K : Type*} [Field K]

/-- Mapping a constant matrix into Laurent series is entrywise constant inclusion. -/
theorem Matrix.map_algebraMap_eq_map_C (M : Matrix ι κ K) :
    M.map (algebraMap K K⸨X⸩) = M.map HahnSeries.C :=
  Matrix.ext fun i j ↦ _root_.LaurentSeries.algebraMap_apply K (M i j)

/-- Rescaling fixes constant matrices. -/
@[simp↓] theorem Matrix.map_rescale_map_algebraMap (q : Kˣ) (M : Matrix ι κ K) :
    (M.map (algebraMap K K⸨X⸩)).map (rescale q) = M.map (algebraMap K K⸨X⸩) :=
  Matrix.ext fun i j ↦ by
    -- The Hahn series scalar action differs definitionally from the algebra action.
    simp only [Matrix.map_apply, _root_.LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
      rescale_single, zpow_zero, Units.val_one, one_mul]
