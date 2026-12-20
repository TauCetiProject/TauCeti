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

Entrywise rescaling fixes constant matrices over a commutative semiring.
The scalar inclusion through power series agrees with the Hahn series constant map.
-/

public section

open scoped LaurentSeries
open TauCeti.LaurentSeries

variable {ι κ K : Type*} [CommSemiring K]

/-- The Laurent series algebra map factors through power series and agrees with the constant
Hahn series map. This equality reconciles the two algebra structures. -/
theorem TauCeti.LaurentSeries.algebraMap_eq_C : algebraMap K K⸨X⸩ = HahnSeries.C := by
  ext x : 1
  simp [HahnSeries.algebraMap_apply']

/-- Rescaling fixes constant matrices. -/
@[simp↓] theorem Matrix.map_rescale_map_algebraMap (q : Kˣ) (M : Matrix ι κ K) :
    (M.map (algebraMap K K⸨X⸩)).map (rescale q) = M.map (algebraMap K K⸨X⸩) :=
  Matrix.ext fun i j ↦ by
    simp only [Matrix.map_apply, algebraMap_eq_C, HahnSeries.C_apply, rescale_single, zpow_zero,
      Units.val_one, one_mul]
