/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# Descent of scalar multiples of series over the dual numbers

For any set of variables, multiplying the pullback of a series `φ` by `a + b ε` gives a series
with classical part `a • φ` and infinitesimal part `b • φ`. The multiple descends to the base
semiring exactly when `b` annihilates `φ`.
-/

public section

open scoped DualNumber
open TrivSqZeroExt

namespace MvPowerSeries

variable {σ R : Type*} [Semiring R]

/-- A scalar multiple of a series pulled back to the dual numbers is the pullback of `ψ`
precisely when its classical part is `ψ` and its infinitesimal part vanishes. -/
@[simp]
theorem smul_map_inlHom_eq_map_inlHom_iff (φ ψ : MvPowerSeries σ R) (a : R[ε]) :
    a • map (inlHom R R) φ = map (inlHom R R) ψ ↔ a.fst • φ = ψ ∧ a.snd • φ = 0 := by
  simp [MvPowerSeries.ext_iff, TrivSqZeroExt.ext_iff, smul_eq_mul, forall_and]

/-- The multiple descends if and only if the infinitesimal part of the scalar annihilates the
series. This allows zero divisors in `R`. -/
@[simp high] -- Apply the descent criterion before `Set.mem_range` introduces an existential.
theorem smul_map_inlHom_mem_range_iff (φ : MvPowerSeries σ R) (a : R[ε]) :
    a • map (inlHom R R) φ ∈ Set.range (map (inlHom R R)) ↔ a.snd • φ = 0 := by
  constructor
  · rintro ⟨ψ, hψ⟩
    exact ((φ.smul_map_inlHom_eq_map_inlHom_iff ψ a).mp hψ.symm).2
  · exact fun h ↦ ⟨a.fst • φ, ((φ.smul_map_inlHom_eq_map_inlHom_iff _ a).mpr ⟨rfl, h⟩).symm⟩

end MvPowerSeries
