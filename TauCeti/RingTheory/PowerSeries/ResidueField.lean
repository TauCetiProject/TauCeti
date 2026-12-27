/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# The residue field of a power series ring

For a field `k`, the constant coefficient identifies the residue field of `k⟦X⟧` with `k`
(`PowerSeries.residueFieldOfPowerSeries`). So the residue field has the characteristic of `k`, and
it is algebraically closed if `k` is. Over a local ring of exponential characteristic `p`, raising
the coefficients of a power series to the power `p ^ f` lifts the `p ^ f`-power map of the residue
field (`PowerSeries.residue_map_iterateFrobenius`). The analogue for Witt vectors is
`TauCeti.RingTheory.WittVector.ResidueField`.
-/

public section

open IsLocalRing

namespace PowerSeries

section Field

variable {k : Type*} [Field k]

/-- The residue field of `k⟦X⟧` has the characteristic of `k`. -/
instance charP_residueField (p : ℕ) [CharP k p] : CharP (ResidueField k⟦X⟧) p :=
  charP_of_injective_ringHom
    (f := ((residueFieldOfPowerSeries (k := k)).symm : k →+* ResidueField k⟦X⟧))
    (residueFieldOfPowerSeries (k := k)).symm.injective p

/-- The residue field of `k⟦X⟧` is algebraically closed if `k` is. -/
instance isAlgClosed_residueField [IsAlgClosed k] : IsAlgClosed (ResidueField k⟦X⟧) :=
  .of_ringEquiv k _ residueFieldOfPowerSeries.symm

end Field

/-- Over a local ring, raising the coefficients of a power series to the power `p ^ f` raises its
residue class to the power `p ^ f`. -/
@[simp]
theorem residue_map_iterateFrobenius {R : Type*} [CommRing R] [IsLocalRing R] (p : ℕ) [ExpChar R p]
    (f : ℕ) (x : R⟦X⟧) :
    residue R⟦X⟧ (map (iterateFrobenius R p f) x) = residue R⟦X⟧ x ^ p ^ f := by
  rw [← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff,
    isUnit_iff_constantCoeff]
  simp [iterateFrobenius_def]

end PowerSeries
