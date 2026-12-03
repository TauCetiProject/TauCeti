/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import TauCeti.RingTheory.RegularLocalRing.PowerSeries

import Mathlib.RingTheory.KrullDimension.Zero
import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.Ideal.LocalOrder
import TauCeti.RingTheory.MvPowerSeries.NonZeroDivisors

/-!
# Multivariate power series over a regular local ring

Power series in finitely many variables over a regular local ring form a regular local ring:
`R⟦X₀, …, Xₙ⟧` is power series in one variable over `R⟦X₀, …, Xₙ₋₁⟧`
(`MvPowerSeries.finSuccEquiv`), so this follows by induction from the one-variable case
`TauCeti.PowerSeries.isRegularLocalRing`. Any finite type of variables is then reached by
renaming the variables. Over a discrete valuation ring `O`, for instance, `O⟦X₀, …, Xₙ₋₁⟧` is a
regular local ring of dimension `n + 1`; quotients of it by a single element of the maximal ideal
outside its square are again regular, hence domains.

## Main results

* `TauCeti.MvPowerSeries.isRegularLocalRing`: `MvPowerSeries σ R` is a regular local ring for
  every finite type `σ` whenever `R` is.
* `TauCeti.MvPowerSeries.ringKrullDim_le_natCard`: over a field, `MvPowerSeries σ k` has
  dimension at most the number of variables, since its maximal ideal is spanned by the variables.
* `TauCeti.MvPowerSeries.ringKrullDim_pos`: over a field, `MvPowerSeries σ k` has positive
  dimension when there is at least one variable.

## References

* H. Matsumura, *Commutative Ring Theory*, §14 and §15.
-/

public section

namespace TauCeti.MvPowerSeries

variable {R : Type*} [CommRing R] [IsRegularLocalRing R]

/-- Power series in the variables `Fin n`, by induction on `n`. -/
private theorem isRegularLocalRing_fin (n : ℕ) :
    IsRegularLocalRing (MvPowerSeries (Fin n) R) := by
  induction n with
  | zero => exact .of_ringEquiv (_root_.MvPowerSeries.isEmptyEquiv (Fin 0) R).symm.toRingEquiv
  | succ n ih =>
    exact .of_ringEquiv (_root_.MvPowerSeries.finSuccEquiv R n).symm.toRingEquiv

/-- **Power series in finitely many variables over a regular local ring form a regular local
ring.** -/
instance isRegularLocalRing (σ : Type*) [Finite σ] :
    IsRegularLocalRing (MvPowerSeries σ R) :=
  have := isRegularLocalRing_fin (R := R) (Nat.card σ)
  .of_ringEquiv (_root_.MvPowerSeries.renameEquiv R (Finite.equivFin σ).symm).toRingEquiv

/-- Power series in finitely many variables over a field have Krull dimension at most the number
of variables: the maximal ideal is spanned by the variables, and the dimension of a regular local
ring is the minimal number of generators of its maximal ideal. -/
theorem ringKrullDim_le_natCard (k σ : Type*) [Field k] [Finite σ] :
    ringKrullDim (MvPowerSeries σ k) ≤ Nat.card σ := by
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal,
    _root_.MvPowerSeries.maximalIdeal_eq_span_range_X, ← Set.image_univ]
  exact_mod_cast (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans
    ((Set.ncard_image_le Set.finite_univ).trans (by simp))

/-- Power series in at least one variable over a field have positive Krull dimension: they form a
domain, and it is not a field because a variable is a nonzero nonunit. -/
theorem ringKrullDim_pos (k σ : Type*) [Field k] [Nonempty σ] :
    0 < ringKrullDim (MvPowerSeries σ k) := by
  by_contra h
  have : Ring.KrullDimLE 0 (MvPowerSeries σ k) := Ring.krullDimLE_iff.mpr (not_lt.mp h)
  obtain ⟨i⟩ := ‹Nonempty σ›
  obtain ⟨f, hf⟩ := (Ring.KrullDimLE.isField_of_isDomain (R := MvPowerSeries σ k)).mul_inv_cancel
    (_root_.MvPowerSeries.X_ne_zero i)
  simpa using congrArg _root_.MvPowerSeries.constantCoeff hf

end TauCeti.MvPowerSeries
