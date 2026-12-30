/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.MvPowerSeries.Ideal.LocalOrder
import TauCeti.RingTheory.PowerSeries.Ideal

/-!
# The Krull dimension of a power series ring

For a Noetherian ring `R`, the variable `X` is a non-zero-divisor in the Jacobson radical of
`R⟦X⟧` with quotient `R`, so the Krull dimension of the ring of formal power series is

```text
dim R⟦X⟧ = dim R + 1.
```

This is the power series analogue of Mathlib's `Polynomial.ringKrullDim_of_isNoetherianRing`.
Adjoining the variables one at a time gives `dim R⟦X₁, …, Xₙ⟧ = dim R + n`, the analogue of
`MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite`. Over a field, a power series ring in
`n` variables therefore has dimension exactly `n`.

## Main results

* `PowerSeries.ringKrullDim_of_isNoetherianRing`: for a Noetherian ring `R`,
  `dim R⟦X⟧ = dim R + 1`.
* `TauCeti.MvPowerSeries.ringKrullDim_of_isNoetherianRing_of_finite`: for a Noetherian ring `R` and
  finitely many variables, `dim R⟦X₁, …, Xₙ⟧ = dim R + n`.
* `TauCeti.MvPowerSeries.ringKrullDim_quotient_span_singleton_add_one`: over a Noetherian local ring
  `R`, a hypersurface `g = 0` cut out by a non-zero-divisor `g` with non-unit constant coefficient
  has `dim (R⟦X₁, …, Xₙ⟧ ⧸ (g)) + 1 = dim R + n`.
-/

public section

namespace PowerSeries

variable {R : Type*} [CommRing R]

/-- **The dimension of a power series ring.** Over a Noetherian ring `R`, adjoining a formal power
series variable raises the Krull dimension by exactly one. -/
theorem ringKrullDim_of_isNoetherianRing [IsNoetherianRing R] :
    ringKrullDim R⟦X⟧ = ringKrullDim R + 1 := by
  -- `X` is a non-zero-divisor in the Jacobson radical, so it cuts the dimension down by one, and
  -- the quotient by `X` is `R` through the constant coefficient
  have hX : IsRegular (X : R⟦X⟧) :=
    isRegular_iff_mem_nonZeroDivisors.mpr MvPowerSeries.X_mem_nonZeroDivisors
  have hJ : (X : R⟦X⟧) ∈ Ring.jacobson R⟦X⟧ :=
    Ring.mem_jacobson_iff.mpr fun _ ↦ isUnit_iff_constantCoeff.mpr (by simp)
  rw [← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_jacobson
    hX.left.isSMulRegular hJ, ← ker_constantCoeff,
    ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective constantCoeff_surj)]

end PowerSeries

namespace TauCeti.MvPowerSeries

open _root_.MvPowerSeries

variable {R : Type*} [CommRing R]

/-- **The dimension of a power series ring in finitely many variables.** Over a Noetherian ring
`R`, `dim R⟦X₁, …, Xₙ⟧ = dim R + n`.

The proof is adapted from Mathlib's `MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite`, with
`PowerSeries.ringKrullDim_of_isNoetherianRing` in place of its polynomial counterpart. -/
theorem ringKrullDim_of_isNoetherianRing_of_finite [IsNoetherianRing R] {σ : Type*} [Finite σ] :
    ringKrullDim (MvPowerSeries σ R) = ringKrullDim R + Nat.card σ := by
  induction σ using Finite.induction_empty_option with
  | of_equiv e H =>
    convert ← H using 1
    · exact ringKrullDim_eq_of_ringEquiv (renameEquiv _ e).toRingEquiv
    · rw [Nat.card_congr e]
  | h_empty => simp [ringKrullDim_eq_of_ringEquiv (isEmptyEquiv PEmpty R).toRingEquiv]
  | h_option IH =>
    simp only [Nat.card_eq_fintype_card, Fintype.card_option, Nat.cast_add, Nat.cast_one,
      ← add_assoc] at IH ⊢
    rw [ringKrullDim_eq_of_ringEquiv (optionEquivLeft _ _).toRingEquiv,
      PowerSeries.ringKrullDim_of_isNoetherianRing, IH]

/-- **The dimension of a hypersurface in a power series ring.** Over a Noetherian local ring `R`,
the quotient of `R⟦X₁, …, Xₙ⟧` by a non-zero-divisor `g` with constant coefficient in the maximal
ideal has dimension `dim R + n - 1`, in the form `dim (R⟦X₁, …, Xₙ⟧ ⧸ (g)) + 1 = dim R + n`. -/
theorem ringKrullDim_quotient_span_singleton_add_one [IsLocalRing R] [IsNoetherianRing R]
    {σ : Type*} [Finite σ] {g : MvPowerSeries σ R} (hg : g ∈ nonZeroDivisors (MvPowerSeries σ R))
    (hm : constantCoeff g ∈ IsLocalRing.maximalIdeal R) :
    ringKrullDim (MvPowerSeries σ R ⧸ Ideal.span {g}) + 1 = ringKrullDim R + Nat.card σ := by
  rw [← ringKrullDim_of_isNoetherianRing_of_finite]
  exact ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors hg
    (_root_.MvPowerSeries.mem_maximalIdeal_iff.2 hm)

end TauCeti.MvPowerSeries
