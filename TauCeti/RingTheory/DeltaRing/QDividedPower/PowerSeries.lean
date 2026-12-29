/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.DeltaRing.QDividedPower
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.Module.Rat
import TauCeti.RingTheory.PowerSeries.QInteger

/-!
# The `q`-divided power operation on power series

Let `A` be a `ℚ`-algebra with a `δ`-structure on `A⟦X⟧`, and put `q = 1 + X`. Then `[p]_q` is a unit
of `A⟦X⟧`, so the `q`-divided power `γ_q f = φ f / [p]_q - δ f` (`TauCeti.QCrys.gamma`) is defined
for all `f`. This file computes its first coefficients.

## Main results

* `TauCeti.QCrys.qInteger_one_add_X_mul_gamma_add_delta`: the relation `[p]_q (γ_q f + δ f) = φ f`
  for every `f`.
* `TauCeti.QCrys.constantCoeff_gamma_one_add_X`: the constant coefficient of `γ_q f` is `a ^ p / p`,
  where `a` is that of `f`.
* `TauCeti.QCrys.coeff_one_gamma_one_add_X_algebraMap`: the coefficient of `X` in `γ_q x`, for `x`
  in a `δ`-ring `D` with a `δ`-map `D → A⟦X⟧` to the constants.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Section 16, for the operation `γ_q`.
-/

public section

namespace TauCeti.QCrys

open DeltaRing _root_.PowerSeries

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [Algebra ℚ A] [DeltaRing p A⟦X⟧]

/-- The defining relation `[p]_q (γ_q f + δ f) = φ f` at `q = 1 + X`. It holds for every `f`, as
`[p]_q` is a unit of `A⟦X⟧`. -/
theorem qInteger_one_add_X_mul_gamma_add_delta (f : A⟦X⟧) :
    qInteger (1 + X) p * (gamma p (1 + X) f + delta p f) = frobenius p A⟦X⟧ f :=
  pAnalog_mul_gamma <| mem_frobeniusPreimageIdeal.2 <| IsUnit.dvd <|
    isUnit_qInteger_one_add_X_iff.2 (isUnit_natCast_of_ne_zero ℚ hp.out.ne_zero)

/-- Modulo `X`, that is at `q = 1`, the operation `γ_q` is `a ↦ a ^ p / p`. -/
@[simp]
theorem constantCoeff_gamma_one_add_X (f : A⟦X⟧) :
    constantCoeff (gamma p (1 + X) f) = (p : ℚ)⁻¹ • constantCoeff f ^ p := by
  have h := congrArg constantCoeff (qInteger_one_add_X_mul_gamma_add_delta (p := p) f)
  simp only [map_mul, constantCoeff_qInteger_one_add_X, frobenius_apply, map_add, map_pow,
    map_natCast, mul_add] at h
  rw [← add_right_cancel h, inv_natCast_smul_natCast_mul hp.out.ne_zero]

/-- If `D → A⟦X⟧` is a `δ`-map, then for `x ∈ D` the coefficient of `X` in `γ_q x`, where
`q = 1 + X`, is `-((p - 1) / 2) φ x / p`. -/
theorem coeff_one_gamma_one_add_X_algebraMap {D : Type*} [CommRing D] [DeltaRing p D] [Algebra D A]
    (hE : IsDeltaMap p (algebraMap D A⟦X⟧)) (x : D) :
    coeff 1 (gamma p (1 + X) (algebraMap D A⟦X⟧ x)) =
      -((p - 1) / 2 : ℚ) • (p : ℚ)⁻¹ • algebraMap D A (frobenius p D x) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  set g := gamma p (1 + X) (algebraMap D A⟦X⟧ x) + delta p (algebraMap D A⟦X⟧ x) with hg
  have h : qInteger (1 + X) p * g = C (algebraMap D A (frobenius p D x)) := by
    rw [hg, qInteger_one_add_X_mul_gamma_add_delta, ← hE.map_frobenius,
      PowerSeries.algebraMap_apply]
  have hsmul (m : ℕ) (z : A) : (m : A) * z = (m : ℚ) • z := by simp [Algebra.smul_def]
  have h0 : (p : ℚ) • coeff 0 g = algebraMap D A (frobenius p D x) := by
    simpa [coeff_mul, qInteger_one_add_X_eq_cyclotomicSeries, hsmul] using congrArg (coeff 0) h
  have h1 : (p : ℚ) • coeff 1 g + (p.choose 2 : ℚ) • coeff 0 g = 0 := by
    simpa [coeff_mul, qInteger_one_add_X_eq_cyclotomicSeries, hsmul,
      Finset.Nat.antidiagonal_succ] using congrArg (coeff 1) h
  have hδ : coeff 1 (delta p (algebraMap D A⟦X⟧ x)) = 0 := by
    rw [← hE.map_delta, PowerSeries.algebraMap_apply, coeff_C, ite_eq_right one_ne_zero]
  have h2 : coeff 1 (gamma p (1 + X) (algebraMap D A⟦X⟧ x)) = coeff 1 g := by simp [hg, hδ]
  rw [Nat.cast_choose_two] at h1
  rw [h2, ← h0, inv_smul_smul₀ hp0]
  refine smul_right_injective A hp0 ?_
  linear_combination (norm := module) h1

end TauCeti.QCrys
