/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Adically separated homomorphisms out of power series

Two ring homomorphisms out of a formal power series ring `R⟦X⟧` that agree on constants and on `X`
differ on any series `g` by a multiple of `φ X ^ n` (`RingHom.powerSeries_sub_eq_pow_mul_shift`).
In particular, if the target is an `I`-adically Hausdorff commutative ring `S` and `φ X ∈ I`, then
`φ = ψ` (`RingHom.ext_powerSeries_of_isHausdorff`).

## Main results

* `RingHom.powerSeries_sub_eq_pow_mul_shift`: truncation-tail factorization of `φ g - ψ g`.
* `RingHom.ext_powerSeries_of_isHausdorff`: adic uniqueness of ring homomorphisms `R⟦X⟧ →+* S`.

## References

* Adapted from `New.Lift.Chart.powerSeries_ringHom_ext_of_isHausdorff` in
  `src/Lib/PadicHodge/Kisin/Charts.lean` of grh-lean (https://github.com/lsernau/grh-lean,
  Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from `W(O_C♭)` to any `I`-adically
  Hausdorff commutative ring `S` and semiring `R`.
-/

public section

open Ideal PowerSeries

namespace RingHom

/-- If two ring homomorphisms out of `R⟦X⟧` agree on constants and on `X`, then the difference of
their images on any power series `g` factors through `φ X ^ n`. -/
theorem powerSeries_sub_eq_pow_mul_shift {R S : Type*} [Semiring R] [Ring S]
    {φ ψ : R⟦X⟧ →+* S} (hC : ∀ r, φ (C r) = ψ (C r)) (hX : φ X = ψ X) (g : R⟦X⟧) (n : ℕ) :
    φ g - ψ g = φ X ^ n *
      (φ (PowerSeries.mk fun i ↦ coeff (i + n) g) -
        ψ (PowerSeries.mk fun i ↦ coeff (i + n) g)) := by
  have hpoly : φ.comp Polynomial.coeToPowerSeries.ringHom =
      ψ.comp Polynomial.coeToPowerSeries.ringHom :=
    Polynomial.ringHom_ext (fun r ↦ by simpa using hC r) (by simpa using hX)
  have htrunc : φ (PowerSeries.trunc n g : _) = ψ (PowerSeries.trunc n g : _) :=
    RingHom.congr_fun hpoly (PowerSeries.trunc n g)
  conv_lhs => rw [g.eq_X_pow_mul_shift_add_trunc n]
  simp only [map_add, map_mul, map_pow, hX, htrunc, add_sub_add_right_eq_sub, mul_sub]

/-- Two ring homomorphisms out of a power-series ring `R⟦X⟧` into an `I`-adically Hausdorff
commutative ring `S` agree if they agree on constants and send `X` to the same element of `I`. -/
theorem ext_powerSeries_of_isHausdorff {R S : Type*} [Semiring R] [CommRing S] {I : Ideal S}
    [IsHausdorff I S] {φ ψ : R⟦X⟧ →+* S} (hC : ∀ r, φ (C r) = ψ (C r))
    (hX : φ X = ψ X) (hmem : φ X ∈ I) : φ = ψ := by
  ext g
  refine (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n ↦ SModEq.sub_mem.mpr ?_
  rw [smul_eq_mul, Ideal.mul_top, powerSeries_sub_eq_pow_mul_shift hC hX g n]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hmem n)

end RingHom
