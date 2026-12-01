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

Two ring homomorphisms out of a formal power series ring `R⟦X⟧` into an `I`-adically Hausdorff
commutative ring `S` agree if they agree on constants and send `X` to the same element of `I`.

## Main results

* `RingHom.ext_powerSeries_of_isHausdorff`: adic uniqueness of ring homomorphisms `R⟦X⟧ →+* S`.
-/

public section

open Ideal PowerSeries

namespace RingHom

/-- Two ring homomorphisms out of a power-series ring `R⟦X⟧` into an `I`-adically Hausdorff
commutative ring `S` agree if they agree on constants and send `X` to the same element of `I`. -/
theorem ext_powerSeries_of_isHausdorff {R S : Type*} [CommRing R] [CommRing S] {I : Ideal S}
    [IsHausdorff I S] {φ ψ : R⟦X⟧ →+* S} (hC : ∀ r, φ (C r) = ψ (C r))
    (hX : φ X = ψ X) (hmem : φ X ∈ I) : φ = ψ := by
  have hpoly : φ.comp Polynomial.coeToPowerSeries.ringHom =
      ψ.comp Polynomial.coeToPowerSeries.ringHom :=
    Polynomial.ringHom_ext (fun r ↦ by simpa using hC r) (by simpa using hX)
  ext g
  refine (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n ↦ SModEq.sub_mem.mpr ?_
  rw [smul_eq_mul, Ideal.mul_top]
  have htrunc : φ (PowerSeries.trunc n g : _) = ψ (PowerSeries.trunc n g : _) :=
    RingHom.congr_fun hpoly (PowerSeries.trunc n g)
  set tail := PowerSeries.mk fun i ↦ PowerSeries.coeff (i + n) g
  have hsplit : φ g - ψ g = φ X ^ n * (φ tail - ψ tail) := by
    conv_lhs => rw [g.eq_X_pow_mul_shift_add_trunc n]
    simp only [map_add, map_mul, map_pow, hX, htrunc, add_sub_add_right_eq_sub, mul_sub, tail]
  rw [hsplit]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hmem n)

end RingHom
