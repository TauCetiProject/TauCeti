/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.Regular.Pair

/-!
# Weakly regular pairs `(p, ξ)` in `ℤ_[p]`-algebras

In a `ℤ_[p]`-algebra `A` a positive integer `N` is a unit times a power of `p`, so divisibility by
`N` in `A` is divisibility by a power of `p`. If `(p, ξ)` is a weakly regular pair on `A`, every
power `ξ ^ m` is regular modulo every power of `p`, so `N ∣ x * ξ ^ m` forces `N ∣ x`
(`RingTheory.Sequence.IsWeaklyRegular.natCast_dvd_of_dvd_mul_pow`). This is the step that clears
denominators in the relations between the divided powers `ξ ^ n / n!` of `ξ`.
-/

public section

open RingTheory.Sequence

namespace RingTheory.Sequence.IsWeaklyRegular

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Algebra ℤ_[p] A] {ξ : A}

/-- In a `ℤ_[p]`-algebra with a weakly regular pair `(p, ξ)`, a positive integer `N` dividing
`x * ξ ^ m` divides `x`. -/
theorem natCast_dvd_of_dvd_mul_pow (h : IsWeaklyRegular A [(p : A), ξ]) {N : ℕ}
    (hN : N ≠ 0) (m : ℕ) {x : A} (hx : (N : A) ∣ x * ξ ^ m) : (N : A) ∣ x := by
  have hN' : (N : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hNA : (N : A) =
      algebraMap ℤ_[p] A (PadicInt.unitCoeff hN') * (p : A) ^ (N : ℤ_[p]).valuation := by
    rw [← map_natCast (algebraMap ℤ_[p] A), ← map_natCast (algebraMap ℤ_[p] A) p, ← map_pow,
      ← map_mul, ← PadicInt.unitCoeff_spec hN']
  rw [hNA, ((PadicInt.unitCoeff hN').isUnit.map _).mul_left_dvd] at hx ⊢
  obtain ⟨c, hc⟩ := hx
  obtain ⟨d, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1
    (TauCeti.isSMulRegular_quotSMulTop_iff.1 (h.isSMulRegular_quotSMulTop_pow _ m) x c
      (by rw [smul_eq_mul, smul_eq_mul, ← hc, mul_comm]))
  exact ⟨d, rfl⟩

end RingTheory.Sequence.IsWeaklyRegular
