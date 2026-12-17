/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.Lie.LinearPart
public import TauCeti.RingTheory.FormalGroup.Lie.ZSMul
import Mathlib.LinearAlgebra.Matrix.CharP

/-!
# The Lie functor is not faithful on the multiplicative formal group

Let `𝔾ₘ(X, Y) = X + Y + XY` be the multiplicative formal group law over a commutative ring `R`.
By `FormalGroup.toPowerSeries_natCast_toFormalLieGroup` and `FormalGroup.nsmulSeries_𝔾ₘ`, the
multiplication-by-`n` endomorphism `[n]` of its formal Lie group has coordinate series
`(1 + X)ⁿ - 1`. When `R` is nontrivial of positive characteristic `c`, the endomorphism `[c]` is
therefore nonzero, since its coefficient of `Xᶜ` is `1`, while its linear part `c` vanishes. So the
ring homomorphism `FormalLieGroup.End.linearPartRingHom` from endomorphisms to matrices of linear
parts is not injective: the Lie functor is not faithful. In prime characteristic `p` the witness
is `[p] = Xᵖ`, and more generally `[pⁿ] = X^(pⁿ)`.

## Main results

* `FormalGroup.toPowerSeries_natCast_toFormalLieGroup_𝔾ₘ_eq_X_pow_of_charP`: in prime
  characteristic `p`, the coordinate of `[pⁿ]` on `𝔾ₘ` is `X^(pⁿ)`.
* `FormalLieGroup.End.linearPartRingHom_not_injective_toFormalLieGroup_𝔾ₘ`: over a nontrivial
  ring of positive characteristic, the linear-part ring homomorphism on the endomorphisms of the
  formal Lie group of `𝔾ₘ` is not injective.

## References

* J. Stix, *A course on finite flat group schemes and p-divisible groups* (2012), §11.3.1,
  pp. 70–71.
-/

public section

open MvPowerSeries

/-- Over a commutative ring of prime characteristic `p`, the multiplication-by-`pⁿ` endomorphism
of the formal Lie group of the multiplicative formal group law is `X ^ (p ^ n)`: the comparison
`FormalGroup.toPowerSeries_natCast_toFormalLieGroup` with
`FormalGroup.nsmulSeries_𝔾ₘ_eq_X_pow_of_charP`. -/
theorem FormalGroup.toPowerSeries_natCast_toFormalLieGroup_𝔾ₘ_eq_X_pow_of_charP
    {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (n : ℕ)
    (i : Fin (𝔾ₘ (R := R)).toFormalLieGroup.dimension) :
    ((p ^ n : ℕ) : (𝔾ₘ (R := R)).toFormalLieGroup.End).toPowerSeries i = X i ^ p ^ n := by
  rw [toPowerSeries_natCast_toFormalLieGroup, nsmulSeries_𝔾ₘ_eq_X_pow_of_charP, map_pow,
    PowerSeries.toMvPowerSeries_X]

namespace TauCeti.FormalLieGroup.End

variable {R : Type*} [CommRing R]

/-- **The Lie functor is not faithful.** Over a nontrivial commutative ring of positive
characteristic `c`, the linear-part ring homomorphism on the endomorphisms of the formal Lie group
of the multiplicative formal group law `𝔾ₘ(X, Y) = X + Y + XY` is not injective.

The witness is the multiplication-by-`c` endomorphism `[c]`. Its linear part is `c = 0`, but by
`FormalGroup.toPowerSeries_natCast_toFormalLieGroup` and `FormalGroup.nsmulSeries_𝔾ₘ` its
coordinate is `(1 + X)ᶜ - 1`, whose coefficient of `Xᶜ` is `1`. In prime characteristic `p` it is
`[p] = Xᵖ` (`FormalGroup.toPowerSeries_natCast_toFormalLieGroup_𝔾ₘ_eq_X_pow_of_charP`). -/
theorem linearPartRingHom_not_injective_toFormalLieGroup_𝔾ₘ (c : ℕ) [CharP R c] (hc : c ≠ 0)
    [Nontrivial R] :
    ¬ Function.Injective (linearPartRingHom (FormalGroup.𝔾ₘ (R := R)).toFormalLieGroup) := by
  let i : Fin (FormalGroup.𝔾ₘ (R := R)).toFormalLieGroup.dimension := ⟨0, by simp⟩
  have : Nonempty (Fin (FormalGroup.𝔾ₘ (R := R)).toFormalLieGroup.dimension) := ⟨i⟩
  intro hinj
  -- The linear part of `[c]` is `c = 0`, so `[c] = 0`.
  have h0 : ((c : ℕ) : (FormalGroup.𝔾ₘ (R := R)).toFormalLieGroup.End) = 0 :=
    hinj (by rw [map_natCast, map_zero, CharP.cast_eq_zero])
  -- Hence `(1 + X)ᶜ = 1`, which fails at the coefficient of `Xᶜ`.
  have h := congrArg (fun f : (FormalGroup.𝔾ₘ (R := R)).toFormalLieGroup.End ↦
    f.toPowerSeries i) h0
  simp only [FormalGroup.toPowerSeries_natCast_toFormalLieGroup, FormalGroup.nsmulSeries_𝔾ₘ,
    Hom.toPowerSeries_zero] at h
  rw [← map_zero (PowerSeries.toMvPowerSeries i), PowerSeries.toMvPowerSeries_inj,
    sub_eq_zero] at h
  have hcoeff := congrArg (PowerSeries.coeff c) h
  rw [show (1 + PowerSeries.X : PowerSeries R) ^ c = ((1 + Polynomial.X) ^ c : Polynomial R) by
      simp, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow, Nat.choose_self, Nat.cast_one,
    PowerSeries.coeff_one] at hcoeff
  simp [hc] at hcoeff

end TauCeti.FormalLieGroup.End
