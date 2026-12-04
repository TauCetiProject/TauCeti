/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Binomial
public import TauCeti.RingTheory.LambdaRing.Basic
import TauCeti.RingTheory.Binomial

/-!
# The binomial pre-λ structure

On a commutative binomial ring `R` the generalized binomial coefficients `λⁿ x = (x choose n)`
form a pre-λ structure, with total operation `λ_t x = (1 + t)ˣ`. The sum law is the
Chu–Vandermonde identity. This is the pre-λ structure of `ℤ` used as the rank target of
projective `K₀`, and its pointwise form on locally constant integer-valued functions is the
target of the rank augmentation.

Every ring homomorphism between binomial rings is a morphism of binomial structures, and `1` is
a line element. The operations are not additive: `λ² 2 = 1` while `λ² 1 + λ² 1 = 0`.

Conversely, in any pre-λ structure in which `1` is a line element, `λ_t 1 = 1 + t`, the integers
carry the binomial operations: the canonical ring homomorphism `ℤ → A` is a morphism from the
binomial structure, so `λⁿ m = (m choose n)` for every integer `m`. For a negative integer `-m`,
`m ≥ 1`, this is `λⁿ (-m) = (-1)ⁿ (m + n - 1 choose n)`.

## Main definitions

* `TauCeti.PreLambdaStructure.binomial R`: the binomial pre-λ structure on a binomial ring.
* `TauCeti.PreLambdaStructure.binomialHom`: a ring homomorphism between binomial rings, as a
  morphism of binomial pre-λ structures.
* `TauCeti.PreLambdaStructure.intCastHom`: if `1` is a line element of `Λ`, the canonical ring
  homomorphism `ℤ → A` as a morphism from the binomial structure to `Λ`.

## Main results

* `TauCeti.PreLambdaStructure.lambda_intCast_of_isLine_one`,
  `TauCeti.PreLambdaStructure.lambda_natCast_of_isLine_one` and
  `TauCeti.PreLambdaStructure.lambda_neg_natCast_sub_one_of_isLine_one`: the operations on
  integers when `1` is a line element.

## References

* C. A. Weibel, *The K-book*, §II.4.
* J. Elliott, *Binomial rings, integer-valued polynomials, and λ-rings*,
  J. Pure Appl. Algebra 207 (2006).
-/

public noncomputable section

open PowerSeries

namespace TauCeti

namespace PreLambdaStructure

variable (R : Type*) [CommRing R] [BinomialRing R]
variable {S : Type*} [CommRing S] [BinomialRing S]

/-- The binomial pre-λ structure `λⁿ x = (x choose n)` on a binomial ring. -/
def binomial : PreLambdaStructure R where
  lambda n x := Ring.choose x n
  lambda_zero := Ring.choose_zero_right
  lambda_one := Ring.choose_one_right
  lambda_add n x y := Ring.add_choose_eq n (Commute.all x y)

variable {R}

@[simp]
theorem binomial_lambda (n : ℕ) (x : R) : (binomial R).lambda n x = Ring.choose x n :=
  (rfl)

/-- The total operation of the binomial structure is the binomial series `(1 + t)ˣ`. -/
theorem totalSeries_binomial (x : R) : (binomial R).totalSeries x = binomialSeries R x := by
  ext n
  simp

/-- On natural numbers the binomial operations are the ordinary binomial coefficients. -/
theorem binomial_lambda_natCast (n k : ℕ) : (binomial R).lambda n (k : R) = k.choose n := by
  simp [Ring.choose_natCast]

/-- `1` is a line element of the binomial structure: `λ_t 1 = 1 + t`. -/
@[simp]
theorem isLine_binomial_one : (binomial R).IsLine 1 :=
  (isLine_iff _).2 fun _ hn => Ring.choose_one_of_two_le R hn

/-- `λ² 2 = 1` in the binomial structure. Together with `λ² 1 = 0` (`isLine_binomial_one`), this
shows that `λ²` is not additive in any nonzero binomial ring. -/
theorem binomial_lambda_two_two : (binomial R).lambda 2 2 = 1 := by
  rw [← Nat.cast_ofNat (R := R) (n := 2), binomial_lambda_natCast]
  simp

/-- A ring homomorphism between binomial rings commutes with the binomial operations. -/
def binomialHom (f : R →+* S) : PreLambdaHom (binomial R) (binomial S) where
  __ := f
  map_lambda' n x := Ring.map_choose f x n

@[simp]
theorem coe_binomialHom (f : R →+* S) : ⇑(binomialHom f) = f :=
  (rfl)

/-! ### The integers in a structure with `1` a line element -/

section IntCast

variable {A : Type*} [CommRing A] (Λ : PreLambdaStructure A)

/-- If `1` is a line element of a pre-λ structure `Λ` on `A`, the canonical ring homomorphism
`ℤ → A` is a morphism from the binomial structure: `λⁿ m = (m choose n)` for every integer `m`. -/
def intCastHom (h : Λ.IsLine 1) : PreLambdaHom (binomial ℤ) Λ :=
  PreLambdaHom.ofClosure (Int.castRingHom A) (s := {1})
    (by rw [← AddSubgroup.zmultiples_eq_closure, Int.zmultiples_one]) <| by
    rintro _ rfl
    simp [isLine_binomial_one.totalSeries_eq, h.totalSeries_eq]

@[simp]
theorem coe_intCastHom (h : Λ.IsLine 1) : ⇑(Λ.intCastHom h) = Int.cast := by
  rw [intCastHom, PreLambdaHom.coe_ofClosure, Int.coe_castRingHom]

variable {Λ}

/-- If `1` is a line element, the operations on an integer `m` are the binomial coefficients
`λⁿ m = (m choose n)`. -/
theorem lambda_intCast_of_isLine_one (h : Λ.IsLine 1) (n : ℕ) (m : ℤ) :
    Λ.lambda n (m : A) = (Ring.choose m n : ℤ) := by
  simpa using ((Λ.intCastHom h).map_lambda n m).symm

/-- If `1` is a line element, the operations on a natural number `k` are the binomial coefficients
`λⁿ k = (k choose n)`. -/
theorem lambda_natCast_of_isLine_one (h : Λ.IsLine 1) (n k : ℕ) :
    Λ.lambda n (k : A) = (k.choose n : A) := by
  simpa [Ring.choose_natCast] using lambda_intCast_of_isLine_one h n k

/-- If `1` is a line element, the operations on a negative integer `-m`, `m = k + 1 ≥ 1`, are
`λⁿ (-m) = (-1)ⁿ (m + n - 1 choose n)`. -/
theorem lambda_neg_natCast_sub_one_of_isLine_one (h : Λ.IsLine 1) (n k : ℕ) :
    Λ.lambda n (-(k : A) - 1) = (-1) ^ n * ((k + n).choose n : A) := by
  have := lambda_intCast_of_isLine_one h n (-(k : ℤ) - 1)
  push_cast [TauCeti.Ring.choose_neg_natCast_sub_one] at this
  exact this

end IntCast

end PreLambdaStructure

end TauCeti
