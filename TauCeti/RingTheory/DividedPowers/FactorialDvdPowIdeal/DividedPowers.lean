/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DividedPowers.DPMorphism
public import TauCeti.RingTheory.DividedPowers.FactorialDvdPowIdeal
import TauCeti.RingTheory.DividedPowers.DPMorphism
import TauCeti.RingTheory.DividedPowers.RegularFactorial

/-!
# The largest divided power structure on rings with regular factorials

Let `A` be a commutative semiring in which every factorial `n !` is a regular element (for
instance, a ring in which a natural number `p` is regular and every natural number coprime to `p`
is a unit, via `IsSMulRegular.natCast_of_coprime_isUnit`, or a `p`-torsion-free ring with `p` in its
Jacobson radical, via `fun n ↦ hp.factorial_of_mem_factorialDvdPowIdeal
(TauCeti.natCast_mem_factorialDvdPowIdeal hjac) n`).
For every `x ∈ TauCeti.factorialDvdPowIdeal A` and `n ≠ 0`, the unique `y : A` with
`n ! * y = x ^ n` again lies in `factorialDvdPowIdeal A`
(`TauCeti.mem_factorialDvdPowIdeal_of_factorial_mul_eq_pow`).

Hence `factorialDvdPowIdeal A` carries a unique divided power structure
`TauCeti.dividedPowersFactorialDvdPowIdeal`, which is maximal among all divided power ideals of `A`
and terminal for divided power morphisms into `A`.

## Main definitions

* `TauCeti.dividedPowersFactorialDvdPowIdeal`: the divided power structure on
  `TauCeti.factorialDvdPowIdeal A` when every factorial `n !` is regular in `A`.

## Main results

* `TauCeti.dividedPowersFactorialDvdPowIdeal_dpow_eq_iff`: characterization
  `γₙ(x) = y ↔ n! * y = x ^ n`.
* `DividedPowers.dpow_eq_dividedPowersFactorialDvdPowIdeal_dpow`: every divided power structure on
  an ideal `I` of `A` agrees with `dividedPowersFactorialDvdPowIdeal` on `I`.
* `DividedPowers.isDPMorphism_dividedPowersFactorialDvdPowIdeal`: every ring homomorphism into `A`
  is a divided power morphism from any divided power ideal into `𝔡(A)`.

## References

* P. Berthelot and A. Ogus, *Notes on crystalline cohomology*, Princeton University Press, 1978,
  §3 (divided powers and uniqueness in the absence of torsion).
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
  `src/Lib/PadicComparison/Descent/TestCategory.lean` (`New.Variety.pdIdeal`) and
  `src/Lib/PadicComparison/Crystalline/DividedPowerEnvelope.lean` (`New.Variety.HasUniqueDiv`).
-/

public section

open scoped Nat

namespace TauCeti

section RegularFactorial

variable {A : Type*} [CommSemiring A]

/-- The canonical divided power structure on `TauCeti.factorialDvdPowIdeal A` when every factorial
`n !` is a regular element of `A`, sending `x ∈ 𝔡(A)` to the unique `y` with `n ! * y = x ^ n`. -/
noncomputable def dividedPowersFactorialDvdPowIdeal (h : ∀ n : ℕ, IsSMulRegular A (n ! : A)) :
    DividedPowers (factorialDvdPowIdeal A) :=
  DividedPowers.ofIsSMulRegularFactorial h fun _ hx n hn ↦
    let ⟨y, hy⟩ := mem_factorialDvdPowIdeal.mp hx n
    ⟨y, mem_factorialDvdPowIdeal_of_factorial_mul_eq_pow hx hn (h n) hy.symm, hy.symm⟩

/-- For `x ∈ 𝔡(A)`, the divided power `γₙ(x)` of `dividedPowersFactorialDvdPowIdeal h` is
characterized by `n ! * y = x ^ n`. -/
theorem dividedPowersFactorialDvdPowIdeal_dpow_eq_iff
    (h : ∀ n : ℕ, IsSMulRegular A (n ! : A)) {n : ℕ} {x y : A}
    (hx : x ∈ factorialDvdPowIdeal A) :
    (dividedPowersFactorialDvdPowIdeal h).dpow n x = y ↔ (n ! : A) * y = x ^ n :=
  DividedPowers.ofIsSMulRegularFactorial_dpow_eq_iff h _ hx

/-- Every divided power structure `δ` on any ideal `I` of `A` agrees on `I` with
`dividedPowersFactorialDvdPowIdeal h`. -/
theorem _root_.DividedPowers.dpow_eq_dividedPowersFactorialDvdPowIdeal_dpow
    {I : Ideal A} (δ : DividedPowers I) (h : ∀ n : ℕ, IsSMulRegular A (n ! : A))
    {n : ℕ} {x : A} (hx : x ∈ I) :
    δ.dpow n x = (dividedPowersFactorialDvdPowIdeal h).dpow n x :=
  ((dividedPowersFactorialDvdPowIdeal_dpow_eq_iff h (δ.le_factorialDvdPowIdeal hx)).mpr
    (δ.factorial_mul_dpow_eq_pow hx)).symm

/-- Every ring homomorphism `f : R →+* A` into a commutative semiring with regular factorials is a
divided power morphism from any divided power ideal `(I, δ)` of `R` into
`(𝔡(A), dividedPowersFactorialDvdPowIdeal h)`. -/
theorem _root_.DividedPowers.isDPMorphism_dividedPowersFactorialDvdPowIdeal
    {R : Type*} [CommSemiring R] {I : Ideal R} (δ : DividedPowers I)
    (h : ∀ n : ℕ, IsSMulRegular A (n ! : A)) (f : R →+* A) :
    DividedPowers.IsDPMorphism δ (dividedPowersFactorialDvdPowIdeal h) f :=
  DividedPowers.isDPMorphism_of_isSMulRegular_factorial δ (dividedPowersFactorialDvdPowIdeal h)
    (Ideal.map_le_iff_le_comap.mpr
      (δ.le_factorialDvdPowIdeal.trans (factorialDvdPowIdeal_le_comap f))) h

end RegularFactorial

end TauCeti
