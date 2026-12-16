/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Ring maps out of the localization of `ℕ` at a prime ideal `(p)`

Let `(p)` be a prime ideal of `ℕ` and `S` a localization of `ℕ` at `(p)`; for a prime number `p`
this is the semiring `ℕ₍ₚ₎`. Ring maps `S →+* A` correspond to the commutative semirings `A` in
which every natural number not divisible by `p` is a unit: such an `A` receives exactly one ring
map from `S`, the lift of `Nat.cast` along `ℕ → S`.

## Main definitions

* `TauCeti.IsLocalization.AtPrime.liftNatCast`: the ring map `S →+* A` when every natural number
  not divisible by `p` is a unit of `A`.

## Main results

* `TauCeti.IsLocalization.AtPrime.eq_liftNatCast`: it is the only ring map `S →+* A`.
-/

public section

namespace TauCeti.IsLocalization.AtPrime

variable (p : ℕ) [(Ideal.span {p}).IsPrime] (S : Type*) [CommSemiring S] [Algebra ℕ S]
  [IsLocalization.AtPrime S (Ideal.span {p})] {A : Type*} [CommSemiring A]

/-- The ring map from a localization `S` of `ℕ` at the prime ideal `(p)` to a commutative semiring
`A` in which every natural number not divisible by `p` is a unit: the lift of `Nat.cast` along
`ℕ → S`. It sends `(m : S)` to `(m : A)` (`map_natCast`), and it is the only ring map `S →+* A`
(`TauCeti.IsLocalization.AtPrime.eq_liftNatCast`). -/
noncomputable def liftNatCast (h : ∀ m : ℕ, ¬ p ∣ m → IsUnit (m : A)) : S →+* A :=
  _root_.IsLocalization.lift (M := (Ideal.span {p}).primeCompl) (g := Nat.castRingHom A)
    fun m ↦ h m fun hdvd ↦ m.property (Ideal.mem_span_singleton.mpr hdvd)

/-- Every ring map from a localization `S` of `ℕ` at the prime ideal `(p)` to `A` is
`TauCeti.IsLocalization.AtPrime.liftNatCast`. -/
theorem eq_liftNatCast (h : ∀ m : ℕ, ¬ p ∣ m → IsUnit (m : A)) (g : S →+* A) :
    g = liftNatCast p S h :=
  _root_.IsLocalization.ringHom_ext (Ideal.span {p}).primeCompl (ext_nat _ _)

end TauCeti.IsLocalization.AtPrime
