/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import TauCeti.Algebra.CharP.Frobenius.PowRingHom

/-!
# The `p`-th power map and quotient rings

Let `B` be a commutative ring in which a prime `p` is zero, and let `I` be an ideal of `B` with
`I ^ p = ⊥`, for instance a square-zero ideal. Two lifts of an element of `B ⧸ I` differ by some
`i ∈ I`, and `i ^ p = 0`, so their `p`-th powers agree. The `p`-th power map `TauCeti.powRingHom`
of `B` therefore factors through `B ⧸ I` as a ring homomorphism `B ⧸ I →+* B`.

In the other direction, for an ideal `J` of a commutative ring `B` with `p ∈ J`, the `p`-th power
map of `B ⧸ J`, in which `p` vanishes, after the projection is a ring homomorphism `B →+* B ⧸ J`,
`b ↦ [b ^ p]`; no ring here need have characteristic `p`. For `p = 2` and `J = (2)` it is the
Frobenius modulo two `R →+* R ⧸ 2R`, `r ↦ r ^ 2`, of every commutative ring `R`. A module over
`R ⧸ 2R`, such as the `2`-torsion of an `R`-module, becomes an `R`-module through it, with `r`
acting by `r ^ 2`: the Frobenius twist used for forms in characteristic-free hermitian K-theory.

## Main definitions

* `Ideal.Quotient.powLift`: the ring homomorphism `B ⧸ I →+* B` sending the class of `b` to
  `b ^ p`.
* `Ideal.Quotient.powMk`: the ring homomorphism `B →+* B ⧸ J`, `b ↦ [b ^ p]`, for `p ∈ J`.
* `TauCeti.frobeniusModTwo`: the Frobenius modulo two `R →+* R ⧸ 2R`, `r ↦ r ^ 2`.

## References

* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus,
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, Remark R.7.
-/

public section

namespace Ideal.Quotient

variable {B : Type*} [CommRing B] (p : ℕ) [Fact p.Prime]

/-- Modulo an ideal `I` with `I ^ p = ⊥` of a ring in which the prime `p` vanishes, the `p`-th
power of a lift does not depend on the lift: the `p`-th power map factors through `B ⧸ I`. -/
def powLift (hpB : (p : B) = 0) {I : Ideal B} (hI : I ^ p = ⊥) : B ⧸ I →+* B :=
  lift I (TauCeti.powRingHom B p hpB) fun i hi ↦ by simpa [hI] using pow_mem_pow hi p

variable (hpB : (p : B) = 0) {I : Ideal B} (hI : I ^ p = ⊥)

/-- `powLift` sends the class of `b` to `b ^ p`. -/
@[simp]
theorem powLift_mk (b : B) : powLift p hpB hI (mk I b) = b ^ p := by
  rw [powLift, lift_mk, TauCeti.powRingHom_apply]

/-- Reducing `powLift p hpB hI z` modulo `I` gives `z ^ p`. -/
@[simp]
theorem mk_powLift (z : B ⧸ I) : mk I (powLift p hpB hI z) = z ^ p := by
  obtain ⟨b, rfl⟩ := mk_surjective z
  rw [powLift_mk, map_pow]

section PowMk

variable {J : Ideal B} (hpJ : (p : B) ∈ J)

/-- For an ideal `J` containing the prime `p`, the ring homomorphism `B →+* B ⧸ J`,
`b ↦ [b ^ p]`: the `p`-th power map `TauCeti.powRingHom` of `B ⧸ J`, in which `p` vanishes, after
the projection. -/
def powMk : B →+* B ⧸ J :=
  (TauCeti.powRingHom (B ⧸ J) p (by rw [← map_natCast (mk J), eq_zero_iff_mem]; exact hpJ)).comp
    (mk J)

/-- `powMk` sends `b` to the class of `b ^ p`. -/
@[simp]
theorem powMk_apply (b : B) : powMk p hpJ b = mk J (b ^ p) := by
  rw [powMk, RingHom.comp_apply, TauCeti.powRingHom_apply, map_pow]

end PowMk

end Ideal.Quotient

namespace TauCeti

variable (R : Type*) [CommRing R]

/-- The Frobenius modulo `2`: the ring homomorphism `R →+* R ⧸ 2R`, `r ↦ r ^ 2`, which is
`Ideal.Quotient.powMk` for `p = 2` and `J = (2)`. -/
def frobeniusModTwo : R →+* R ⧸ Ideal.span {(2 : R)} :=
  Ideal.Quotient.powMk 2 (by simp)

variable {R}

/-- The Frobenius modulo `2` sends `r` to the class of `r ^ 2`. -/
theorem frobeniusModTwo_apply (r : R) :
    frobeniusModTwo R r = Ideal.Quotient.mk (Ideal.span {(2 : R)}) (r ^ 2) := by
  rw [frobeniusModTwo, Ideal.Quotient.powMk_apply]

end TauCeti
