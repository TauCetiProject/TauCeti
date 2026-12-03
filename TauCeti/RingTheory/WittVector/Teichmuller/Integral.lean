/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.Algebra.GroupWithZero.Units.Finite

/-!
# Integrality of Teichmüller lifts

If an element `x` of a commutative ring satisfies `x ^ m = x` for some `m > 1`, then its
Teichmüller lift `WittVector.teichmuller p x` is annihilated by the monic polynomial
`X ^ m - X ∈ ℤ[X]` and is therefore integral over `ℤ`. In particular, every Teichmüller lift over
an algebraic extension of a finite field is integral over `ℤ`.

## Main results

* `WittVector.isIntegral_teichmuller_of_pow_eq_self`: if `x ^ m = x` with `1 < m` in a commutative
  ring `R`, then `WittVector.teichmuller p x` is integral over `ℤ`.
* `WittVector.isIntegral_teichmuller_of_isAlgebraic`: every Teichmüller lift over an algebraic
  extension of a finite field is integral over `ℤ`.

## Provenance

* Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
  PBC), file `src/Lib/LocalGL/Green/FaithfulCharacter.lean` (`New.exists_injective_mulChar`),
  factored out and generalized from `AlgebraicClosure k` to arbitrary commutative rings with
  `x ^ m = x` and arbitrary algebraic extensions of finite fields.
-/

public section

namespace WittVector

/-- If `x ^ m = x` with `1 < m` in a commutative ring `R`, then the Teichmüller lift
`WittVector.teichmuller p x` is integral over `ℤ`. -/
theorem isIntegral_teichmuller_of_pow_eq_self {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    {x : R} {m : ℕ} (hm : 1 < m) (hx : x ^ m = x) : IsIntegral ℤ (teichmuller p x) :=
  ⟨Polynomial.X ^ m - Polynomial.X, Polynomial.monic_X_pow_sub (by simpa using hm), by
    simp [← map_pow, hx]⟩

/-- Every Teichmüller lift of an element of an algebraic extension of a finite field is integral
over `ℤ`. -/
theorem isIntegral_teichmuller_of_isAlgebraic (k : Type*) {K : Type*} [Field k] [Finite k]
    [Field K] [Algebra k K] [Algebra.IsAlgebraic k K] (p : ℕ) [Fact p.Prime] (x : K) :
    IsIntegral ℤ (teichmuller p x) := by
  let F := IntermediateField.adjoin k ({x} : Set K)
  have : Finite F :=
    Module.finite_iff_finite.mp (IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral x))
  let x' : F := ⟨x, IntermediateField.subset_adjoin k {x} (Set.mem_singleton x)⟩
  have hx : x ^ Nat.card F = x := by
    simpa only [IntermediateField.coe_pow] using
      congrArg (fun a : F ↦ (a : K)) (TauCeti.pow_natCard x')
  exact isIntegral_teichmuller_of_pow_eq_self p Finite.one_lt_card hx

end WittVector
