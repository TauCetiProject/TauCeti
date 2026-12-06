/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Characteristic `p` and perfection for locally constant functions

Locally constant functions on a nonempty topological space with values in a characteristic-`p`
additive monoid with `1` have characteristic `p` (`LocallyConstant.instCharP`). Locally constant
functions with values in a `p`-perfect commutative monoid form a `p`-perfect monoid
(`LocallyConstant.instPerfectRing`), and for a prime `p`, every `ZMod p`-valued locally constant
function satisfies `f ^ p = f` (`LocallyConstant.pow_prime_eq_self`), `f ^ p ^ n = f`
(`LocallyConstant.pow_prime_pow_eq_self`), and is fixed by the inverse iterated Frobenius
(`LocallyConstant.iterateFrobeniusEquiv_symm_eq_self`).
-/

public section

namespace LocallyConstant

/-- Locally constant functions on a nonempty space with values in a characteristic-`p` additive
monoid with `1` have characteristic `p`. -/
instance instCharP {X : Type*} [TopologicalSpace X] [Nonempty X] {R : Type*} [AddMonoidWithOne R]
    (p : ℕ) [CharP R p] : CharP (LocallyConstant X R) p :=
  ⟨fun n ↦ by
    rw [← CharP.cast_eq_zero_iff R p n]
    exact ⟨fun h ↦ DFunLike.congr_fun h (Classical.arbitrary X), fun h ↦ by ext _; exact h⟩⟩

/-- Every `ZMod p`-valued locally constant function is fixed by the `p`-th power Frobenius when `p`
is prime. -/
@[simp]
theorem pow_prime_eq_self {X : Type*} [TopologicalSpace X] {p : ℕ} [Fact p.Prime]
    (f : LocallyConstant X (ZMod p)) : f ^ p = f := by
  ext x
  exact ZMod.pow_card (f x)

/-- Every `ZMod p`-valued locally constant function is fixed by every iterated `p`-th power
Frobenius when `p` is prime. -/
@[simp]
theorem pow_prime_pow_eq_self {X : Type*} [TopologicalSpace X] {p : ℕ} [Fact p.Prime]
    (f : LocallyConstant X (ZMod p)) (n : ℕ) : f ^ p ^ n = f := by
  ext x
  exact ZMod.pow_card_pow (f x)

/-- Locally constant functions with values in a `p`-perfect commutative monoid form a `p`-perfect
monoid. -/
instance instPerfectRing {X : Type*} [TopologicalSpace X] {R : Type*} [CommMonoid R]
    (p : ℕ) [PerfectRing R p] : PerfectRing (LocallyConstant X R) p where
  bijective_frobenius := by
    refine ⟨fun f g h ↦ ?_, fun f ↦ ?_⟩
    · ext x
      exact PerfectRing.bijective_frobenius.injective (DFunLike.congr_fun h x)
    · refine ⟨f.map (powMulEquiv R p).symm, ?_⟩
      ext x
      exact powMulEquiv_symm_pow_p R p (f x)

/-- Every `ZMod p`-valued locally constant function is fixed by the inverse iterated `p`-th power
Frobenius when `p` is prime. -/
@[simp]
theorem iterateFrobeniusEquiv_symm_eq_self {X : Type*} [TopologicalSpace X] [Nonempty X]
    {p : ℕ} [Fact p.Prime] (f : LocallyConstant X (ZMod p)) (n : ℕ) :
    (iterateFrobeniusEquiv (LocallyConstant X (ZMod p)) p n).symm f = f :=
  (iterateFrobeniusEquiv _ p n).symm_apply_eq.mpr <| by
    rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def, pow_prime_pow_eq_self]

end LocallyConstant
