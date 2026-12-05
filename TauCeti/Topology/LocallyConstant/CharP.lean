/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Topology.LocallyConstant.Algebra

import Mathlib.FieldTheory.Finite.Basic

/-!
# Characteristic `p` and perfection for locally constant functions

Locally constant functions on a nonempty topological space with values in a characteristic-`p`
additive monoid with `1` have characteristic `p` (`LocallyConstant.instCharP`). For a prime `p`,
every `ZMod p`-valued locally constant function satisfies `f ^ p = f`
(`LocallyConstant.pow_prime_eq_self`), so `LocallyConstant X (ZMod p)` is a perfect ring of
characteristic `p` (`LocallyConstant.instPerfectRingZMod`).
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

/-- For a prime `p`, the ring `LocallyConstant X (ZMod p)` is perfect: its `p`-th power Frobenius
is the identity. -/
instance instPerfectRingZMod {X : Type*} [TopologicalSpace X] (p : ℕ) [Fact p.Prime] :
    PerfectRing (LocallyConstant X (ZMod p)) p where
  bijective_frobenius := by
    have h : (fun f : LocallyConstant X (ZMod p) ↦ f ^ p) = id := funext pow_prime_eq_self
    simpa only [h] using Function.bijective_id

end LocallyConstant
