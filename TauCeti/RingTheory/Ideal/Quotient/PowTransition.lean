/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition

import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# The ideal-power filtration and its quotients

The submodules `I ^ (n + 1) • ⊤` form a decreasing filtration. This monotonicity supplies the
inclusions used to construct the transition maps between successive quotients.

For an ideal `I` of a commutative ring `B` and an element `a ∈ I ^ n`, multiplication by `a`
descends to a `B`-linear map `B ⧸ I ^ m → B ⧸ I ^ (n + m)`. If `a` is a nonzerodivisor generating
`I ^ n`, the sequence `0 → B ⧸ I ^ m --· a--> B ⧸ I ^ (n + m) → B ⧸ I ^ n → 0` is exact.

## Main results

* `Ideal.pow_succ_smul_top_antitone`: the filtration `n ↦ I ^ (n + 1) • ⊤` is decreasing.
* `Ideal.le_comap_mulLeft_pow_add`: multiplication by `a ∈ I ^ n` carries `I ^ m` into
  `I ^ (n + m)`.
* `Ideal.mapQ_mulLeft_pow_add_injective`, `Ideal.exact_mapQ_mulLeft_pow_add`: exactness of
  `0 → B ⧸ I ^ m → B ⧸ I ^ (n + m) → B ⧸ I ^ n` when `a` generates `I ^ n`, at `B ⧸ I ^ m` if `a`
  is moreover a nonzerodivisor.
-/

public section

namespace Ideal

variable {A : Type*} [Ring A] (I : Ideal A)
variable (M : Type*) [AddCommGroup M] [Module A M]

/-- The `I`-adic filtration `n ↦ I^{n+1} M` of `M` is decreasing. -/
theorem pow_succ_smul_top_antitone :
    Antitone fun n : ℕ ↦ (I ^ (n + 1) • ⊤ : Submodule A M) :=
  fun _ _ h ↦ Submodule.pow_smul_top_le I M (Nat.add_le_add_right h 1)

/-- Multiplication by an element `a ∈ I ^ n` carries `I ^ m` into `I ^ (n + m)`. This is the
compatibility condition under which `LinearMap.mulLeft B a` descends, via `Submodule.mapQ`, to a
`B`-linear map `B ⧸ I ^ m → B ⧸ I ^ (n + m)`. -/
theorem le_comap_mulLeft_pow_add {B : Type*} [CommSemiring B] {I : Ideal B} {a : B} {n : ℕ}
    (ha : a ∈ I ^ n) (m : ℕ) :
    I ^ m ≤ Submodule.comap (LinearMap.mulLeft B a) (I ^ (n + m)) := fun x hx ↦ by
  rw [Submodule.mem_comap, LinearMap.mulLeft_apply, pow_add]
  exact mul_mem_mul ha hx

section CommRing

variable {B : Type*} [CommRing B] {I : Ideal B} {a : B} {n : ℕ}

/-- If a nonzerodivisor `a` generates `I ^ n`, multiplication by `a` induces an injective
`B`-linear map `B ⧸ I ^ m → B ⧸ I ^ (n + m)`. -/
theorem mapQ_mulLeft_pow_add_injective (ha : IsLeftRegular a) (hI : I ^ n = span {a}) (m : ℕ) :
    Function.Injective (Submodule.mapQ (I ^ m) (I ^ (n + m)) (LinearMap.mulLeft B a)
      (le_comap_mulLeft_pow_add (hI ▸ mem_span_singleton_self a) m)) := by
  refine (Submodule.mapQ_injective_iff _ _ _ _).mpr fun x hx ↦ ?_
  rw [Submodule.mem_comap, LinearMap.mulLeft_apply, pow_add, hI, mem_span_singleton_mul] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  exact ha hxy ▸ hy

/-- If `a` generates `I ^ n`, the sequence `B ⧸ I ^ m → B ⧸ I ^ (n + m) → B ⧸ I ^ n`, whose first
map is multiplication by `a` and whose second map is the quotient map, is exact. -/
theorem exact_mapQ_mulLeft_pow_add (hI : I ^ n = span {a}) (m : ℕ) :
    Function.Exact (Submodule.mapQ (I ^ m) (I ^ (n + m)) (LinearMap.mulLeft B a)
        (le_comap_mulLeft_pow_add (hI ▸ mem_span_singleton_self a) m))
      (Submodule.factor (pow_le_pow_right (I := I) (n.le_add_right m))) := by
  rw [LinearMap.exact_iff, Submodule.factor, Submodule.ker_mapQ, Submodule.comap_id,
    Submodule.range_mapQ]
  -- `LinearMap.mulLeft B a` is by definition the map `LinearMap.mul B B a` of `Ideal.range_mul'`.
  have hr : LinearMap.range (LinearMap.mulLeft B a) = span {a} := range_mul' a
  rw [hr, hI]

end CommRing

end Ideal
