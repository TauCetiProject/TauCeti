/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.RingTheory.Nakayama
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Finite

/-!
# Successive approximation modulo the powers of an element

Let `r` be an element of a commutative ring `A` such that `A` is `(r)`-adically complete. This file
states facts about `(r)`-adically complete modules in terms of the elements `r ^ k • z`, without
quotients:

* a sequence `x k` with `x (k + 1) - x k ∈ r ^ k M` has a limit in a precomplete module
  (`IsPrecomplete.exists_forall_eq_add_pow_smul`);
* an element which is divisible by all powers of `r` in a Hausdorff module is zero
  (`IsHausdorff.eq_zero_of_forall_exists_eq_pow_smul`).

## References

* [Stacks Project, Tag 0D4A](https://stacks.math.columbia.edu/tag/0D4A) for lifts of finite
  projective modules.
-/

public section

namespace TauCeti

/-- Membership in the `k`-th power of a principal ideal times a module is divisibility by the
`k`-th power of the generator. -/
theorem mem_span_singleton_pow_smul_top_iff_exists {A M : Type*} [CommSemiring A]
    [AddCommMonoid M] [Module A M] {r : A} {k : ℕ} {x : M} :
    x ∈ (Ideal.span {r} ^ k • ⊤ : Submodule A M) ↔ ∃ z, x = r ^ k • z := by
  rw [Ideal.span_singleton_pow, Submodule.mem_span_singleton_smul_top_iff]
  exact exists_congr fun _ ↦ eq_comm

end TauCeti

open TauCeti

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] {r : A}

/-- A sequence `x k` in an `(r)`-adically precomplete module with `x (k + 1) - x k ∈ r ^ k M` has a
limit `L`, that is, `L - x k ∈ r ^ k M` for all `k`. -/
theorem IsPrecomplete.exists_forall_eq_add_pow_smul [IsPrecomplete (Ideal.span {r}) M] {x : ℕ → M}
    (h : ∀ k, ∃ z, x (k + 1) = x k + r ^ k • z) : ∃ L, ∀ k, ∃ z, L = x k + r ^ k • z := by
  obtain ⟨L, hL⟩ := IsPrecomplete.exists_forall_sub_mem_of_succ_sub_mem
    (I := Ideal.span {r}) (u := x) fun k ↦ by
      obtain ⟨z, hz⟩ := h k
      exact mem_span_singleton_pow_smul_top_iff_exists.mpr ⟨z, by rw [hz, add_sub_cancel_left]⟩
  refine ⟨L, fun k ↦ ?_⟩
  obtain ⟨z, hz⟩ := mem_span_singleton_pow_smul_top_iff_exists.mp (hL k)
  exact ⟨-z, by rw [smul_neg, ← hz]; abel⟩

/-- An element of an `(r)`-adically Hausdorff module which is divisible by all powers of `r` is
zero. -/
theorem IsHausdorff.eq_zero_of_forall_exists_eq_pow_smul [IsHausdorff (Ideal.span {r}) M] {x : M}
    (h : ∀ k, ∃ z, x = r ^ k • z) : x = 0 :=
  IsHausdorff.haus' (I := Ideal.span {r}) x fun k ↦
    SModEq.zero.mpr (mem_span_singleton_pow_smul_top_iff_exists.mpr (h k))

namespace TauCeti

section Adic

variable (A : Type*) {M : Type*} [CommRing A] [AddCommGroup M] [Module A M] {p : ℕ}

/-- Successive differences divisible by `p^(k+1)` give a limit modulo every `p^k`. -/
theorem exists_forall_eq_add_pow_nsmul [IsPrecomplete (Ideal.span {(p : A)}) M]
    {x : ℕ → M} (h : ∀ k, ∃ z, x (k + 1) = x k + p ^ (k + 1) • z) :
    ∃ L, ∀ k, ∃ z, L = x k + p ^ k • z := by
  simp only [← Nat.cast_smul_eq_nsmul A, Nat.cast_pow] at h ⊢
  refine IsPrecomplete.exists_forall_eq_add_pow_smul fun k ↦ ?_
  obtain ⟨z, hz⟩ := h k
  exact ⟨(p : A) • z, by rw [hz, pow_succ, mul_smul]⟩

/-- An element divisible by every power of `p` in a separated module vanishes. -/
theorem eq_zero_of_forall_exists_eq_pow_nsmul [IsHausdorff (Ideal.span {(p : A)}) M]
    {x : M} (h : ∀ k, ∃ z, x = p ^ k • z) : x = 0 := by
  simp only [← Nat.cast_smul_eq_nsmul A, Nat.cast_pow] at h
  exact IsHausdorff.eq_zero_of_forall_exists_eq_pow_smul h

end Adic

end TauCeti
