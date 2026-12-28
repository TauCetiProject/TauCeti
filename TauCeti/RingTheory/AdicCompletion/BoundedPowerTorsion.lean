/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.Algebra.Module.Submodule.Pointwise

/-!
# A bounded torsion exponent after principal completion

Suppose that multiplication by `r` is injective on `r^k M`. The same holds on the completion,
and the cokernel of the completion map is uniquely divisible by `r`. This allows torsion in
the source of a comparison map to a derived complete module.
-/

public section

open Function Submodule Pointwise

namespace AdicCompletion

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {r : R} {k : ℕ}

/-- Principal completion preserves a given bound on power torsion. -/
theorem bounded_torsion_span_singleton
    (ht : ∀ x : M, r ^ (k + 1) • x = 0 → r ^ k • x = 0)
    (x : AdicCompletion (Ideal.span {r}) M) (hx : r ^ (k + 1) • x = 0) :
    r ^ k • x = 0 := by
  let I := Ideal.span {r}
  refine AdicCompletion.ext fun n ↦ ?_
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val (k + 1 + n))
  have h := congrArg (eval I M (k + 1 + n)) hx
  rw [map_smul, _root_.map_zero, eval_apply, ← hy, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_eq_zero] at h
  rw [Ideal.span_singleton_pow, ideal_span_singleton_smul] at h
  obtain ⟨z, -, hz⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp h
  have he := ht (y - r ^ n • z) (by rw [smul_sub, ← mul_smul, ← pow_add, hz, sub_self])
  rw [smul_sub, sub_eq_zero, smul_comm] at he
  change eval I M n (r ^ k • x) = eval I M n 0
  rw [map_smul, _root_.map_zero, eval_apply,
    val_eq_mk_of_le I (x := x) (Nat.le_add_left n (k + 1)) hy.symm,
    ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
    Ideal.span_singleton_pow, ideal_span_singleton_smul]
  exact (mem_smul_pointwise_iff_exists _ _ _).mpr ⟨_, mem_top, he.symm⟩

/-- Each element of the completion has an approximation with error divisible by `r^n`. -/
theorem exists_eq_of_add_pow_smul (x : AdicCompletion (Ideal.span {r}) M) (n : ℕ) :
    ∃ y : M, ∃ z : AdicCompletion (Ideal.span {r}) M,
      x = of (Ideal.span {r}) M y + r ^ n • z := by
  let I := Ideal.span {r}
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  have h : x - of I M y ∈ (I ^ n • ⊤ : Submodule R (AdicCompletion I M)) := by
    rw [pow_smul_top_eq_ker_eval (fg_span_singleton r), LinearMap.mem_ker, map_sub, eval_of,
      eval_apply, mkQ_apply, hy, sub_self]
  rw [Ideal.span_singleton_pow, ideal_span_singleton_smul] at h
  obtain ⟨z, -, hz⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp h
  exact ⟨y, z, by rw [hz, add_sub_cancel]⟩

/-- Division in the image of the completion map, assuming bounded power torsion. -/
theorem mem_range_of_smul_mem_range_of_bounded_torsion
    (ht : ∀ x : M, r ^ (k + 1) • x = 0 → r ^ k • x = 0)
    {x : AdicCompletion (Ideal.span {r}) M}
    (hx : r • x ∈ LinearMap.range (of (Ideal.span {r}) M)) :
    x ∈ LinearMap.range (of (Ideal.span {r}) M) := by
  let I := Ideal.span {r}
  obtain ⟨m, hm⟩ := hx
  obtain ⟨y, z, hy⟩ := exists_eq_of_add_pow_smul x k
  have hz : of I M (m - r • y) = r ^ (k + 1) • z := by
    rw [_root_.map_sub, map_smul, hm, hy, smul_add, add_sub_cancel_left, pow_succ', mul_smul]
  have h : m - r • y ∈ (I ^ (k + 1) • ⊤ : Submodule R M) := by
    rw [← of_mem_pow_smul_top_iff, hz, Ideal.span_singleton_pow, ideal_span_singleton_smul]
    exact (mem_smul_pointwise_iff_exists _ _ _).mpr ⟨_, mem_top, rfl⟩
  rw [Ideal.span_singleton_pow, ideal_span_singleton_smul] at h
  obtain ⟨w, -, hw⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp h
  have he := bounded_torsion_span_singleton ht (z - of I M w)
    (by rw [smul_sub, ← map_smul, hw, hz, sub_self])
  rw [smul_sub, sub_eq_zero] at he
  exact ⟨y + r ^ k • w, by rw [_root_.map_add, map_smul, hy, he]⟩

/-- For a module with bounded power torsion the cokernel of completion is uniquely
divisible by the generator. -/
theorem bijective_smul_quotient_range_of_bounded_torsion
    (ht : ∀ x : M, r ^ (k + 1) • x = 0 → r ^ k • x = 0) :
    Bijective fun x : AdicCompletion (Ideal.span {r}) M ⧸
        LinearMap.range (of (Ideal.span {r}) M) ↦ r • x := by
  have hsup := range_of_sup_smul_top_eq_top (I := Ideal.span {r}) (fg_span_singleton r) M
  rw [ideal_span_singleton_smul] at hsup
  refine ⟨?_, surjective_smul_quotient_of_sup_smul_top_eq_top hsup le_rfl⟩
  intro x y
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  change r • Submodule.Quotient.mk a = r • Submodule.Quotient.mk b → _
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
    Submodule.Quotient.eq, ← smul_sub]
  exact mem_range_of_smul_mem_range_of_bounded_torsion ht

end AdicCompletion
