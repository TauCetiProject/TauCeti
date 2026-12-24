/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# Quotients by powers of an ideal

For an ideal `I` of a commutative ring `B` and an element `a ∈ I ^ n`, multiplication by `a`
descends to a `B`-linear map `B ⧸ I ^ m → B ⧸ I ^ (n + m)`. If `a` is a nonzerodivisor generating
`I ^ n`, the sequence `0 → B ⧸ I ^ m --· a--> B ⧸ I ^ (n + m) → B ⧸ I ^ n → 0` is exact.

For an ideal `P` of a commutative ring `B` and an element `a ∈ P ^ n`, multiplication by `a`
descends to a `B`-linear map `B ⧸ P → B ⧸ P ^ (n + 1)`. This file also studies the sequence

`0 → B ⧸ P --· a--> B ⧸ P ^ (n + 1) → B ⧸ P ^ n → 0`

for `a ∈ P ^ n`. When `P` is maximal, the first map is injective exactly when `a ∉ P ^ (n + 1)`.
When `P` is a nonzero prime of a Dedekind domain, where `P ^ n / P ^ (n + 1)` is a one-dimensional
`B ⧸ P`-vector space, the sequence is exact in the middle exactly when `a ∉ P ^ (n + 1)`, that is,
when the class of `a` spans `P ^ n / P ^ (n + 1)`.

## Main results

* `Ideal.le_comap_mulLeft_pow_add`: multiplication by `a ∈ I ^ n` carries `I ^ m` into
  `I ^ (n + m)`.
* `Ideal.mapQ_mulLeft_pow_add_injective`, `Ideal.exact_mapQ_mulLeft_pow_add`: exactness of
  `0 → B ⧸ I ^ m → B ⧸ I ^ (n + m) → B ⧸ I ^ n` when `a` is a nonzerodivisor generating `I ^ n`.
* `Ideal.le_comap_mulLeft_pow_succ`: multiplication by `a ∈ I ^ n` carries `I` into `I ^ (n + 1)`.
* `Ideal.mapQ_mulLeft_pow_succ_injective_iff`: for `P` maximal, multiplication by `a` is injective
  on `B ⧸ P → B ⧸ P ^ (n + 1)` if and only if `a ∉ P ^ (n + 1)`.
* `Ideal.exact_mapQ_mulLeft_pow_succ_iff`: for `P` a nonzero prime of a Dedekind domain, the
  sequence `B ⧸ P → B ⧸ P ^ (n + 1) → B ⧸ P ^ n` is exact if and only if `a ∉ P ^ (n + 1)`.
-/

public section

namespace Ideal

/-- Multiplication by an element `a ∈ I ^ n` carries `I ^ m` into `I ^ (n + m)`. This is the
compatibility condition under which `LinearMap.mulLeft B a` descends, via `Submodule.mapQ`, to a
`B`-linear map `B ⧸ I ^ m → B ⧸ I ^ (n + m)`. -/
theorem le_comap_mulLeft_pow_add {B : Type*} [CommSemiring B] {I : Ideal B} {a : B} {n : ℕ}
    (ha : a ∈ I ^ n) (m : ℕ) :
    I ^ m ≤ Submodule.comap (LinearMap.mulLeft B a) (I ^ (n + m)) := fun x hx ↦ by
  rw [Submodule.mem_comap, LinearMap.mulLeft_apply, pow_add]
  exact mul_mem_mul ha hx

/-- Multiplication by an element `a ∈ I ^ n` carries `I` into `I ^ (n + 1)`. This is the
compatibility condition under which `LinearMap.mulLeft B a` descends, via `Submodule.mapQ`, to a
`B`-linear map `B ⧸ I → B ⧸ I ^ (n + 1)`. -/
theorem le_comap_mulLeft_pow_succ {B : Type*} [CommSemiring B] {I : Ideal B} {a : B} {n : ℕ}
    (ha : a ∈ I ^ n) : I ≤ Submodule.comap (LinearMap.mulLeft B a) (I ^ (n + 1)) := by
  simpa using le_comap_mulLeft_pow_add ha 1

variable {B : Type*} [CommRing B] {P : Ideal B} {a : B} {n : ℕ}

/-- If a nonzerodivisor `a` generates `P ^ n`, multiplication by `a` induces an injective
`B`-linear map `B ⧸ P ^ m → B ⧸ P ^ (n + m)`. -/
theorem mapQ_mulLeft_pow_add_injective (ha : IsLeftRegular a) (hP : P ^ n = span {a}) (m : ℕ) :
    Function.Injective (Submodule.mapQ (P ^ m) (P ^ (n + m)) (LinearMap.mulLeft B a)
      (le_comap_mulLeft_pow_add (hP ▸ mem_span_singleton_self a) m)) := by
  refine (injective_iff_map_eq_zero _).mpr <| (Submodule.Quotient.mk_surjective _).forall.mpr
    fun x hx ↦ ?_
  rw [Submodule.mapQ_apply, LinearMap.mulLeft_apply, Submodule.Quotient.mk_eq_zero, pow_add, hP,
    mem_span_singleton_mul] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  exact (Submodule.Quotient.mk_eq_zero _).mpr (ha hxy ▸ hy)

/-- If `a` generates `P ^ n`, the sequence `B ⧸ P ^ m → B ⧸ P ^ (n + m) → B ⧸ P ^ n`, whose first
map is multiplication by `a` and whose second map is the quotient map, is exact. -/
theorem exact_mapQ_mulLeft_pow_add (hP : P ^ n = span {a}) (m : ℕ) :
    Function.Exact (Submodule.mapQ (P ^ m) (P ^ (n + m)) (LinearMap.mulLeft B a)
        (le_comap_mulLeft_pow_add (hP ▸ mem_span_singleton_self a) m))
      (Submodule.factor (pow_le_pow_right (I := P) (n.le_add_right m))) := by
  have ha : a ∈ P ^ n := hP ▸ mem_span_singleton_self a
  refine (Submodule.Quotient.mk_surjective _).forall.mpr fun x ↦ ⟨fun hx ↦ ?_, ?_⟩
  · replace hx := (Submodule.Quotient.mk_eq_zero _).mp hx
    rw [hP, mem_span_singleton] at hx
    obtain ⟨y, rfl⟩ := hx
    exact ⟨Submodule.Quotient.mk y, rfl⟩
  · rintro ⟨y, hy⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← hy]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (mul_mem_right y _ ha)

/-- For a maximal ideal `P` and `a ∈ P ^ n`, multiplication by `a` induces an injective `B`-linear
map `B ⧸ P → B ⧸ P ^ (n + 1)` if and only if `a ∉ P ^ (n + 1)`. -/
theorem mapQ_mulLeft_pow_succ_injective_iff [P.IsMaximal] (ha : a ∈ P ^ n) :
    Function.Injective
        (Submodule.mapQ P (P ^ (n + 1)) (LinearMap.mulLeft B a) (le_comap_mulLeft_pow_succ ha)) ↔
      a ∉ P ^ (n + 1) := by
  rw [injective_iff_map_eq_zero]
  refine ⟨fun h ha' ↦ ?_, fun ha' y hy ↦ ?_⟩
  · refine IsMaximal.ne_top ‹_› ((eq_top_iff_one P).2 ?_)
    refine (Submodule.Quotient.mk_eq_zero P).1 (h _ ?_)
    rwa [Submodule.mapQ_apply, LinearMap.mulLeft_apply, mul_one, Submodule.Quotient.mk_eq_zero]
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [Submodule.mapQ_apply, LinearMap.mulLeft_apply, Submodule.Quotient.mk_eq_zero] at hy
  exact (Submodule.Quotient.mk_eq_zero _).2 ((IsMaximal.mem_pow_mul P hy).resolve_left ha')

/-- For a nonzero prime `P` of a Dedekind domain and `a ∈ P ^ n`, the sequence
`B ⧸ P → B ⧸ P ^ (n + 1) → B ⧸ P ^ n`, whose first map is multiplication by `a` and whose second
map is the quotient map, is exact if and only if `a ∉ P ^ (n + 1)`. -/
theorem exact_mapQ_mulLeft_pow_succ_iff [IsDedekindDomain B] [P.IsPrime] (hP : P ≠ ⊥)
    (ha : a ∈ P ^ n) :
    Function.Exact
        (Submodule.mapQ P (P ^ (n + 1)) (LinearMap.mulLeft B a) (le_comap_mulLeft_pow_succ ha))
        (Submodule.factor (pow_le_pow_right (I := P) (n.le_add_right 1))) ↔
      a ∉ P ^ (n + 1) := by
  simp only [Function.Exact, (Submodule.Quotient.mk_surjective _).forall,
    (Submodule.Quotient.mk_surjective _).exists, Submodule.mapQ_apply, LinearMap.id_apply,
    Submodule.Quotient.mk_eq_zero, Set.mem_range, LinearMap.mulLeft_apply, Submodule.Quotient.eq]
  refine ⟨fun h ha' ↦ ?_, fun ha' u ↦ ⟨fun hu ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩⟩
  · obtain ⟨u, hu, hu'⟩ := exists_mem_pow_notMem_pow_succ P hP IsPrime.ne_top' n
    obtain ⟨x, hx⟩ := (h u).1 hu
    exact hu' ((Submodule.sub_mem_iff_right _ (mul_mem_right x _ ha')).1 hx)
  · obtain ⟨x, w, hw, rfl⟩ := exists_mul_add_mem_pow_succ hP a u ha ha' hu
    exact ⟨x, by rwa [sub_add_cancel_left, neg_mem_iff]⟩
  · exact (Submodule.sub_mem_iff_right _ (mul_mem_right x _ ha)).1 (pow_le_pow_right n.le_succ hx)

end Ideal
