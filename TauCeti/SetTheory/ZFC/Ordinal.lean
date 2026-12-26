/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.ZFC.Ordinal

/-!
# The von Neumann ordinal `ω`

Mathlib defines the set `ZFSet.omega` of the finite von Neumann ordinals directly, as the set of
the pre-sets `PSet.ofNat n`, and independently reads every ordinal `o` as the von Neumann ordinal
`Ordinal.toZFSet o`. This file identifies the two readings of `ω`: the set `ZFSet.omega` is the
von Neumann ordinal of `ω`, its members are the von Neumann ordinals of the natural numbers, and
its rank is `ω`. This is what lets statements about `ZFSet.omega`, such as the axiom of Infinity,
be compared with statements about the ordinal `ω`, such as its position in the cumulative
hierarchy `V_ α`. It also records that a union of von Neumann ordinals is one, the supremum of a set
of ordinals.

## Main declarations

* `Ordinal.toZFSet_natCast`: the von Neumann ordinal of a natural number `n` is the set
  represented by `PSet.ofNat n`.
* `Ordinal.toZFSet_omega0`: the von Neumann ordinal of `ω` is `ZFSet.omega`.
* `ZFSet.mem_omega_iff`: the members of `ZFSet.omega` are the von Neumann ordinals of the
  natural numbers.
* `ZFSet.rank_omega`: the rank of `ZFSet.omega` is `ω`.
* `ZFSet.isOrdinal_sUnion`: a union of von Neumann ordinals is a von Neumann ordinal.
-/

public section

universe u

open Ordinal

namespace Ordinal

/-- The von Neumann ordinal of a natural number `n` is the set represented by the pre-set
`PSet.ofNat n`, the `n`-th von Neumann ordinal in Mathlib's construction of `ZFSet.omega`. -/
theorem toZFSet_natCast (n : ℕ) : toZFSet.{u} n = ZFSet.mk (PSet.ofNat n) := by
  induction n with
  -- `∅` and `insert` on `ZFSet` are, by definition, the images under `ZFSet.mk` of the
  -- corresponding pre-set operations, from which `PSet.ofNat` is built; Mathlib states no lemma
  -- commuting `ZFSet.mk` with them, and its own `ZFSet.omega_succ` closes the same goal by `rfl`.
  | zero => rw [Nat.cast_zero, toZFSet_zero]; rfl
  | succ n ih => rw [Nat.cast_succ, toZFSet_add_one, ih]; rfl

/-- The von Neumann ordinal of `ω` is Mathlib's set `ZFSet.omega` of the finite von Neumann
ordinals. -/
theorem toZFSet_omega0 : toZFSet.{u} ω = ZFSet.omega := by
  ext x
  rw [← ZFSet.mk_out x, mem_toZFSet_iff, ZFSet.omega, ZFSet.mk_mem_iff, PSet.mem_def]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨n, rfl⟩ := lt_omega0.1 ha
    rw [toZFSet_natCast] at h
    exact ⟨⟨n⟩, ZFSet.exact h.symm⟩
  · rintro ⟨⟨n⟩, h⟩
    exact ⟨n, natCast_lt_omega0 n, (toZFSet_natCast n).trans (ZFSet.sound h.symm)⟩

end Ordinal

namespace ZFSet

/-- The members of `ZFSet.omega` are exactly the von Neumann ordinals of the natural numbers. -/
theorem mem_omega_iff {x : ZFSet.{u}} : x ∈ omega ↔ ∃ n : ℕ, (n : Ordinal).toZFSet = x := by
  rw [← toZFSet_omega0, mem_toZFSet_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨n, rfl⟩ := lt_omega0.1 ha
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, natCast_lt_omega0 n, rfl⟩

/-- The rank of `ZFSet.omega` is `ω`. -/
@[simp]
theorem rank_omega : rank omega.{u} = ω := by
  rw [← toZFSet_omega0, rank_toZFSet]

/-- A union of von Neumann ordinals is a von Neumann ordinal. -/
theorem isOrdinal_sUnion {x : ZFSet.{u}} (h : ∀ y ∈ x, y.IsOrdinal) : (⋃₀ x).IsOrdinal :=
  isOrdinal_iff_forall_mem_isOrdinal.2 ⟨IsTransitive.sUnion' fun y hy ↦ (h y hy).isTransitive,
    fun z hz ↦ by
      obtain ⟨y, hy, hzy⟩ := mem_sUnion.1 hz
      exact (h y hy).mem hzy⟩

end ZFSet
