/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

/-!
# Prime factors of the image of an element

Let `φ` be a multiplicative map from a unique factorization monoid, such as the reduction
`ℤ[X] → 𝔽_p[X]`. For `a ≠ 0`, a prime `π` that divides `φ a` divides the image of an irreducible
factor of `a`. If `φ a` is squarefree, this irreducible factor `g` is detected by divisibility: for
a divisor `b` of `a`, the prime `π` divides `φ b` exactly when `g` divides `b`. This determines `g`
up to units.

## Main results

* `Prime.exists_irreducible_dvd_of_dvd_map`: a prime factor of `φ a` divides the image of an
  irreducible factor of `a`.
* `Prime.exists_irreducible_forall_dvd_map_iff`: for `φ a` squarefree, the irreducible factor of `a`
  that belongs to a prime factor of `φ a`.
-/

public section

variable {α β F : Type*} [CommMonoidWithZero α] [CommMonoidWithZero β] [FunLike F α β]

/-- A prime that divides the image of `a ≠ 0` under a multiplicative map divides the image of an
irreducible factor of `a`. -/
theorem Prime.exists_irreducible_dvd_of_dvd_map [WfDvdMonoid α] [MonoidHomClass F α β] {φ : F}
    {π : β} (hπ : Prime π) {a : α} (ha : a ≠ 0) (h : π ∣ φ a) :
    ∃ g, Irreducible g ∧ g ∣ a ∧ π ∣ φ g := by
  obtain ⟨s, hs, hsa⟩ := WfDvdMonoid.exists_factors a ha
  have hπs : π ∣ (s.map φ).prod := by
    rw [← map_multiset_prod]
    exact h.trans (hsa.map φ).symm.dvd
  obtain ⟨g, hgs, hg⟩ := hπ.exists_mem_multiset_map_dvd hπs
  exact ⟨g, hs g hgs, (Multiset.dvd_prod hgs).trans hsa.dvd, hg⟩

/-- Let `φ a` be squarefree and `π` a prime factor of `φ a`. There is an irreducible factor `g` of
`a` such that `π` divides the image of a divisor `b` of `a` exactly when `g` divides `b`; this
determines `g` up to units. -/
theorem Prime.exists_irreducible_forall_dvd_map_iff [UniqueFactorizationMonoid α]
    [MonoidHomClass F α β] {φ : F} {π : β} (hπ : Prime π) {a : α}
    (ha : Squarefree (φ a)) (h : π ∣ φ a) :
    ∃ g, Irreducible g ∧ g ∣ a ∧ ∀ b, b ∣ a → (π ∣ φ b ↔ g ∣ b) := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    refine hπ.not_isUnit (ha π ((mul_dvd_mul h h).trans ?_))
    rw [← map_mul, mul_zero]
  obtain ⟨g, hg, hga, hπg⟩ := hπ.exists_irreducible_dvd_of_dvd_map ha0 h
  refine ⟨g, hg, hga, fun b hba ↦ ⟨fun hπb ↦ ?_, fun hgb ↦ hπg.trans (map_dvd φ hgb)⟩⟩
  -- Otherwise `g * b` divides `a`, so `π * π` divides `φ a`.
  by_contra hgb
  have hmul : g * b ∣ a := ((hg.isRelPrime_iff_not_dvd).2 hgb).mul_dvd hga hba
  refine hπ.not_isUnit (ha π ((mul_dvd_mul hπg hπb).trans ?_))
  rw [← map_mul]
  exact map_dvd φ hmul
