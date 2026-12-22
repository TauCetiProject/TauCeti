/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Factors of homogeneous elements

In a graded ring without zero divisors whose degrees form a linearly ordered cancellative monoid,
for instance a graded domain with degrees in `ℕ` or `ℤ`, the factors of a nonzero homogeneous
element are homogeneous: the product of the components of lowest degree and the product of the
components of highest degree are both nonzero components of the product, so their degrees agree.
The condition that the product is nonzero cannot be dropped, since `0` is homogeneous.

## Main results

* `SetLike.IsHomogeneousElem.of_mul`: the factors of a nonzero homogeneous element are homogeneous.
* `SetLike.isHomogeneousElem_mul_iff`: a nonzero product is homogeneous if and only if both factors
  are.
* `SetLike.IsHomogeneousElem.of_dvd`: a divisor of a nonzero homogeneous element is homogeneous.
-/

public section

open DirectSum

namespace SetLike

variable {ι σ A : Type*} [AddCommMonoid ι] [LinearOrder ι] [Semiring A] [SetLike σ A]
  [AddSubmonoidClass σ A] {𝒜 : ι → σ} [GradedRing 𝒜] {a b : A}

/-- An element whose nonzero components all have degree `i` is homogeneous of degree `i`. -/
private theorem mem_of_forall_mem_support_eq [DecidableEq A] {i : ι}
    (h : ∀ j ∈ (decompose 𝒜 a).support, j = i) : a ∈ 𝒜 i := by
  have hs : ∑ j ∈ (decompose 𝒜 a).support, (decompose 𝒜 a j : A) ∈ 𝒜 i :=
    sum_mem fun j hj ↦ h j hj ▸ SetLike.coe_mem _
  rwa [sum_support_decompose] at hs

/-- If `(i, j)` is the only pair of degrees of components of `a` and `b` with sum `i + j`, the
component of `a * b` of degree `i + j` is nonzero, so a homogeneous `a * b` has degree `i + j`. -/
private theorem add_eq_of_mul_mem [NoZeroDivisors A] [DecidableEq A] {n : ι}
    (hn : a * b ∈ 𝒜 n) {i j : ι} (hi : i ∈ (decompose 𝒜 a).support)
    (hj : j ∈ (decompose 𝒜 b).support)
    (hij : ∀ i' ∈ (decompose 𝒜 a).support, ∀ j' ∈ (decompose 𝒜 b).support,
      i' + j' = i + j → i' = i ∧ j' = j) : i + j = n := by
  by_contra hne
  have h := decompose_of_mem_ne 𝒜 hn (Ne.symm hne)
  rw [decompose_mul, coe_mul_apply, Finset.sum_eq_single_of_mem (i, j) (by simp_all) ?_] at h
  · simp_all
  · rintro ⟨i', j'⟩ h' h''
    simp only [Finset.mem_filter, Finset.mem_product] at h'
    exact absurd (Prod.ext_iff.mpr (hij i' h'.1.1 j' h'.1.2 h'.2)) h''

variable [IsOrderedCancelAddMonoid ι]

/-- **The factors of a nonzero homogeneous element are homogeneous**, in a graded ring without zero
divisors. -/
theorem IsHomogeneousElem.of_mul [NoZeroDivisors A] (h : IsHomogeneousElem 𝒜 (a * b))
    (h0 : a * b ≠ 0) : IsHomogeneousElem 𝒜 a ∧ IsHomogeneousElem 𝒜 b := by
  classical
  obtain ⟨n, hn⟩ := h
  have hne {c : A} (hc : c ≠ 0) : (decompose 𝒜 c).support.Nonempty := by
    contrapose! hc
    exact (decompose 𝒜).injective <| (DFinsupp.support_eq_empty.mp hc).trans (decompose_zero 𝒜).symm
  have ha := hne (left_ne_zero_of_mul h0)
  have hb := hne (right_ne_zero_of_mul h0)
  -- The components of lowest degree multiply to a nonzero component, as do those of highest degree.
  have hmin := add_eq_of_mul_mem hn (Finset.min'_mem _ ha) (Finset.min'_mem _ hb)
    fun i hi j hj h ↦ ((add_eq_add_iff_eq_and_eq (Finset.min'_le _ _ hi)
      (Finset.min'_le _ _ hj)).mp h.symm).imp Eq.symm Eq.symm
  have hmax := add_eq_of_mul_mem hn (Finset.max'_mem _ ha) (Finset.max'_mem _ hb)
    fun i hi j hj ↦ (add_eq_add_iff_eq_and_eq (Finset.le_max' _ _ hi) (Finset.le_max' _ _ hj)).mp
  -- So the lowest and the highest degrees agree, for `a` and for `b`.
  obtain ⟨h1, h2⟩ := (add_eq_add_iff_eq_and_eq (Finset.min'_le_max' _ ha)
    (Finset.min'_le_max' _ hb)).mp (hmin.trans hmax.symm)
  exact ⟨⟨_, mem_of_forall_mem_support_eq fun j hj ↦
      le_antisymm (h1 ▸ Finset.le_max' _ _ hj) (Finset.min'_le _ _ hj)⟩,
    ⟨_, mem_of_forall_mem_support_eq fun j hj ↦
      le_antisymm (h2 ▸ Finset.le_max' _ _ hj) (Finset.min'_le _ _ hj)⟩⟩

/-- A nonzero product in a graded ring without zero divisors is homogeneous if and only if both
factors are. -/
theorem isHomogeneousElem_mul_iff [NoZeroDivisors A] (h0 : a * b ≠ 0) :
    IsHomogeneousElem 𝒜 (a * b) ↔ IsHomogeneousElem 𝒜 a ∧ IsHomogeneousElem 𝒜 b :=
  ⟨fun h ↦ h.of_mul h0, fun h ↦ h.1.mul h.2⟩

/-- A divisor of a nonzero homogeneous element of a graded ring without zero divisors is
homogeneous. -/
theorem IsHomogeneousElem.of_dvd [NoZeroDivisors A] (hb : IsHomogeneousElem 𝒜 b) (h0 : b ≠ 0)
    (h : a ∣ b) : IsHomogeneousElem 𝒜 a := by
  obtain ⟨c, rfl⟩ := h
  exact (hb.of_mul h0).1

end SetLike
