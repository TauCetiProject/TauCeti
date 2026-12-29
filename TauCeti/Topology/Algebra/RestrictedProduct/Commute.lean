/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.RestrictedProduct.Basic

/-!
# Commuting elements of a restricted product

The factors `G i` of a restricted product `Πʳ i, [G i, K i]` commute with each other, and an element
whose component at `i` is `1` commutes with the factor `G i`. In a restricted product of groups,
every element is the product of an element whose component at `i` is `1` and of its component at
`i`.

Every theorem here is also stated for additive groups and monoids.

## Main results

* `RestrictedProduct.commute_mulSingle_of_apply_eq_one`: an element which is `1` at `i` commutes
  with the factor `G i`.
* `RestrictedProduct.commute_mulSingle_mulSingle`: distinct factors commute.
* `RestrictedProduct.pairwise_commute_mulSingle`: the same for a family of elements of the factors.
* `RestrictedProduct.exists_eq_mul_mulSingle`: splitting off the component at `i`.
* `RestrictedProduct.exists_eq_mul_mulSingleMonoidHom`: every element is the product of an element
  commuting with the factor `G i` and of an element of `G i`.
-/

public section

open scoped RestrictedProduct

namespace RestrictedProduct

variable {ι : Type*} [DecidableEq ι] {G S : ι → Type*} [∀ i, SetLike (S i) (G i)] {K : ∀ i, S i}

section MulOneClass

variable [∀ i, MulOneClass (G i)] [∀ i, OneMemClass (S i) (G i)] [∀ i, MulMemClass (S i) (G i)]

/-- An element of a restricted product which is `1` at `i` commutes with the factor `G i`. -/
@[to_additive /-- An element of a restricted product which is `0` at `i` commutes with the factor
`G i`. -/]
theorem commute_mulSingle_of_apply_eq_one {x : Πʳ i, [G i, K i]} {i : ι} (hx : x i = 1) (g : G i) :
    Commute x (mulSingle K i g) := by
  ext j
  obtain rfl | hij := eq_or_ne j i
  · simp [hx]
  · simp [mulSingle_eq_of_ne _ _ hij]

/-- Distinct factors of a restricted product commute. -/
@[to_additive /-- Distinct factors of a restricted product commute. -/]
theorem commute_mulSingle_mulSingle {i j : ι} (hij : i ≠ j) (g : G i) (h : G j) :
    Commute (mulSingle K i g) (mulSingle K j h) :=
  commute_mulSingle_of_apply_eq_one (mulSingle_eq_of_ne _ _ hij.symm) h

/-- Elements of the factors of a restricted product, one for each index, commute pairwise. -/
@[to_additive /-- Elements of the factors of a restricted product, one for each index, commute
pairwise. -/]
theorem pairwise_commute_mulSingle (g : ∀ i, G i) (s : Set ι) :
    s.Pairwise (Function.onFun Commute fun i ↦ mulSingle K i (g i)) :=
  fun _ _ _ _ hij ↦ commute_mulSingle_mulSingle hij _ _

end MulOneClass

section Group

variable [∀ i, Group (G i)] [∀ i, SubgroupClass (S i) (G i)]

/-- **Splitting off a component.** An element `x` of a restricted product of groups is the product
of an element `y` which is `1` at `i`, and has the same components as `x` elsewhere, and of its
component at `i`. The two commute (`RestrictedProduct.commute_mulSingle_of_apply_eq_one`). -/
@[to_additive /-- **Splitting off a component.** An element `x` of a restricted product of additive
groups is the sum of an element `y` which is `0` at `i`, and has the same components as `x`
elsewhere, and of its component at `i`. The two commute
(`RestrictedProduct.addCommute_single_of_apply_eq_zero`). -/]
theorem exists_eq_mul_mulSingle (x : Πʳ i, [G i, K i]) (i : ι) :
    ∃ y : Πʳ i, [G i, K i], y i = 1 ∧ (∀ j ≠ i, y j = x j) ∧ x = y * mulSingle K i (x i) :=
  ⟨x * mulSingle K i (x i)⁻¹, by simp, fun j hij ↦ by simp [mulSingle_eq_of_ne _ _ hij],
    by simp [mul_assoc, ← mulSingle_mul]⟩

/-- An element of a restricted product of groups is the product of an element which commutes with
the factor `G i` and of an element of `G i`. -/
@[to_additive /-- An element of a restricted product of additive groups is the sum of an element
which commutes with the factor `G i` and of an element of `G i`. -/]
theorem exists_eq_mul_mulSingleMonoidHom (x : Πʳ i, [G i, K i]) (i : ι) :
    ∃ y g, x = y * mulSingleMonoidHom K i g ∧ ∀ h, Commute y (mulSingleMonoidHom K i h) :=
  have ⟨y, hy, _, hx⟩ := exists_eq_mul_mulSingle x i
  ⟨y, x i, hx, commute_mulSingle_of_apply_eq_one hy⟩

end Group

end RestrictedProduct
