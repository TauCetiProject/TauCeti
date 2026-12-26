/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace

/-!
# Commuting elements of a restricted product of groups

The factors `G i` of a restricted product `Πʳ i, [G i, K i]` of groups commute with each other, and
an element whose component at `i` is `1` commutes with the factor `G i`.

## Main results

* `RestrictedProduct.commute_mulSingle_of_apply_eq_one`: an element which is `1` at `i` commutes
  with the factor `G i`.
* `RestrictedProduct.commute_mulSingle_mulSingle`: distinct factors commute.
* `RestrictedProduct.exists_eq_mul_mulSingle`: splitting off the component at `i`.
-/

public section

open scoped RestrictedProduct

namespace RestrictedProduct

variable {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)}

/-- An element of a restricted product of groups which is `1` at `i` commutes with the factor
`G i`. -/
theorem commute_mulSingle_of_apply_eq_one {x : Πʳ i, [G i, K i]} {i : ι} (hx : x i = 1) (g : G i) :
    Commute x (mulSingle K i g) := by
  ext j
  obtain rfl | hij := eq_or_ne j i
  · simp [hx]
  · simp [mulSingle_eq_of_ne _ _ hij]

/-- Distinct factors of a restricted product of groups commute. -/
theorem commute_mulSingle_mulSingle {i j : ι} (hij : i ≠ j) (g : G i) (h : G j) :
    Commute (mulSingle K i g) (mulSingle K j h) :=
  commute_mulSingle_of_apply_eq_one (mulSingle_eq_of_ne _ _ hij.symm) h

/-- **Splitting off a component.** An element `x` of a restricted product of groups is the product
of an element `y` which is `1` at `i`, and has the same components as `x` elsewhere, and of its
component at `i`. The two commute (`RestrictedProduct.commute_mulSingle_of_apply_eq_one`). -/
theorem exists_eq_mul_mulSingle (x : Πʳ i, [G i, K i]) (i : ι) :
    ∃ y : Πʳ i, [G i, K i], y i = 1 ∧ (∀ j ≠ i, y j = x j) ∧ x = y * mulSingle K i (x i) :=
  ⟨x * mulSingle K i (x i)⁻¹, by simp, fun j hij ↦ by simp [mulSingle_eq_of_ne _ _ hij],
    by simp [mul_assoc, ← mulSingle_mul]⟩

end RestrictedProduct
