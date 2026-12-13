/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.Topology.Algebra.RestrictedProduct.Basic
import TauCeti.Algebra.Group.Subgroup.Ker

/-!
# Sums of pairings over a restricted product

Let `e i : M i →+ N i →+ P` be biadditive pairings of additive commutative monoids into a common
additive commutative monoid `P`, and let `A i ≤ M i` and `B i ≤ N i` be additive submonoids (or
any subobjects closed under addition and containing zero) that are orthogonal under `e i` for all
but finitely many `i`. For `x` in the restricted product `Πʳ i, [M i, A i]` and `y` in
`Πʳ i, [N i, B i]`, only finitely many of the terms `e i (x i) (y i)` are nonzero, and their sum

`AddMonoidHom.restrictedProductPairing e h x y = ∑ᶠ i, e i (x i) (y i)`

is a biadditive pairing of the two restricted products. This is the shape of the global pairing
of Poitou–Tate duality: the restricted product of the local cohomology groups `H¹(K_v, M)`
relative to the unramified classes is paired with the one for the dual module by summing the
local Tate pairings over all places.

The restricted pairing inherits nondegeneracy from its factors
(`AddMonoidHom.restrictedProductPairing_injective` and
`AddMonoidHom.restrictedProductPairing_flip_injective`), since pairing against an element
supported at one index recovers the local pairing there
(`AddMonoidHom.restrictedProductPairing_single_right`). If at every index `A' i` is the exact
annihilator of `B' i`, then the subgroup of elements with every coordinate in `A' i` is the exact
annihilator of the subgroup of elements with every coordinate in `B' i`
(`AddMonoidHom.integralAddSubgroupOf_eq_ker_compl₂_restrictedProductPairing_subtype`).

This is the restricted-product analogue of `AddMonoidHom.piPairing`, the sum of pairings over a
finite product.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., I, §4.
-/

public section

open Filter TauCeti
open scoped RestrictedProduct

namespace AddMonoidHom

variable {ι : Type*} {M N : ι → Type*} {P : Type*} [AddCommMonoid P]

section AddCommMonoid

variable [∀ i, AddCommMonoid (M i)] [∀ i, AddCommMonoid (N i)] (e : ∀ i, M i →+ N i →+ P)
  {S T : ι → Type*} [∀ i, SetLike (S i) (M i)] [∀ i, AddSubmonoidClass (S i) (M i)]
  [∀ i, SetLike (T i) (N i)] [∀ i, AddSubmonoidClass (T i) (N i)] {A : ∀ i, S i} {B : ∀ i, T i}
  (h : ∀ᶠ i in cofinite, ∀ x ∈ A i, ∀ y ∈ B i, e i x y = 0)

omit [∀ i, AddSubmonoidClass (S i) (M i)] [∀ i, AddSubmonoidClass (T i) (N i)] in
include h in
/-- For `x` and `y` in the two restricted products, only finitely many of the local pairings
`e i (x i) (y i)` are nonzero. -/
private theorem finite_support_apply_apply (x : Πʳ i, [M i, (A i : Set (M i))])
    (y : Πʳ i, [N i, (B i : Set (N i))]) :
    (Function.support fun i ↦ e i (x i) (y i)).Finite := by
  refine (eventually_cofinite.mp ?_).subset fun i hi ↦ hi
  filter_upwards [x.eventually, y.eventually, h] with i hx hy hi
  exact hi _ hx _ hy

/-- The sum of the local pairings `e i` over a restricted product:
`restrictedProductPairing e h x y = ∑ᶠ i, e i (x i) (y i)`. The sum has finite support because
`A i` and `B i` are orthogonal at all but finitely many indices. -/
noncomputable def restrictedProductPairing :
    Πʳ i, [M i, (A i : Set (M i))] →+ Πʳ i, [N i, (B i : Set (N i))] →+ P :=
  { toFun x :=
      { toFun y := ∑ᶠ i, e i (x i) (y i)
        map_zero' := by simp only [RestrictedProduct.zero_apply, map_zero, finsum_zero]
        map_add' y y' := by
          simp only [RestrictedProduct.add_apply, map_add]
          exact finsum_add_distrib (finite_support_apply_apply e h x y)
            (finite_support_apply_apply e h x y') }
    map_zero' := by
      ext y
      simp only [RestrictedProduct.zero_apply, map_zero, zero_apply, finsum_zero, coe_mk,
        ZeroHom.coe_mk]
    map_add' x x' := by
      ext y
      simp only [RestrictedProduct.add_apply, map_add, add_apply, coe_mk, ZeroHom.coe_mk]
      exact finsum_add_distrib (finite_support_apply_apply e h x y)
        (finite_support_apply_apply e h x' y) }

/-- The restricted pairing is the finitely supported sum of the local pairings. -/
theorem restrictedProductPairing_apply (x : Πʳ i, [M i, (A i : Set (M i))])
    (y : Πʳ i, [N i, (B i : Set (N i))]) :
    restrictedProductPairing e h x y = ∑ᶠ i, e i (x i) (y i) :=
  (rfl)

/-- Pairing with an element supported at the index `i` is the local pairing at `i`. -/
@[simp]
theorem restrictedProductPairing_single_right [DecidableEq ι] (x : Πʳ i, [M i, (A i : Set (M i))])
    (i : ι) (y : N i) :
    restrictedProductPairing e h x (RestrictedProduct.single B i y) = e i (x i) y := by
  rw [restrictedProductPairing_apply, finsum_eq_single _ i fun j hj ↦ by
    rw [RestrictedProduct.single_eq_of_ne B y hj, map_zero], RestrictedProduct.single_eq_same]

/-- Pairing an element supported at the index `i` is the local pairing at `i`. -/
@[simp]
theorem restrictedProductPairing_single_left [DecidableEq ι] (i : ι) (x : M i)
    (y : Πʳ i, [N i, (B i : Set (N i))]) :
    restrictedProductPairing e h (RestrictedProduct.single A i x) y = e i x (y i) := by
  rw [restrictedProductPairing_apply, finsum_eq_single _ i fun j hj ↦ by
    rw [RestrictedProduct.single_eq_of_ne A x hj, map_zero, AddMonoidHom.zero_apply],
    RestrictedProduct.single_eq_same]

/-- **Left nondegeneracy.** If every local pairing is nondegenerate on the left, so is the
restricted pairing. -/
theorem restrictedProductPairing_injective (he : ∀ i, Function.Injective (e i)) :
    Function.Injective (restrictedProductPairing e h) := by
  classical
  intro x x' hx
  ext i
  refine he i (AddMonoidHom.ext fun y ↦ ?_)
  simpa only [restrictedProductPairing_single_right] using
    DFunLike.congr_fun hx (RestrictedProduct.single B i y)

/-- **Right nondegeneracy.** If every local pairing is nondegenerate on the right, so is the
restricted pairing. -/
theorem restrictedProductPairing_flip_injective (he : ∀ i, Function.Injective (e i).flip) :
    Function.Injective (restrictedProductPairing e h).flip := by
  classical
  intro y y' hy
  ext i
  refine he i (AddMonoidHom.ext fun x ↦ ?_)
  simpa only [flip_apply, restrictedProductPairing_single_left] using
    DFunLike.congr_fun hy (RestrictedProduct.single A i x)

end AddCommMonoid

section AddCommGroup

variable [∀ i, AddCommGroup (M i)] [∀ i, AddCommGroup (N i)] (e : ∀ i, M i →+ N i →+ P)
  {A : ∀ i, AddSubgroup (M i)} {B : ∀ i, AddSubgroup (N i)}
  (h : ∀ᶠ i in cofinite, ∀ x ∈ A i, ∀ y ∈ B i, e i x y = 0)

/-- **Exact annihilators assemble.** If at every index `A' i` is the exact annihilator of `B' i`
under `e i`, then the elements of `Πʳ i, [M i, A i]` with every coordinate in `A' i` form the
exact annihilator of the elements of `Πʳ i, [N i, B i]` with every coordinate in `B' i`. -/
theorem integralAddSubgroupOf_eq_ker_compl₂_restrictedProductPairing_subtype
    {A' : ∀ i, AddSubgroup (M i)} {B' : ∀ i, AddSubgroup (N i)}
    (hA' : ∀ i, A' i = ((e i).compl₂ (B' i).subtype).ker) :
    integralAddSubgroupOf A A' =
      ((restrictedProductPairing e h).compl₂ (integralAddSubgroupOf B B').subtype).ker := by
  classical
  ext x
  simp only [mem_integralAddSubgroupOf, hA', mem_ker_compl₂_subtype_iff]
  refine ⟨fun hx y hy ↦ ?_, fun hx i y hy ↦ ?_⟩
  · rw [restrictedProductPairing_apply]
    exact finsum_eq_zero_of_forall_eq_zero fun i ↦ hx i (y i) (hy i)
  · refine (restrictedProductPairing_single_right e h x i y).symm.trans
      (hx (RestrictedProduct.single B i y) fun j ↦ ?_)
    rcases eq_or_ne j i with rfl | hj
    · rwa [RestrictedProduct.single_eq_same]
    · rw [RestrictedProduct.single_eq_of_ne B y hj]
      exact zero_mem _

end AddCommGroup

end AddMonoidHom
