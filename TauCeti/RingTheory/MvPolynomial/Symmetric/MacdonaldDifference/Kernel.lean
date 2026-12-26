/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Fin
import TauCeti.LinearAlgebra.Matrix.Determinant.Cauchy

/-!
# The kernel identity for all of Macdonald's difference operators

Write `V(x) = ∏_{i < j} (xⱼ - xᵢ)`, and `τ_{t,I} x` for the family `x` with `xᵢ` replaced by `t xᵢ`
for `i ∈ I`. For two families `x` and `y` of `N` elements of a commutative ring, and every `r`, we
prove the identity

`V(y) ∑_{|I| = r} V(τ_{t,I} x) ∏_{i ∈ I} ∏ⱼ (1 - xᵢ yⱼ) ∏_{i ∉ I} ∏ⱼ (1 - t xᵢ yⱼ)`
`  = V(x) ∑_{|J| = r} V(τ_{t,J} y) ∏_{j ∈ J} ∏ᵢ (1 - yⱼ xᵢ) ∏_{j ∉ J} ∏ᵢ (1 - t yⱼ xᵢ)`.

It is the form without denominators of the statement that Macdonald's `r`-th difference operator
`D_N^r` (`TauCeti.Macdonald.difference`) acts in the same way through `x` and through `y` on the
Cauchy kernel `Π(x; y) = ∏ (t xᵢ yⱼ; q)_∞ / (xᵢ yⱼ; q)_∞`. Indeed the `q`-shift of the variables
`xᵢ`, `i ∈ I`, multiplies `Π` by `∏_{i ∈ I} ∏ⱼ (1 - xᵢ yⱼ) / (1 - t xᵢ yⱼ)`, and
`V(x) D_N^r f = ∑_{|I| = r} V(τ_{t,I} x) τ_{q,I} f` by
`TauCeti.Macdonald.algebraMap_alternant_mul_difference`. For `r = 1` and elements of a field, the
quotient by `V(x) V(y) ∏ (1 - t xᵢ yⱼ)` is the identity
`TauCeti.Macdonald.sum_prod_div_mul_prod_div_comm`.

## Main results

* `TauCeti.Macdonald.sum_powersetCard_prod_sub_mul_prod_ite_comm`: the kernel identity for `D_N^r`.

## Proof

By Cauchy's determinant (`Matrix.det_prod_erase_one_sub_mul`), `V(τ_{t,I} x) V(y)` is the
determinant of the matrix with entries `∏_{j ≠ k} (1 - (τ_{t,I} x)ᵢ yⱼ)`. In its expansion along the
permutations `σ`, the summand of `I` and `σ` on the left is the summand of `J` and `σ⁻¹` on the
right, where `J` is the set of columns that `σ` pairs with the rows in `I`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §3, (3.11)–(3.12), pp. 315–318.
-/

public section

namespace TauCeti.Macdonald

open Finset

variable {A : Type*} [CommRing A] {N : ℕ}

/-- The summand of `I` in the kernel identity, expanded along the permutations by Cauchy's
determinant. -/
private theorem prod_sub_mul_prod_sub_mul_prod_ite (t : A) (x y : Fin N → A)
    (I : Finset (Fin N)) :
    (∏ i, ∏ j ∈ Ioi i, ((if j ∈ I then t else 1) * x j - (if i ∈ I then t else 1) * x i)) *
        (∏ i, ∏ j ∈ Ioi i, (y j - y i)) *
          ∏ i, ∏ j, (if i ∈ I then 1 - x i * y j else 1 - t * x i * y j) =
      ∑ σ : Equiv.Perm (Fin N), Equiv.Perm.sign σ •
        ((∏ k, ∏ j ∈ univ.erase k, (1 - x (σ k) * y j) * (1 - t * x (σ k) * y j)) *
          ∏ k, if σ k ∈ I then 1 - x (σ k) * y k else 1 - t * x (σ k) * y k) := by
  have h := Matrix.det_prod_erase_one_sub_mul (fun i ↦ (if i ∈ I then t else 1) * x i) y
  simp only [prod_mul_distrib] at h
  rw [← h, Matrix.det_apply, sum_mul]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [smul_mul_assoc, ← Equiv.prod_comp σ (fun i ↦ ∏ j, _), ← prod_mul_distrib]
  refine congrArg _ ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun k _ ↦ ?_
  rw [Matrix.of_apply, ← mul_prod_erase univ _ (mem_univ k), prod_mul_distrib]
  split_ifs
  · ring
  · simp only [one_mul]
    ring

/-- **The kernel identity for Macdonald's difference operators, in alternant form.** For families
`x` and `y` of `N` elements of a commutative ring, the sum over the sets `I` of `r` indices of
`∏_{i < j} (x'ⱼ - x'ᵢ) · ∏_{i ∈ I} ∏ⱼ (1 - xᵢ yⱼ) · ∏_{i ∉ I} ∏ⱼ (1 - t xᵢ yⱼ)`, where `x'` is `x`
with the entries in `I` multiplied by `t`, times `∏_{i < j} (yⱼ - yᵢ)`, is unchanged when `x` and
`y` are exchanged. -/
theorem sum_powersetCard_prod_sub_mul_prod_ite_comm (t : A) (r : ℕ) (x y : Fin N → A) :
    (∑ I ∈ (univ : Finset (Fin N)).powersetCard r,
        (∏ i, ∏ j ∈ Ioi i, ((if j ∈ I then t else 1) * x j - (if i ∈ I then t else 1) * x i)) *
          ∏ i, ∏ j, (if i ∈ I then 1 - x i * y j else 1 - t * x i * y j)) *
        ∏ i, ∏ j ∈ Ioi i, (y j - y i) =
      (∑ J ∈ (univ : Finset (Fin N)).powersetCard r,
        (∏ i, ∏ j ∈ Ioi i, ((if j ∈ J then t else 1) * y j - (if i ∈ J then t else 1) * y i)) *
          ∏ j, ∏ i, (if j ∈ J then 1 - y j * x i else 1 - t * y j * x i)) *
        ∏ i, ∏ j ∈ Ioi i, (x j - x i) := by
  simp only [sum_mul, mul_right_comm _ (∏ _, ∏ _, _), prod_sub_mul_prod_sub_mul_prod_ite]
  rw [sum_comm, sum_comm (s := powersetCard r univ), ← Equiv.sum_comp (Equiv.inv _)]
  refine sum_congr rfl fun σ _ ↦ ?_
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, ← smul_sum, ← mul_sum]
  congr 2
  · rw [← Equiv.prod_comp σ, prod_comm' (t' := univ) (s' := fun j ↦ univ.erase (σ⁻¹ j))
      (by simp [Equiv.Perm.inv_def, Equiv.eq_symm_apply, eq_comm]), ← Equiv.prod_comp σ]
    simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    exact prod_congr rfl fun k _ ↦ prod_congr rfl fun i _ ↦ by ring
  · conv_rhs => rw [← map_univ_equiv σ, powersetCard_map, sum_map]
    refine sum_congr rfl fun I _ ↦ ?_
    rw [← Equiv.prod_comp σ, map_univ_equiv]
    refine prod_congr rfl fun k _ ↦ ?_
    simp only [Equiv.Perm.inv_def, RelEmbedding.coe_toEmbedding, mapEmbedding_apply,
      mem_map_equiv, Equiv.symm_apply_apply]
    split_ifs <;> ring

end TauCeti.Macdonald
