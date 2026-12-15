/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Matrix.Lift
public import TauCeti.RingTheory.Idempotents.Corner.Basic

/-!
# Matrix algebras over a corner

A semiring `R` with a complete system of `n × n` matrix units `Eᵢⱼ` (`TauCeti.IsMatrixUnits`) is a
matrix algebra over each of its diagonal corners: for every index `b`, the map
`x ↦ (E_{bi} x E_{jb})ᵢⱼ` is an isomorphism of `R` with `Mₙ(E_{bb} R E_{bb})`, with inverse
`(cᵢⱼ) ↦ ∑ E_{ib} cᵢⱼ E_{bj}`. Consequently, in an algebra `R` over a commutative semiring `A`, the
map `(aᵢⱼ) ↦ ∑ aᵢⱼ Eᵢⱼ` is an isomorphism `Mₙ(A) ≃ R` exactly when the diagonal corner has rank
one, in the sense that `a ↦ a E_{bb}` is a bijection of `A` onto `E_{bb} R E_{bb}`: every element
of the corner is a scalar multiple of `E_{bb}`, and distinct scalars give distinct multiples of
`E_{bb}`.

This is how an algebra is recognised as a matrix algebra over its coefficient ring once it is
known to contain matrix units with rank-one diagonal corners. For a Cayley–Hamilton algebra over a
henselian local ring whose residual representation is absolutely irreducible, the matrix units
are lifted from the residual matrix algebra, and the corners have rank one because the
determinant has degree one on them.

## Main definitions

* `TauCeti.IsMatrixUnits.algEquivMatrixCorner`: the isomorphism `R ≃ₐ[A] Mₙ(E_{bb} R E_{bb})`,
  `x ↦ (E_{bi} x E_{jb})ᵢⱼ`.

## Main results

* `TauCeti.IsMatrixUnits.completeOrthogonalIdempotents`: the diagonal matrix units `Eᵢᵢ` form a
  complete family of orthogonal idempotents.
* `TauCeti.IsMatrixUnits.liftAlgHom_bijective_iff`: **reconstruction from rank-one corners**,
  `(aᵢⱼ) ↦ ∑ aᵢⱼ Eᵢⱼ` is an isomorphism `Mₙ(A) ≃ R` if and only if `a ↦ a E_{bb}` is a bijection
  of `A` onto the corner `E_{bb} R E_{bb}`.

## References

* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  §17A, for rings containing a complete system of matrix units.
* G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, arXiv:0809.0415v2, proof of Theorem 2.22(i), p. 34.
-/

public section

open Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n]

namespace TauCeti

namespace IsMatrixUnits

section Semiring

variable [Semiring R] {E : n → n → R} (hE : IsMatrixUnits E)
include hE

/-- The diagonal matrix units `Eᵢᵢ` form a complete family of orthogonal idempotents. -/
theorem completeOrthogonalIdempotents : CompleteOrthogonalIdempotents fun i ↦ E i i where
  idem := hE.isIdempotentElem
  ortho _ _ h := hE.mul_of_ne h _ _
  complete := hE.sum_eq_one

/-- `E_{bi} x E_{jb}` lies in the corner of `E_{bb}`. -/
theorem mul_mul_mem_corner (b i j : n) (x : R) :
    E b i * x * E j b ∈ Subsemigroup.corner (E b b) :=
  (Subsemigroup.mem_corner_iff (hE.isIdempotentElem b)).2
    ⟨by rw [← mul_assoc, ← mul_assoc, hE.mul_same], by rw [mul_assoc, hE.mul_same]⟩

end Semiring

section Algebra

variable {A : Type*} [CommSemiring A] [Semiring R] [Algebra A R] {E : n → n → R}
  (hE : IsMatrixUnits E)

/-- The entry `E_{bi} x E_{jb}` of `x`, as an element of the corner of `E_{bb}`. -/
private def cornerEntry (b : n) (x : R) (i j : n) : (hE.isIdempotentElem b).Corner :=
  ⟨E b i * x * E j b, hE.mul_mul_mem_corner b i j x⟩

private theorem val_cornerEntry (b : n) (x : R) (i j : n) :
    (hE.cornerEntry b x i j).val = E b i * x * E j b := (rfl)

variable (A) in
/-- **A semiring with a complete system of matrix units is a matrix algebra over a diagonal
corner**: for every index `b`, the map `x ↦ (E_{bi} x E_{jb})ᵢⱼ` is an isomorphism
`R ≃ₐ[A] Mₙ(E_{bb} R E_{bb})`, with inverse `(cᵢⱼ) ↦ ∑ E_{ib} cᵢⱼ E_{bj}`. -/
noncomputable def algEquivMatrixCorner (b : n) :
    R ≃ₐ[A] Matrix n n (hE.isIdempotentElem b).Corner where
  toFun x := of (hE.cornerEntry b x)
  invFun c := ∑ i, ∑ j, E i b * (c i j).val * E b j
  left_inv x := by
    have h (i j : n) : E i b * (E b i * x * E j b) * E b j = E i i * x * E j j := by
      simp only [← mul_assoc, hE.mul_same]
      rw [mul_assoc _ (E j b), hE.mul_same]
    simp only [of_apply, val_cornerEntry, h]
    simp only [← Finset.sum_mul, ← Finset.mul_sum, hE.sum_eq_one, one_mul, mul_one]
  right_inv c := by
    refine Matrix.ext fun k l ↦ Subtype.ext ?_
    have h (i j : n) : E b k * (E i b * (c i j).val * E b j) * E l b =
        if k = i then if j = l then (c i j).val else 0 else 0 := by
      rw [show E b k * (E i b * (c i j).val * E b j) * E l b =
          E b k * E i b * (c i j).val * (E b j * E l b) by simp only [mul_assoc]]
      rw [hE.mul_eq, hE.mul_eq]
      split_ifs <;> simp
    simp [val_cornerEntry, Finset.mul_sum, Finset.sum_mul, h]
  map_mul' x y := by
    refine Matrix.ext fun i j ↦ Subtype.ext ?_
    have h (k : n) :
        E b i * x * E k b * (E b k * y * E j b) = E b i * x * E k k * y * E j b := by
      rw [show E b i * x * E k b * (E b k * y * E j b) =
          E b i * x * (E k b * E b k) * y * E j b by simp only [mul_assoc], hE.mul_same]
    simp only [Matrix.mul_apply, IsIdempotentElem.Corner.val_sum, of_apply,
      IsIdempotentElem.Corner.val_mul, val_cornerEntry, h]
    simp only [← Finset.sum_mul, ← Finset.mul_sum, hE.sum_eq_one, one_mul, mul_assoc]
  map_add' x y := by
    ext i j : 2
    exact Subtype.ext (by simp [val_cornerEntry, mul_add, add_mul])
  map_smul' a x := by
    ext i j : 2
    exact Subtype.ext (by simp [val_cornerEntry])

@[simp]
theorem val_algEquivMatrixCorner_apply (b : n) (x : R) (i j : n) :
    (hE.algEquivMatrixCorner A b x i j).val = E b i * x * E j b := (rfl)

@[simp]
theorem algEquivMatrixCorner_symm_apply (b : n) (c : Matrix n n (hE.isIdempotentElem b).Corner) :
    (hE.algEquivMatrixCorner A b).symm c = ∑ i, ∑ j, E i b * (c i j).val * E b j := (rfl)

/-- The isomorphism with the matrix algebra over the corner of `E_{bb}` sends `Eᵢⱼ` to the matrix
unit `Matrix.single i j 1`. -/
@[simp]
theorem algEquivMatrixCorner_apply_eq_single_one (b i j : n) :
    hE.algEquivMatrixCorner A b (E i j) = single i j 1 := by
  refine Matrix.ext fun k l ↦ Subtype.ext ?_
  rw [val_algEquivMatrixCorner_apply, hE.mul_mul_eq, single_apply]
  split_ifs <;> simp

/-- Through the isomorphism `R ≃ₐ[A] Mₙ(E_{bb} R E_{bb})`, the map `(aᵢⱼ) ↦ ∑ aᵢⱼ Eᵢⱼ` becomes
the entrywise scalar map `(aᵢⱼ) ↦ (aᵢⱼ E_{bb})ᵢⱼ`. -/
theorem algEquivMatrixCorner_liftAlgHom (b : n) (M : Matrix n n A) :
    hE.algEquivMatrixCorner A b (hE.liftAlgHom A M) = M.map (algebraMap A _) := by
  induction M using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q hp hq => simp [hp, hq, Matrix.map_add]
  | h_std_basis i j a =>
    rw [liftAlgHom_single, map_smul, algEquivMatrixCorner_apply_eq_single_one, map_single,
      smul_single, Algebra.algebraMap_eq_smul_one]

/-- **Reconstruction from rank-one corners.** For a complete system of matrix units `E` in an
`A`-algebra `R` and any index `b`, the map `Mₙ(A) → R`, `(aᵢⱼ) ↦ ∑ aᵢⱼ Eᵢⱼ`, is bijective, hence
an isomorphism of `A`-algebras, if and only if `a ↦ a E_{bb}` is a bijection of `A` onto the
corner `E_{bb} R E_{bb}`: every element of the corner is a scalar multiple of `E_{bb}`, and
distinct scalars give distinct multiples of `E_{bb}`. -/
theorem liftAlgHom_bijective_iff (b : n) :
    Function.Bijective (hE.liftAlgHom A) ↔
      Function.Bijective (algebraMap A (hE.isIdempotentElem b).Corner) := by
  have h : ⇑(hE.liftAlgHom A) =
      (hE.algEquivMatrixCorner A b).symm ∘ fun M ↦ M.map (algebraMap A _) := by
    funext M
    rw [Function.comp_apply, ← hE.algEquivMatrixCorner_liftAlgHom b M, AlgEquiv.symm_apply_apply]
  rw [h, (hE.algEquivMatrixCorner A b).symm.bijective.of_comp_iff']
  refine ⟨fun hf ↦ ⟨fun a a' haa' ↦ ?_, fun c ↦ ?_⟩, fun hf ↦ ?_⟩
  · -- Compare the constant matrices with entries `a` and `a'`.
    have := @hf.1 (of fun _ _ ↦ a) (of fun _ _ ↦ a') (by ext; simp [haa'])
    simpa using congrFun (congrFun this b) b
  · obtain ⟨M, hM⟩ := hf.2 (of fun _ _ ↦ c)
    exact ⟨M b b, by simpa using congrFun (congrFun hM b) b⟩
  · convert ((AlgEquiv.ofBijective (Algebra.ofId A _) hf).mapMatrix (m := n)).bijective using 1
    ext M i j : 3
    simp

end Algebra

end IsMatrixUnits

end TauCeti

