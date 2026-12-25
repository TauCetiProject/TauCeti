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

More generally, matrix units need not be given: it is enough to have an idempotent `f` and elements
`cᵢ` (columns) and `rᵢ` (rows) with `rᵢ cⱼ = δᵢⱼ f` and `∑ cᵢ rᵢ = 1`, that is, a decomposition of
`1` into orthogonal idempotents `cᵢ rᵢ` equivalent to `f`. Then `x ↦ (rᵢ x cⱼ)ᵢⱼ` is an isomorphism
of `R` with `Mₙ(f R f)`.

## Main definitions

* `IsIdempotentElem.algEquivMatrixCorner`: the isomorphism `R ≃ₐ[A] Mₙ(f R f)`,
  `x ↦ (rᵢ x cⱼ)ᵢⱼ`, for `rᵢ cⱼ = δᵢⱼ f` and `∑ cᵢ rᵢ = 1`.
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

/-! ### Rows and columns through an idempotent -/

namespace IsIdempotentElem

variable {A : Type*} [CommSemiring A] [Semiring R] [Algebra A R] {f : R} {c r : n → R}

/-- If `rᵢ cⱼ = δᵢⱼ f` and `∑ cᵢ rᵢ = 1`, then `f` fixes each row `rᵢ`. -/
private theorem mul_row (h : ∀ i j, r i * c j = if i = j then f else 0)
    (hsum : ∑ i, c i * r i = 1) (i : n) : f * r i = r i := by
  conv_rhs => rw [← mul_one (r i), ← hsum, Finset.mul_sum]
  simp [← mul_assoc, h]

/-- If `rᵢ cⱼ = δᵢⱼ f` and `∑ cᵢ rᵢ = 1`, then `f` fixes each column `cᵢ`. -/
private theorem column_mul (h : ∀ i j, r i * c j = if i = j then f else 0)
    (hsum : ∑ i, c i * r i = 1) (i : n) : c i * f = c i := by
  conv_rhs => rw [← one_mul (c i), ← hsum, Finset.sum_mul]
  simp [mul_assoc, h]

/-- The entry `rᵢ x cⱼ` of `x`, as an element of the corner of `f`. -/
private def cornerEntry (hf : IsIdempotentElem f)
    (h : ∀ i j, r i * c j = if i = j then f else 0) (hsum : ∑ i, c i * r i = 1)
    (x : R) (i j : n) : hf.Corner :=
  ⟨r i * x * c j, (Subsemigroup.mem_corner_iff hf).2
    ⟨by simp only [← mul_assoc, mul_row h hsum], by rw [mul_assoc, column_mul h hsum]⟩⟩

private theorem val_cornerEntry (hf : IsIdempotentElem f)
    (h : ∀ i j, r i * c j = if i = j then f else 0) (hsum : ∑ i, c i * r i = 1)
    (x : R) (i j : n) : (hf.cornerEntry h hsum x i j).val = r i * x * c j := (rfl)

variable (A) in
/-- **A decomposition of `1` through an idempotent identifies an algebra with matrices over the
corner of the idempotent.** Let `f` be an idempotent of `R` and let `cᵢ`, `rᵢ` satisfy
`rᵢ cⱼ = δᵢⱼ f` and `∑ cᵢ rᵢ = 1`: the `cᵢ rᵢ` are then orthogonal idempotents with sum `1`, each
equivalent to `f`. The map `x ↦ (rᵢ x cⱼ)ᵢⱼ` is an isomorphism `R ≃ₐ[A] Mₙ(f R f)`, with inverse
`(aᵢⱼ) ↦ ∑ cᵢ aᵢⱼ rⱼ`. -/
noncomputable def algEquivMatrixCorner (hf : IsIdempotentElem f)
    (h : ∀ i j, r i * c j = if i = j then f else 0) (hsum : ∑ i, c i * r i = 1) :
    R ≃ₐ[A] Matrix n n hf.Corner where
  toFun x := of (hf.cornerEntry h hsum x)
  invFun a := ∑ i, ∑ j, c i * (a i j).val * r j
  left_inv x := by
    have hx (i j : n) : c i * (r i * x * c j) * r j = c i * r i * x * (c j * r j) := by
      simp only [mul_assoc]
    simp only [of_apply, val_cornerEntry, hx]
    simp only [← Finset.sum_mul, ← Finset.mul_sum, hsum, one_mul, mul_one]
  right_inv a := by
    refine Matrix.ext fun k l ↦ Subtype.ext ?_
    have ha (i j : n) : r k * (c i * (a i j).val * r j) * c l =
        if k = i then if j = l then (a i j).val else 0 else 0 := by
      rw [show r k * (c i * (a i j).val * r j) * c l = r k * c i * (a i j).val * (r j * c l) by
        simp only [mul_assoc], h, h]
      split_ifs <;> simp
    simp [val_cornerEntry, Finset.mul_sum, Finset.sum_mul, ha]
  map_mul' x y := by
    refine Matrix.ext fun i j ↦ Subtype.ext ?_
    have hxy (l : n) : r i * x * c l * (r l * y * c j) = r i * x * (c l * r l) * (y * c j) := by
      simp only [mul_assoc]
    rw [Matrix.mul_apply, Corner.val_sum]
    simp only [of_apply, Corner.val_mul, val_cornerEntry, hxy]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one]
    simp only [mul_assoc]
  map_add' x y := by
    ext i j : 2
    exact Subtype.ext (by simp [val_cornerEntry, mul_add, add_mul])
  map_smul' a x := by
    ext i j : 2
    exact Subtype.ext (by simp [val_cornerEntry])

@[simp]
theorem val_algEquivMatrixCorner_apply (hf : IsIdempotentElem f)
    (h : ∀ i j, r i * c j = if i = j then f else 0) (hsum : ∑ i, c i * r i = 1)
    (x : R) (i j : n) : (hf.algEquivMatrixCorner A h hsum x i j).val = r i * x * c j := (rfl)

@[simp]
theorem algEquivMatrixCorner_symm_apply (hf : IsIdempotentElem f)
    (h : ∀ i j, r i * c j = if i = j then f else 0) (hsum : ∑ i, c i * r i = 1)
    (a : Matrix n n hf.Corner) :
    (hf.algEquivMatrixCorner A h hsum).symm a = ∑ i, ∑ j, c i * (a i j).val * r j := (rfl)

/-- The corner entry `a` placed between column `i` and row `j` gives a single-entry matrix. -/
@[simp]
theorem algEquivMatrixCorner_apply_mul_val_mul (hf : IsIdempotentElem f)
    (h : ∀ i j, r i * c j = if i = j then f else 0) (hsum : ∑ i, c i * r i = 1)
    (i j : n) (a : hf.Corner) :
    hf.algEquivMatrixCorner A h hsum (c i * a.val * r j) = single i j a := by
  refine Matrix.ext fun k l ↦ Subtype.ext ?_
  rw [val_algEquivMatrixCorner_apply, show r k * (c i * a.val * r j) * c l =
    r k * c i * a.val * (r j * c l) by simp only [mul_assoc], h, h, single_apply]
  by_cases hki : k = i <;> by_cases hjl : j = l <;>
    simp [hki, hjl, (eq_comm : i = k ↔ k = i)]

/-- Column `i` times row `j` maps to the matrix unit at `(i, j)`. -/
@[simp]
theorem algEquivMatrixCorner_apply_mul (hf : IsIdempotentElem f)
    (h : ∀ i j, r i * c j = if i = j then f else 0) (hsum : ∑ i, c i * r i = 1)
    (i j : n) :
    hf.algEquivMatrixCorner A h hsum (c i * r j) = single i j 1 := by
  simpa only [Corner.val_one, column_mul h hsum] using
    hf.algEquivMatrixCorner_apply_mul_val_mul (A := A) h hsum i j 1

/-- The entries of the matrix of `x` are its coordinates on the columns:
`x cⱼ = ∑ᵢ cᵢ aᵢⱼ`, where `aᵢⱼ ∈ f R f` are the entries of the matrix of `x`. -/
theorem sum_mul_algEquivMatrixCorner_apply (hf : IsIdempotentElem f)
    (h : ∀ i j, r i * c j = if i = j then f else 0) (hsum : ∑ i, c i * r i = 1)
    (x : R) (j : n) :
    ∑ i, c i * (hf.algEquivMatrixCorner A h hsum x i j).val = x * c j := by
  simp only [val_algEquivMatrixCorner_apply, ← mul_assoc, ← Finset.sum_mul, hsum, one_mul]

end IsIdempotentElem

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

end Semiring

section Algebra

variable {A : Type*} [CommSemiring A] [Semiring R] [Algebra A R] {E : n → n → R}
  (hE : IsMatrixUnits E)

variable (A) in
/-- **A semiring with a complete system of matrix units is a matrix algebra over a diagonal
corner**: for every index `b`, the map `x ↦ (E_{bi} x E_{jb})ᵢⱼ` is an isomorphism
`R ≃ₐ[A] Mₙ(E_{bb} R E_{bb})`, with inverse `(cᵢⱼ) ↦ ∑ E_{ib} cᵢⱼ E_{bj}`. It is the isomorphism
of `IsIdempotentElem.algEquivMatrixCorner` for the columns `E_{ib}` and the rows `E_{bi}`. -/
noncomputable def algEquivMatrixCorner (b : n) :
    R ≃ₐ[A] Matrix n n (hE.isIdempotentElem b).Corner :=
  (hE.isIdempotentElem b).algEquivMatrixCorner A (c := fun i ↦ E i b) (r := fun i ↦ E b i)
    (fun i j ↦ hE.mul_eq b i j b) (by simp only [hE.mul_same, hE.sum_eq_one])

@[simp]
theorem val_algEquivMatrixCorner_apply (b : n) (x : R) (i j : n) :
    (hE.algEquivMatrixCorner A b x i j).val = E b i * x * E j b :=
  IsIdempotentElem.val_algEquivMatrixCorner_apply ..

@[simp]
theorem algEquivMatrixCorner_symm_apply (b : n) (c : Matrix n n (hE.isIdempotentElem b).Corner) :
    (hE.algEquivMatrixCorner A b).symm c = ∑ i, ∑ j, E i b * (c i j).val * E b j :=
  IsIdempotentElem.algEquivMatrixCorner_symm_apply ..

/-- The isomorphism with the matrix algebra over the corner of `E_{bb}` sends `Eᵢⱼ` to the matrix
unit `Matrix.single i j 1`. -/
@[simp]
theorem algEquivMatrixCorner_apply_eq_single_one (b i j : n) :
    hE.algEquivMatrixCorner A b (E i j) = single i j 1 := by
  simpa only [algEquivMatrixCorner, hE.mul_same] using
    ((hE.isIdempotentElem b).algEquivMatrixCorner_apply_mul (A := A)
      (c := fun i ↦ E i b) (r := fun i ↦ E b i) (fun i j ↦ hE.mul_eq b i j b)
      (by simp only [hE.mul_same, hE.sum_eq_one]) i j)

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

