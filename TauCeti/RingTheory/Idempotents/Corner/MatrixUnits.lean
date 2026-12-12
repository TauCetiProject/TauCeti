/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basis
public import TauCeti.RingTheory.Idempotents.Corner.Basic

/-!
# Matrix units and matrix algebras over a corner

A *complete system of `n × n` matrix units* in a semiring `R`, indexed by a finite type `n`, is a
family `Eᵢⱼ` with `Eᵢⱼ Eₖₗ = δⱼₖ Eᵢₗ` and `∑ᵢ Eᵢᵢ = 1`. The matrix units `Matrix.single i j 1` of
`Mₙ(α)` are the standard example. In an algebra `R` over a commutative semiring `A`, complete
systems of matrix units are the same thing as `A`-algebra maps `Mₙ(A) → R`: the system `E`
corresponds to `(aᵢⱼ) ↦ ∑ aᵢⱼ Eᵢⱼ`.

A semiring with a complete system of matrix units is a matrix algebra over each of its diagonal
corners: for every index `b`, the map `x ↦ (E_{bi} x E_{jb})ᵢⱼ` is an isomorphism of `R` with
`Mₙ(E_{bb} R E_{bb})`, with inverse `(cᵢⱼ) ↦ ∑ E_{ib} cᵢⱼ E_{bj}`. Consequently the map
`(aᵢⱼ) ↦ ∑ aᵢⱼ Eᵢⱼ` is an isomorphism `Mₙ(A) ≃ R` exactly when the diagonal corner has rank one,
in the sense that `a ↦ a E_{bb}` is a bijection of `A` onto `E_{bb} R E_{bb}`: every element of
the corner is a scalar multiple of `E_{bb}`, and only `0` kills `E_{bb}`.

This is how an algebra is recognised as a matrix algebra over its coefficient ring once it is
known to contain matrix units with rank-one diagonal corners. For a Cayley–Hamilton algebra over a
henselian local ring whose residual representation is absolutely irreducible, the matrix units
are lifted from the residual matrix algebra, and the corners have rank one because the
determinant has degree one on them.

## Main definitions

* `TauCeti.IsMatrixUnits E`: the family `E` is a complete system of matrix units.
* `TauCeti.IsMatrixUnits.algEquivMatrixCorner`: the isomorphism `R ≃ₐ[A] Mₙ(E_{bb} R E_{bb})`,
  `x ↦ (E_{bi} x E_{jb})ᵢⱼ`.
* `TauCeti.IsMatrixUnits.liftAlgHom`: the `A`-algebra map `Mₙ(A) →ₐ[A] R`,
  `(aᵢⱼ) ↦ ∑ aᵢⱼ Eᵢⱼ`.
* `TauCeti.matrixUnitsEquivAlgHom`: complete systems of matrix units in an `A`-algebra `R`
  correspond to `A`-algebra maps `Mₙ(A) →ₐ[A] R`.

## Main results

* `Matrix.isMatrixUnits_single_one`: the matrix units of `Mₙ(α)` are a complete system.
* `TauCeti.IsMatrixUnits.completeOrthogonalIdempotents`: the diagonal matrix units `Eᵢᵢ` form a
  complete family of orthogonal idempotents.
* `TauCeti.IsMatrixUnits.bijective_liftAlgHom_iff`: **reconstruction from rank-one corners**,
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

/-- A **complete system of matrix units** in a semiring `R`, indexed by a finite type `n`: a
family `Eᵢⱼ` with `Eᵢⱼ Eₖₗ = δⱼₖ Eᵢₗ` and `∑ᵢ Eᵢᵢ = 1`. The matrix units of `Mₙ(α)` are the
standard example (`Matrix.isMatrixUnits_single_one`). -/
structure IsMatrixUnits [Semiring R] (E : n → n → R) : Prop where
  /-- The multiplication rule `Eᵢⱼ Eₖₗ = δⱼₖ Eᵢₗ`. -/
  mul_eq (i j k l : n) : E i j * E k l = if j = k then E i l else 0
  /-- The diagonal matrix units sum to `1`. -/
  sum_eq_one : ∑ i, E i i = 1

namespace IsMatrixUnits

section Semiring

variable [Semiring R] {E : n → n → R} (hE : IsMatrixUnits E)
include hE

/-- `Eᵢⱼ Eⱼₗ = Eᵢₗ`. -/
theorem mul_same (i j l : n) : E i j * E j l = E i l := by
  simp [hE.mul_eq]

/-- `Eᵢⱼ Eₖₗ = 0` for `j ≠ k`. -/
theorem mul_of_ne {j k : n} (h : j ≠ k) (i l : n) : E i j * E k l = 0 := by
  simp [hE.mul_eq, h]

/-- The diagonal matrix units are idempotent. -/
theorem isIdempotentElem (i : n) : IsIdempotentElem (E i i) :=
  hE.mul_same i i i

/-- The diagonal matrix units `Eᵢᵢ` form a complete family of orthogonal idempotents. -/
theorem completeOrthogonalIdempotents : CompleteOrthogonalIdempotents fun i ↦ E i i where
  idem := hE.isIdempotentElem
  ortho _ _ h := hE.mul_of_ne h _ _
  complete := hE.sum_eq_one

/-- The image of a complete system of matrix units under a ring homomorphism is a complete
system of matrix units. -/
theorem map {S F : Type*} [Semiring S] [FunLike F R S] [RingHomClass F R S] (f : F) :
    IsMatrixUnits fun i j ↦ f (E i j) where
  mul_eq i j k l := by rw [← map_mul, hE.mul_eq, apply_ite f, map_zero]
  sum_eq_one := by rw [← map_sum, hE.sum_eq_one, map_one]

/-- `E_{bi} x E_{jb}` lies in the corner of `E_{bb}`. -/
theorem mul_mul_mem_corner (b i j : n) (x : R) :
    E b i * x * E j b ∈ Subsemigroup.corner (E b b) :=
  (Subsemigroup.mem_corner_iff (hE.isIdempotentElem b)).2
    ⟨by rw [← mul_assoc, ← mul_assoc, hE.mul_same], by rw [mul_assoc, hE.mul_same]⟩

/-- `E_{bk} Eᵢⱼ E_{lb}` is `E_{bb}` if `(i, j) = (k, l)`, and `0` otherwise. -/
theorem mul_mul_eq (b i j k l : n) :
    E b k * E i j * E l b = if i = k ∧ j = l then E b b else 0 := by
  rw [hE.mul_eq, ite_mul, zero_mul, hE.mul_eq]
  by_cases hki : i = k <;> by_cases hjl : j = l <;> simp [hki, hjl, eq_comm]

end Semiring

end IsMatrixUnits

end TauCeti

namespace Matrix

/-- The matrix units `Matrix.single i j 1` of `Mₙ(R)` are a complete system of matrix units. -/
theorem isMatrixUnits_single_one [Semiring R] :
    TauCeti.IsMatrixUnits fun i j : n ↦ single i j (1 : R) where
  mul_eq i j k l := by
    by_cases h : j = k
    · simp [h]
    · simp [h, single_mul_single_of_ne]
  sum_eq_one := sum_single_one

end Matrix

namespace TauCeti

namespace IsMatrixUnits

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
    rw [Matrix.mul_apply]
    conv_rhs => rw [← IsIdempotentElem.cornerValLinearMap_apply (R := ℕ), map_sum]
    simp only [IsIdempotentElem.cornerValLinearMap_apply, of_apply,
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

variable (A) in
/-- The linear map `(aᵢⱼ) ↦ ∑ aᵢⱼ Eᵢⱼ` underlying `TauCeti.IsMatrixUnits.liftAlgHom`. -/
private def liftLinearMap (E : n → n → R) : Matrix n n A →ₗ[A] R where
  toFun M := ∑ i, ∑ j, M i j • E i j
  map_add' M N := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a M := by simp [mul_smul, Finset.smul_sum]

private theorem liftLinearMap_single (E : n → n → R) (i j : n) (a : A) :
    liftLinearMap A E (single i j a) = a • E i j := by
  simp [liftLinearMap, single_apply, ite_and, ite_smul]

variable (A) in
/-- The `A`-algebra map `Mₙ(A) →ₐ[A] R`, `(aᵢⱼ) ↦ ∑ aᵢⱼ Eᵢⱼ`, of a complete system of matrix
units. -/
noncomputable def liftAlgHom : Matrix n n A →ₐ[A] R :=
  AlgHom.ofLinearMap (liftLinearMap A E)
    (by simp [liftLinearMap, Matrix.one_apply, hE.sum_eq_one])
    (fun M N ↦ by
      induction M using Matrix.induction_on' with
      | h_zero => simp
      | h_add p q hp hq => simp [add_mul, hp, hq]
      | h_std_basis i j a =>
        induction N using Matrix.induction_on' with
        | h_zero => simp
        | h_add p q hp hq => simp [mul_add, hp, hq]
        | h_std_basis k l c =>
          rw [liftLinearMap_single, liftLinearMap_single, smul_mul_smul_comm, hE.mul_eq]
          by_cases h : j = k
          · subst h
            simp [liftLinearMap_single]
          · simp [h, single_mul_single_of_ne])

theorem liftAlgHom_apply (M : Matrix n n A) :
    hE.liftAlgHom A M = ∑ i, ∑ j, M i j • E i j := (rfl)

@[simp]
theorem liftAlgHom_single (i j : n) (a : A) : hE.liftAlgHom A (single i j a) = a • E i j :=
  liftLinearMap_single E i j a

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
corner `E_{bb} R E_{bb}`: every element of the corner is a scalar multiple of `E_{bb}`, and only
`0` kills `E_{bb}`. -/
theorem bijective_liftAlgHom_iff (b : n) :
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

variable (n R) in
/-- Complete systems of `n × n` matrix units in an `A`-algebra `R` correspond to `A`-algebra
maps `Mₙ(A) →ₐ[A] R`: a system `E` gives `(aᵢⱼ) ↦ ∑ aᵢⱼ Eᵢⱼ`, and a map `φ` gives the images
`φ(Eᵢⱼ)` of the matrix units of `Mₙ(A)`. -/
noncomputable def matrixUnitsEquivAlgHom (A : Type*) [CommSemiring A] [Semiring R] [Algebra A R] :
    {E : n → n → R // IsMatrixUnits E} ≃ (Matrix n n A →ₐ[A] R) where
  toFun E := E.property.liftAlgHom A
  invFun φ := ⟨fun i j ↦ φ (single i j 1), Matrix.isMatrixUnits_single_one.map φ⟩
  left_inv E := Subtype.ext <| funext₂ fun i j ↦ by simp
  right_inv φ := AlgHom.ext fun M ↦ by
    conv_rhs => rw [matrix_eq_sum_single M]
    simp only [IsMatrixUnits.liftAlgHom_apply, map_sum, ← map_smul, smul_single, smul_eq_mul,
      mul_one]

@[simp]
theorem matrixUnitsEquivAlgHom_apply (A : Type*) [CommSemiring A] [Semiring R] [Algebra A R]
    (E : {E : n → n → R // IsMatrixUnits E}) :
    matrixUnitsEquivAlgHom n R A E = E.property.liftAlgHom A := (rfl)

@[simp]
theorem coe_matrixUnitsEquivAlgHom_symm_apply (A : Type*) [CommSemiring A] [Semiring R]
    [Algebra A R] (φ : Matrix n n A →ₐ[A] R) :
    ((matrixUnitsEquivAlgHom n R A).symm φ : n → n → R) = fun i j ↦ φ (single i j 1) := (rfl)

end TauCeti

