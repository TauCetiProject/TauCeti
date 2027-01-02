/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TensorProduct.BaseChange

/-!
# Tensor products across a tower of scalar extensions

The comparison equivalence inserts a scalar extension into one factor. On pure tensors,
the forward map inserts a unit and the inverse moves the middle scalar to the last factor.
The comparison is natural in both factors, and the last factor may be replaced by an isomorphic
algebra over the base ring. The comparison turns the conjugation of a map between scalar
extensions by a scalar automorphism into the conjugation by a semilinear map of the last factor.
-/

public section

open scoped TensorProduct

namespace Algebra.TensorProduct

section ScalarTower

variable (R S A T : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S] [Semiring A]
    [Algebra R A] [Semiring T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

/-- Insert an intermediate scalar extension into the second factor.
The outside algebras need not be commutative. -/
noncomputable def insertBaseChange : T ⊗[R] A ≃ₐ[S] T ⊗[S] (S ⊗[R] A) :=
  algEquivOfLinearEquivTensorProduct
    (_root_.TensorProduct.AlgebraTensorModule.cancelBaseChange R S S T A).symm
    (fun _ _ _ _ ↦ by simp) (by
      rw [_root_.TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul]
      simp only [Algebra.TensorProduct.one_def])

variable {R S A T}

/-- On pure tensors insertion places a unit in the middle factor. -/
@[simp]
theorem insertBaseChange_tmul (t : T) (a : A) :
    insertBaseChange R S A T (t ⊗ₜ[R] a) = t ⊗ₜ[S] ((1 : S) ⊗ₜ[R] a) :=
  _root_.TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul R S S t a

/-- The inverse moves the middle scalar to the first tensor factor. -/
@[simp]
theorem insertBaseChange_symm_tmul (t : T) (s : S) (a : A) :
    (insertBaseChange R S A T).symm (t ⊗ₜ[S] (s ⊗ₜ[R] a)) = (s • t) ⊗ₜ[R] a :=
  _root_.TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul R S S t a s

variable (R S A T)

/-- Extending scalars in the first factor and then tensoring over the intermediate
ring agrees with tensoring directly over the base ring. -/
noncomputable def insertBaseChangeLeft : A ⊗[R] T ≃ₐ[R] (S ⊗[R] A) ⊗[S] T :=
  (Algebra.TensorProduct.comm R A T).trans <|
    ((insertBaseChange R S A T).trans (Algebra.TensorProduct.comm S T (S ⊗[R] A))).restrictScalars R

variable {R S A T}

/-- On pure tensors the intermediate scalar is one. -/
@[simp]
theorem insertBaseChangeLeft_tmul (a : A) (t : T) :
    insertBaseChangeLeft R S A T (a ⊗ₜ[R] t) = ((1 : S) ⊗ₜ[R] a) ⊗ₜ[S] t := by
  simp [insertBaseChangeLeft]

/-- The inverse moves the middle scalar to the last tensor factor. -/
@[simp]
theorem insertBaseChangeLeft_symm_tmul (s : S) (a : A) (t : T) :
    (insertBaseChangeLeft R S A T).symm ((s ⊗ₜ[R] a) ⊗ₜ[S] t) = a ⊗ₜ[R] (s • t) := by
  apply (insertBaseChangeLeft R S A T).injective
  rw [AlgEquiv.apply_symm_apply, insertBaseChangeLeft_tmul,
    ← _root_.TensorProduct.smul_tmul, _root_.TensorProduct.smul_tmul', smul_eq_mul, mul_one]

variable {B U : Type*} [Semiring B] [Algebra R B] [Semiring U] [Algebra R U] [Algebra S U]
  [IsScalarTower R S U]

/-- Insertion of intermediate scalars commutes with maps in both factors. -/
theorem insertBaseChangeLeft_map (f : A →ₐ[R] B) (g : T →ₐ[S] U) (x : A ⊗[R] T) :
    insertBaseChangeLeft R S B U (map f (g.restrictScalars R) x) =
      map (map (AlgHom.id S S) f) g (insertBaseChangeLeft R S A T x) := by
  induction x using _root_.TensorProduct.inductionOn with
  | tmul a t => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Let `σ` be an automorphism of `S` over `R`, let `s : T → U` be `σ`-semilinear over `S`, and let
`f` be a map between the scalar extensions of `A` and `B` to `S`. Through the comparison, `f ⊗ id`
becomes a map from `A ⊗[R] T` to `B ⊗[R] T`, and similarly for `U`. Then `id ⊗ s` intertwines the
map of `f` for `T` with the map of the conjugate `σ • f (σ⁻¹ • x)` for `U`. -/
theorem insertBaseChangeLeft_symm_map_scalarConj (σ : S ≃ₐ[R] S)
    (f : S ⊗[R] A →ₐ[S] S ⊗[R] B) (s : T →ₐ[R] U)
    (hs : ∀ (r : S) (t : T), s (r • t) = σ r • s t) (x : A ⊗[R] T) :
    (insertBaseChangeLeft R S B U).symm (map (f.scalarConj σ) (AlgHom.id S U)
        (insertBaseChangeLeft R S A U (map (AlgHom.id R A) s x))) =
      map (AlgHom.id R B) s ((insertBaseChangeLeft R S B T).symm
        (map f (AlgHom.id S T) (insertBaseChangeLeft R S A T x))) := by
  induction x using _root_.TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a t =>
    simp only [map_tmul, AlgHom.id_apply, insertBaseChangeLeft_tmul, AlgHom.scalarConj_tmul,
      one_smul]
    generalize f (1 ⊗ₜ[R] a) = y
    induction y using _root_.TensorProduct.inductionOn with
    | tmul r b => simp [TauCeti.ScalarAut.smul_tmul, hs]
    | add x y hx hy =>
      simp only [TauCeti.ScalarAut.smul_add_tensor, _root_.TensorProduct.add_tmul, map_add, hx, hy]

end ScalarTower

section Congr

variable (S A : Type*) {R T T' : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Semiring A] [Algebra R A] [Semiring T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Semiring T'] [Algebra R T']

/-- For an isomorphism `e : T' ≃ T` over `R` onto an algebra over `S`, the comparison
`A ⊗[R] T' ≃ (S ⊗[R] A) ⊗[S] T`, `a ⊗ t ↦ (1 ⊗ a) ⊗ e t`. -/
noncomputable def congrInsertBaseChangeLeft (e : T' ≃ₐ[R] T) :
    A ⊗[R] T' ≃ₐ[R] (S ⊗[R] A) ⊗[S] T :=
  (congr .refl e).trans (insertBaseChangeLeft R S A T)

variable {A}

/-- On pure tensors the intermediate scalar is one. -/
@[simp]
theorem congrInsertBaseChangeLeft_tmul (e : T' ≃ₐ[R] T) (a : A) (t : T') :
    congrInsertBaseChangeLeft S A e (a ⊗ₜ[R] t) = ((1 : S) ⊗ₜ[R] a) ⊗ₜ[S] e t := by
  simp [congrInsertBaseChangeLeft]

variable {S}

/-- The inverse moves the middle scalar to the last tensor factor. -/
@[simp]
theorem congrInsertBaseChangeLeft_symm_tmul (e : T' ≃ₐ[R] T) (s : S) (a : A) (t : T) :
    (congrInsertBaseChangeLeft S A e).symm ((s ⊗ₜ[R] a) ⊗ₜ[S] t) = a ⊗ₜ[R] e.symm (s • t) := by
  simp [congrInsertBaseChangeLeft]

/-- The comparison is natural in both factors: it carries `f ⊗ h` to `(id ⊗ f) ⊗ g`, if the
isomorphisms `e` and `e'` carry `h` to `g`. -/
theorem congrInsertBaseChangeLeft_map {B U U' : Type*} [Semiring B] [Algebra R B] [Semiring U]
    [Algebra R U] [Algebra S U] [IsScalarTower R S U] [Semiring U'] [Algebra R U']
    {e : T' ≃ₐ[R] T} {e' : U' ≃ₐ[R] U} (f : A →ₐ[R] B) {g : T →ₐ[S] U} {h : T' →ₐ[R] U'}
    (hgh : ∀ t, g (e t) = e' (h t)) (x : A ⊗[R] T') :
    congrInsertBaseChangeLeft S B e' (map f h x) =
      map (map (.id S S) f) g (congrInsertBaseChangeLeft S A e x) := by
  have h' : (g.restrictScalars R).comp (e : T' →ₐ[R] T) = (e' : U' →ₐ[R] U).comp h :=
    AlgHom.ext hgh
  simp only [congrInsertBaseChangeLeft, AlgEquiv.trans_apply, congr_apply,
    AlgEquiv.refl_toAlgHom, ← insertBaseChangeLeft_map, ← AlgHom.comp_apply, ← map_comp, h',
    AlgHom.comp_id, AlgHom.id_comp]

end Congr

end Algebra.TensorProduct
