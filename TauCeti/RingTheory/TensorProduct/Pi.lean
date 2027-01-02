/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Pi
public import TauCeti.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.IsTensorProduct
public import TauCeti.LinearAlgebra.TensorProduct.Pi.RightComm
public import TauCeti.RingTheory.TensorProduct.IsBaseChange

import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import TauCeti.LinearAlgebra.TensorProduct.Pi.TensorPi

/-!
# Tensor products of algebras and products

Mathlib's `Algebra.TensorProduct.prodRight` distributes `A ⊗[R] (B × C)` over the product in the
right factor. This file gives the algebra equivalence for a product in the left factor,
`(A₁ × A₂) ⊗[R] B ≃ₐ[S] (A₁ ⊗[R] B) × (A₂ ⊗[R] B)` for an `R`-algebra `S` whose algebra
structures on `A₁` and `A₂` restrict to their given `R`-algebra structures
(`IsScalarTower R S A₁` and `IsScalarTower R S A₂`): the algebra form of Mathlib's linear
`TensorProduct.prodLeft`. It also evaluates the inverse of Mathlib's
`Algebra.TensorProduct.piScalarRight : A ⊗[R] (ι → R) ≃ₐ[S] (ι → A)` on `Pi.single i x`, so that
`simp` computes the matrix entries of a base change of an algebra map between function algebras.
Finally, let `s : B k →ₐ[A] A` be an `A`-algebra map from one factor `B k` of a finite product
`∀ k, B k` of `A`-algebras back to the base `A`; it splits the structure map `A → B k` (so, when
`A` and `B k` are commutative rings, it gives a section of `Spec (B k) → Spec A`). Base-changing
the composite of `s` with the projection onto `B k` agrees with applying Mathlib's
`Algebra.TensorProduct.piRight` decomposition, projecting to coordinate `k`, and then applying the
base change of `s` (`AlgHom.sectionBaseChange_comp_evalAlgHom`).

For a finite family the left distribution is `piLeft`. In `(∀ i, A i) ⊗[R] (∀ i, A i)`, a
product with an element of `A j ⊗[R] A j`, placed in the `j`-th components by `Pi.single j` on
both legs, is computed in `A j ⊗[R] A j`.

## Main declarations

* `Algebra.TensorProduct.prodRight_apply_fst`, `Algebra.TensorProduct.prodRight_apply_snd`:
  the coordinates of the right product comparison are the extended projections.
* `Algebra.TensorProduct.prodRight_map`: the comparison commutes with maps in the left factor.

* `Algebra.TensorProduct.prodLeft`: the algebra equivalence above.
* `Algebra.TensorProduct.piScalarRight_symm_single`: the inverse of Mathlib's
  `Algebra.TensorProduct.piScalarRight` on `Pi.single i x`.
* `Algebra.TensorProduct.piLeft`: `(∀ i, A i) ⊗[R] B ≃ₐ[R] ∀ i, A i ⊗[R] B` for finite `ι`.
* `Algebra.TensorProduct.bijective_pi_map_evalAlgHom`: for finite `ι` and `κ`, the coordinate
  projections identify `(∀ i, A i) ⊗[R] (∀ j, B j)` with the product of the `A i ⊗[R] B j`.
* `Algebra.TensorProduct.mul_map_single_single`, `Algebra.TensorProduct.map_single_single_mul`:
  in `(∀ i, A i) ⊗[R] (∀ i, A i)`, a product with an element of `A j ⊗[R] A j` placed in the
  `j`-th components only sees the `j`-th components of the other factor.
* `Algebra.TensorProduct.assoc_map_single_tmul_one_mul`,
  `Algebra.TensorProduct.one_tmul_map_single_mul_assoc`: the analogous computation of the triple
  products `(x ⊗ 1)(1 ⊗ y)` and `(1 ⊗ y)(x ⊗ 1)` in `(∀ i, A i)^{⊗ 3}`.
* `TauCeti.isPushout_pi`: pointwise pushouts of finitely many algebras along a common map give a
  pushout of the products, since base change commutes with finite products.
* `Algebra.IsPushout.isBaseChange_compLeft`: if `B' = B ⊗[R] R'`, then the power `B'ᶥ` is the base
  change of `Bᶥ` to `R'`.
* `Algebra.IsPushout.piRightComm_cancelBaseChange`: the coordinates `TensorProduct.piRightComm` of
  a vector of `T ⊗[R'] B'ᶥ = T ⊗[R] Bᶥ` over `B'` and over `B` agree.
* `AlgHom.sectionBaseChange_comp_evalAlgHom`: the base change of an `A`-algebra map
  `s : B k →ₐ[A] A`, composed with the projection onto `B k`, through Mathlib's
  `Algebra.TensorProduct.piRight`.

## Implementation notes

Instance search does not find the distributivity laws of the triple tensor power of `∀ i, A i`,
so the proofs computing products there first record its semiring structure as a local instance.
-/

public section

open scoped TensorProduct

namespace Algebra.TensorProduct

section ProdRight

variable {R S T B C U V : Type*} [CommSemiring R] [Semiring S] [Semiring T]
  [Semiring B] [Semiring C] [Algebra R S] [Algebra R T] [Algebra R B] [Algebra R C]
  [CommSemiring U] [Algebra R U] [Algebra U S] [IsScalarTower R U S]

/-- The first coordinate of the right product comparison is the extended projection. -/
@[simp]
theorem prodRight_apply_fst (z : S ⊗[R] (B × C)) :
    (prodRight R U S B C z).fst = map (AlgHom.id R S) (AlgHom.fst R B C) z := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul s b => simp
  | add x y hx hy => simp [hx, hy]

/-- The extended first projection of an inverse product comparison is its first coordinate. -/
@[simp]
theorem map_fst_prodRight_symm (z : (S ⊗[R] B) × (S ⊗[R] C)) :
    map (AlgHom.id R S) (AlgHom.fst R B C) ((prodRight R U S B C).symm z) = z.fst := by
  rw [← prodRight_apply_fst (U := U), AlgEquiv.apply_symm_apply]

/-- The second coordinate of the right product comparison is the extended projection. -/
@[simp]
theorem prodRight_apply_snd (z : S ⊗[R] (B × C)) :
    (prodRight R U S B C z).snd = map (AlgHom.id R S) (AlgHom.snd R B C) z := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul s b => simp
  | add x y hx hy => simp [hx, hy]

/-- The extended second projection of an inverse product comparison is its second coordinate. -/
@[simp]
theorem map_snd_prodRight_symm (z : (S ⊗[R] B) × (S ⊗[R] C)) :
    map (AlgHom.id R S) (AlgHom.snd R B C) ((prodRight R U S B C).symm z) = z.snd := by
  rw [← prodRight_apply_snd (U := U), AlgEquiv.apply_symm_apply]

variable [CommSemiring V] [Algebra R V] [Algebra V T] [IsScalarTower R V T]

/-- The right product comparison commutes with maps in the left tensor factor. -/
theorem prodRight_map (φ : S →ₐ[R] T) (z : S ⊗[R] (B × C)) :
    prodRight R V T B C (map φ (AlgHom.id R (B × C)) z) =
      Prod.map (map φ (AlgHom.id R B)) (map φ (AlgHom.id R C)) (prodRight R U S B C z) := by
  apply Prod.ext <;>
    simp only [Prod.map_fst, Prod.map_snd, prodRight_apply_fst, prodRight_apply_snd,
      ← AlgHom.comp_apply, ← map_comp, AlgHom.comp_id, AlgHom.id_comp]

/-- The inverse right product comparison commutes with maps in the left tensor factor. -/
@[simp]
theorem map_prodRight_symm (φ : S →ₐ[R] T) (z : (S ⊗[R] B) × (S ⊗[R] C)) :
    map φ (AlgHom.id R (B × C)) ((prodRight R R S B C).symm z) =
      (prodRight R R T B C).symm
        (Prod.map (map φ (AlgHom.id R B)) (map φ (AlgHom.id R C)) z) := by
  apply (prodRight R R T B C).injective
  simp only [prodRight_map (U := R), AlgEquiv.apply_symm_apply]

end ProdRight

variable (R S A₁ A₂ B : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S] [Semiring A₁]
  [Semiring A₂] [Semiring B] [Algebra R A₁] [Algebra S A₁] [IsScalarTower R S A₁] [Algebra R A₂]
  [Algebra S A₂] [IsScalarTower R S A₂] [Algebra R B]

/-- The tensor product of algebras distributes over a product in the left factor:
`(A₁ × A₂) ⊗[R] B ≃ₐ[S] (A₁ ⊗[R] B) × (A₂ ⊗[R] B)`, linear over an `R`-algebra `S` whose algebra
structures on `A₁` and `A₂` restrict to their given `R`-algebra structures. -/
def prodLeft : (A₁ × A₂) ⊗[R] B ≃ₐ[S] (A₁ ⊗[R] B) × (A₂ ⊗[R] B) :=
  algEquivOfLinearEquivTensorProduct
    (_root_.TensorProduct.prodLeft R S A₁ A₂ B) (fun ⟨_, _⟩ ⟨_, _⟩ _ _ ↦ by simp)
    -- `(1, 1)` is `1` and `1 ⊗ₜ 1` is `1` (`Prod.mk_one_one`, `Algebra.TensorProduct.one_def`),
    -- both by `rfl`.
    (_root_.TensorProduct.prodLeft_tmul R S A₁ A₂ B 1 1 1)

variable {R S A₁ A₂ B}

/-- The linear equivalence underlying `prodLeft` is Mathlib's `TensorProduct.prodLeft`. -/
@[simp]
theorem prodLeft_toLinearEquiv :
    (prodLeft R S A₁ A₂ B).toLinearEquiv = _root_.TensorProduct.prodLeft R S A₁ A₂ B := by
  rw [prodLeft]
  rfl

/-- `prodLeft` sends a pure tensor `a ⊗ₜ b` to the pair `(a.1 ⊗ₜ b, a.2 ⊗ₜ b)`. -/
@[simp]
theorem prodLeft_tmul (a : A₁ × A₂) (b : B) :
    prodLeft R S A₁ A₂ B (a ⊗ₜ b) = (a.1 ⊗ₜ b, a.2 ⊗ₜ b) := by
  obtain ⟨a₁, a₂⟩ := a
  rw [prodLeft, algEquivOfLinearEquivTensorProduct_apply, _root_.TensorProduct.prodLeft_tmul]

/-- The first component of `prodLeft z` is the tensor product of the first projection
`A₁ × A₂ → A₁` with the identity on `B`, applied to `z`. -/
@[simp]
theorem prodLeft_apply_fst (z : (A₁ × A₂) ⊗[R] B) :
    (prodLeft R S A₁ A₂ B z).1 = map (AlgHom.fst S A₁ A₂) (AlgHom.id R B) z := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a b => simp
  | add x y hx hy => simp [hx, hy]

/-- The second component of `prodLeft z` is the tensor product of the second projection
`A₁ × A₂ → A₂` with the identity on `B`, applied to `z`. -/
@[simp]
theorem prodLeft_apply_snd (z : (A₁ × A₂) ⊗[R] B) :
    (prodLeft R S A₁ A₂ B z).2 = map (AlgHom.snd S A₁ A₂) (AlgHom.id R B) z := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a b => simp
  | add x y hx hy => simp [hx, hy]

/-- Splitting a binary product in the first tensor factor commutes with maps in
the second factor. -/
theorem prodLeft_map {C : Type*} [Semiring C] [Algebra R C]
    (g : B →ₐ[R] C) (x : (A₁ × A₂) ⊗[R] B) :
    prodLeft R S A₁ A₂ C (map (AlgHom.id S (A₁ × A₂)) g x) =
      Prod.map (map (AlgHom.id S A₁) g) (map (AlgHom.id S A₂) g) (prodLeft R S A₁ A₂ B x) := by
  apply Prod.ext <;>
    simp only [Prod.map_fst, Prod.map_snd, prodLeft_apply_fst, prodLeft_apply_snd,
      ← AlgHom.comp_apply, ← map_comp, AlgHom.comp_id, AlgHom.id_comp]

/-- The inverse of `prodLeft` sends `(a₁ ⊗ₜ b, a₂ ⊗ₜ b)` to `(a₁, a₂) ⊗ₜ b`. -/
@[simp]
theorem prodLeft_symm_tmul (a₁ : A₁) (a₂ : A₂) (b : B) :
    (prodLeft R S A₁ A₂ B).symm (a₁ ⊗ₜ b, a₂ ⊗ₜ b) = (a₁, a₂) ⊗ₜ b :=
  (AlgEquiv.symm_apply_eq _).2 (prodLeft_tmul (a₁, a₂) b).symm

/-- The inverse of `piScalarRight` sends `Pi.single i x` to `x ⊗ₜ Pi.single i 1`: the algebra form
of Mathlib's `TensorProduct.piScalarRight_symm_single`. -/
@[simp]
theorem piScalarRight_symm_single (R S A : Type*) {ι : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [Semiring A] [Algebra R A] [Algebra S A] [IsScalarTower R S A] [Fintype ι]
    [DecidableEq ι] (x : A) (i : ι) :
    (piScalarRight R S A ι).symm (Pi.single i x) = x ⊗ₜ Pi.single i 1 := by
  rw [AlgEquiv.symm_apply_eq]
  ext k
  simp [Pi.single_apply]

section piLeft

variable (R : Type*) {ι : Type*} (A : ι → Type*) (B : Type*) [CommSemiring R]
  [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] [Semiring B] [Algebra R B]
  [Fintype ι] [DecidableEq ι]

/-- The tensor product of algebras distributes over a finite product in the left factor:
`(∀ i, A i) ⊗[R] B ≃ₐ[R] ∀ i, A i ⊗[R] B`. This is the algebra form of Mathlib's linear
`TensorProduct.piLeft`, and the left counterpart of `Algebra.TensorProduct.piRight`. -/
def piLeft : (∀ i, A i) ⊗[R] B ≃ₐ[R] ∀ i, A i ⊗[R] B :=
  (Algebra.TensorProduct.comm R _ _).trans <| (Algebra.TensorProduct.piRight R R B A).trans <|
    AlgEquiv.piCongrRight fun i ↦ Algebra.TensorProduct.comm R B (A i)

variable {R A B}

/-- `piLeft` sends a pure tensor `a ⊗ₜ b` to the family `fun i ↦ a i ⊗ₜ b`. -/
@[simp]
theorem piLeft_tmul (a : ∀ i, A i) (b : B) :
    piLeft R A B (a ⊗ₜ b) = fun i ↦ a i ⊗ₜ b := by
  ext i
  simp [piLeft]

/-- The inverse of `piLeft` sends `fun i ↦ a i ⊗ₜ b` to `a ⊗ₜ b`. -/
@[simp]
theorem piLeft_symm_tmul (a : ∀ i, A i) (b : B) :
    (piLeft R A B).symm (fun i ↦ a i ⊗ₜ b) = a ⊗ₜ b :=
  (AlgEquiv.symm_apply_eq _).2 (piLeft_tmul a b).symm

/-- The inverse of `piLeft` sends `Pi.single i (a ⊗ₜ b)` to `Pi.single i a ⊗ₜ b`. -/
@[simp]
theorem piLeft_symm_single (i : ι) (a : A i) (b : B) :
    (piLeft R A B).symm (Pi.single i (a ⊗ₜ b)) = Pi.single i a ⊗ₜ b := by
  rw [AlgEquiv.symm_apply_eq, piLeft_tmul]
  ext j
  exact (Pi.apply_single (fun j (x : A j) ↦ x ⊗ₜ[R] b)
    (fun _ ↦ _root_.TensorProduct.zero_tmul _ _) i a j).symm

/-- The `i`-th coordinate of `piLeft R A B x` is the image of `x` under the coordinate projection
`∀ i, A i → A i` tensored with the identity of `B`. -/
@[simp]
theorem piLeft_apply (x : (∀ i, A i) ⊗[R] B) (i : ι) :
    piLeft R A B x i = map (Pi.evalAlgHom R A i) (AlgHom.id R B) x := by
  induction x with
  | tmul a b => simp
  | add x y hx hy => simp [hx, hy]

/-- The inverse of `piLeft` sends `Pi.single i x` to the image of `x` under the inclusion
`A i → ∀ i, A i` tensored with the identity of `B`. -/
theorem piLeft_symm_single_eq_map (i : ι) (x : A i ⊗[R] B) :
    (piLeft R A B).symm (Pi.single i x) =
      _root_.TensorProduct.map (LinearMap.single R A i) LinearMap.id x := by
  induction x with
  | tmul a b => simp
  | add x y hx hy => simp [Pi.single_add, hx, hy]

/-- Splitting a finite product in the first tensor factor commutes with maps in
the second factor. -/
theorem piLeft_map {C : Type*} [Semiring C] [Algebra R C]
    (g : B →ₐ[R] C) (x : (∀ i, A i) ⊗[R] B) (i : ι) :
    piLeft R A C (map (AlgHom.id R (∀ i, A i)) g x) i =
      map (AlgHom.id R (A i)) g (piLeft R A B x i) := by
  simp only [piLeft_apply, ← AlgHom.comp_apply, ← map_comp, AlgHom.comp_id, AlgHom.id_comp]

end piLeft

/-- The tensor product of two finite products of algebras is the product of the tensor products of
the factors, by the tensor products of the coordinate projections. -/
theorem bijective_pi_map_evalAlgHom (R : Type*) [CommSemiring R] {ι κ : Type*} [Finite ι]
    [Finite κ] (A : ι → Type*) (B : κ → Type*) [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)]
    [∀ j, Semiring (B j)] [∀ j, Algebra R (B j)] :
    Function.Bijective (RingHom.pi fun ij : ι × κ ↦
      (map (Pi.evalAlgHom R A ij.1) (Pi.evalAlgHom R B ij.2)).toRingHom) := by
  classical
  -- As a linear map, this is `TauCeti.piTensorPi` for the identity indexing of the pairs.
  convert (TauCeti.piTensorPi R A B (l := Prod.fst) (r := Prod.snd) Function.bijective_id).bijective
    using 1
  funext x
  induction x with
  | tmul a b => funext ij; simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]

section single

variable {R ι : Type*} {A : ι → Type*} [CommSemiring R] [∀ i, Semiring (A i)]
  [∀ i, Algebra R (A i)] [DecidableEq ι]

/-- In `(∀ i, A i) ⊗[R] (∀ i, A i)`, multiplying on the right by an element of `A j ⊗[R] A j`
placed in the `j`-th components only sees the `j`-th components of the left factor. -/
theorem mul_map_single_single (x : (∀ i, A i) ⊗[R] (∀ i, A i)) (j : ι) (y : A j ⊗[R] A j) :
    x * _root_.TensorProduct.map (LinearMap.single R A j) (LinearMap.single R A j) y =
      _root_.TensorProduct.map (LinearMap.single R A j) (LinearMap.single R A j)
        (_root_.TensorProduct.map (LinearMap.proj j) (LinearMap.proj j) x * y) := by
  induction x using _root_.TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']
  | tmul a b =>
    induction y using _root_.TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']
    | tmul c d => simp [← Pi.single_mul_right]

/-- In `(∀ i, A i) ⊗[R] (∀ i, A i)`, multiplying on the left by an element of `A j ⊗[R] A j`
placed in the `j`-th components only sees the `j`-th components of the right factor. -/
theorem map_single_single_mul (j : ι) (y : A j ⊗[R] A j) (x : (∀ i, A i) ⊗[R] (∀ i, A i)) :
    _root_.TensorProduct.map (LinearMap.single R A j) (LinearMap.single R A j) y * x =
      _root_.TensorProduct.map (LinearMap.single R A j) (LinearMap.single R A j)
        (y * _root_.TensorProduct.map (LinearMap.proj j) (LinearMap.proj j) x) := by
  induction x using _root_.TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [mul_add, map_add, hx, hx']
  | tmul a b =>
    induction y using _root_.TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [add_mul, map_add, hy, hy']
    | tmul c d => simp [← Pi.single_mul_left]

/-- The `j`-th part of the triple product `(x ⊗ 1)(1 ⊗ y)` in `(∀ i, A i)^{⊗ 3}`, for `x` placed in
the `i`-th components and `y` in the `j`-th components: it is computed in `A j ⊗[R] A j ⊗[R] A j`
from the `j`-th components of `x`. -/
theorem assoc_map_single_tmul_one_mul (i j : ι) (u : A i ⊗[R] A i) (v : A j ⊗[R] A j) :
    _root_.TensorProduct.assoc R _ _ _
        (_root_.TensorProduct.map (LinearMap.single R A i) (LinearMap.single R A i) u ⊗ₜ
          (1 : ∀ i, A i)) *
        ((1 : ∀ i, A i) ⊗ₜ _root_.TensorProduct.map (LinearMap.single R A j)
          (LinearMap.single R A j) v) =
      _root_.TensorProduct.map (LinearMap.single R A j)
        (_root_.TensorProduct.map (LinearMap.single R A j) (LinearMap.single R A j))
        (_root_.TensorProduct.assoc R _ _ _ (_root_.TensorProduct.map (LinearMap.proj j)
          (LinearMap.proj j) (_root_.TensorProduct.map (LinearMap.single R A i)
            (LinearMap.single R A i) u) ⊗ₜ (1 : A j)) * ((1 : A j) ⊗ₜ v)) := by
  let _ : Semiring ((∀ i, A i) ⊗[R] ((∀ i, A i) ⊗[R] (∀ i, A i))) := inferInstance
  induction u using _root_.TensorProduct.inductionOn with
  | add u u' hu hu' => simp only [map_add, _root_.TensorProduct.add_tmul, add_mul, hu, hu']
  | tmul a b =>
    induction v using _root_.TensorProduct.inductionOn with
    | add v v' hv hv' => simp only [map_add, _root_.TensorProduct.tmul_add, mul_add, hv, hv']
    | tmul c d =>
      rcases eq_or_ne j i with rfl | h
      · simp [← Pi.single_mul_right]
      · simp [← Pi.single_mul_right, Pi.single_eq_of_ne h]

/-- The `j`-th part of the triple product `(1 ⊗ y)(x ⊗ 1)` in `(∀ i, A i)^{⊗ 3}`, for `x` placed in
the `i`-th components and `y` in the `j`-th components: it is computed in `A j ⊗[R] A j ⊗[R] A j`
from the `j`-th components of `x`. -/
theorem one_tmul_map_single_mul_assoc (i j : ι) (u : A i ⊗[R] A i) (v : A j ⊗[R] A j) :
    ((1 : ∀ i, A i) ⊗ₜ _root_.TensorProduct.map (LinearMap.single R A j)
        (LinearMap.single R A j) v) *
        _root_.TensorProduct.assoc R _ _ _
          (_root_.TensorProduct.map (LinearMap.single R A i) (LinearMap.single R A i) u ⊗ₜ
            (1 : ∀ i, A i)) =
      _root_.TensorProduct.map (LinearMap.single R A j)
        (_root_.TensorProduct.map (LinearMap.single R A j) (LinearMap.single R A j))
        (((1 : A j) ⊗ₜ v) * _root_.TensorProduct.assoc R _ _ _ (_root_.TensorProduct.map
          (LinearMap.proj j) (LinearMap.proj j) (_root_.TensorProduct.map
            (LinearMap.single R A i) (LinearMap.single R A i) u) ⊗ₜ (1 : A j))) := by
  let _ : Semiring ((∀ i, A i) ⊗[R] ((∀ i, A i) ⊗[R] (∀ i, A i))) := inferInstance
  induction u using _root_.TensorProduct.inductionOn with
  | add u u' hu hu' => simp only [map_add, _root_.TensorProduct.add_tmul, mul_add, hu, hu']
  | tmul a b =>
    induction v using _root_.TensorProduct.inductionOn with
    | add v v' hv hv' => simp only [map_add, _root_.TensorProduct.tmul_add, add_mul, hv, hv']
    | tmul c d =>
      rcases eq_or_ne j i with rfl | h
      · simp [← Pi.single_mul_left]
      · simp [← Pi.single_mul_left, Pi.single_eq_of_ne h]

end single

end Algebra.TensorProduct

namespace AlgHom

/-- For an `A`-algebra map `s : B k →ₐ[A] A` from one factor of a finite product back to the
base `A` (it splits the structure map `A → B k`; when `A` and `B k` are commutative rings, it gives
a section of `Spec (B k) → Spec A`), the base change to `T` of `s` composed with the projection
`Pi.evalAlgHom A B k` is Mathlib's `Algebra.TensorProduct.piRight`, followed by the projection to
coordinate `k` and the base change of `s`. -/
@[simp]
theorem sectionBaseChange_comp_evalAlgHom {A : Type*} [CommSemiring A]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {B : κ → Type*}
    [∀ k, Semiring (B k)] [∀ k, Algebra A (B k)] {k : κ} (s : B k →ₐ[A] A)
    (T : Type*) [CommSemiring T] [Algebra A T] (x : T ⊗[A] (∀ k, B k)) :
    (s.comp (Pi.evalAlgHom A B k)).sectionBaseChange T x =
      s.sectionBaseChange T (Algebra.TensorProduct.piRight A T T B x k) := by
  induction x using TensorProduct.inductionOn with
  | tmul t b => simp
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

end AlgHom

namespace TauCeti

/-- **Pushouts commute with finite products.** If each `S'ᵢ` is the pushout `R' ⊗_R Sᵢ`, then
`∏ S'ᵢ` is the pushout `R' ⊗_R ∏ Sᵢ`, for an algebra structure of `∏ S'ᵢ` over `∏ Sᵢ` acting
componentwise. The scalar tower over `∏ Sᵢ` is stated for the action of the algebra
structure, which differs syntactically from the pointwise action `Pi.smul'`. -/
theorem isPushout_pi {ι : Type*} [_root_.Finite ι] {R R' : Type*} [CommSemiring R] [CommSemiring R']
    [Algebra R R'] {S S' : ι → Type*} [∀ i, CommSemiring (S i)] [∀ i, CommSemiring (S' i)]
    [∀ i, Algebra R (S i)]
    [∀ i, Algebra R (S' i)] [∀ i, Algebra R' (S' i)] [∀ i, Algebra (S i) (S' i)]
    [∀ i, IsScalarTower R (S i) (S' i)] [∀ i, IsScalarTower R R' (S' i)]
    [Algebra (∀ i, S i) (∀ i, S' i)]
    [@IsScalarTower R (∀ i, S i) (∀ i, S' i) Algebra.toSMul Algebra.toSMul Algebra.toSMul]
    (hmap : ∀ x i, algebraMap (∀ i, S i) (∀ i, S' i) x i = algebraMap (S i) (S' i) (x i))
    [∀ i, Algebra.IsPushout R (S i) R' (S' i)] :
    Algebra.IsPushout R (∀ i, S i) R' (∀ i, S' i) := by
  have hbc := IsBaseChange.pi (S := R')
    (fun i ↦ (IsScalarTower.toAlgHom R (S i) (S' i)).toLinearMap)
    fun i ↦ (Algebra.IsPushout.symm (inferInstance : Algebra.IsPushout R (S i) R' (S' i))).out
  have heq : (IsScalarTower.toAlgHom R (∀ i, S i) (∀ i, S' i)).toLinearMap =
      LinearMap.pi fun i ↦
        (IsScalarTower.toAlgHom R (S i) (S' i)).toLinearMap ∘ₗ LinearMap.proj i :=
    LinearMap.ext fun x ↦ funext (hmap x)
  have : Algebra.IsPushout R R' (∀ i, S i) (∀ i, S' i) := ⟨heq ▸ hbc⟩
  exact this.symm

end TauCeti

namespace Algebra.IsPushout

/-- If `B' = B ⊗[R] R'`, then `B'ᶥ` is the base change of `Bᶥ` to `R'`. -/
theorem isBaseChange_compLeft (R B R' B' ι : Type*) [CommSemiring R] [CommSemiring B]
    [CommSemiring R'] [CommSemiring B'] [Algebra R B] [Algebra R R'] [Algebra R' B'] [Algebra R B']
    [Algebra B B'] [IsScalarTower R R' B'] [IsScalarTower R B B'] [Algebra.IsPushout R B R' B']
    [_root_.Finite ι] :
    IsBaseChange R' ((IsScalarTower.toAlgHom R B B').toLinearMap.compLeft ι) :=
  .finitePow ι (Algebra.IsPushout.symm ‹Algebra.IsPushout R B R' B'›).out

/-- The coordinates over `B` of a vector of `T ⊗[R'] B'ᶥ = T ⊗[R] Bᶥ` are its coordinates over `B'`,
under the identification `B' ⊗[R'] T = B ⊗[R] T`. -/
theorem piRightComm_cancelBaseChange {R B R' B' T ι : Type*} [CommSemiring R] [CommSemiring B]
    [CommRing R'] [CommRing B'] [CommRing T] [Algebra R B] [Algebra R R'] [Algebra R' B']
    [Algebra R B'] [Algebra B B'] [IsScalarTower R R' B'] [IsScalarTower R B B']
    [Algebra.IsPushout R B R' B'] [Algebra R' T] [Algebra R T] [IsScalarTower R R' T] [Fintype ι]
    [DecidableEq ι] (y : T ⊗[R'] (ι → B')) (i : ι) :
    TensorProduct.piRightComm R T (fun _ ↦ B)
        ((isBaseChange_compLeft R B R' B' ι).cancelBaseChange T T y) i =
      cancelBaseChangeAlg R B R' B' T (TensorProduct.piRightComm R' T (fun _ ↦ B') y i) := by
  induction y using (isBaseChange_compLeft R B R' B' ι).tensorProduct_induction T with
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul t v =>
    rw [IsBaseChange.cancelBaseChange_tmul, TensorProduct.piRightComm_tmul,
      TensorProduct.piRightComm_tmul, ← AlgEquiv.symm_apply_eq, cancelBaseChangeAlg_symm_tmul]
    simp

end Algebra.IsPushout
