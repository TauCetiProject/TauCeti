/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Defs
public import TauCeti.Algebra.MvPolynomial.Lift
public import TauCeti.RingTheory.WittVector.Truncated.Basic

/-!
# Truncated Witt vectors as algebra maps out of a polynomial ring

An `R`-algebra map `f` out of the polynomial ring `R[X₀, …, X_{n-1}]` into `A` is the same as the
truncated Witt vector of length `n` over `A` with coordinates `f(X₀), …, f(X_{n-1})`
(`TruncatedWittVector.algHomEquiv`). This is `MvPolynomial.aevalEquiv` read through the
coordinates of `TruncatedWittVector p n A` (`TruncatedWittVector.coeffEquiv`). The correspondence
is natural in the value algebra: post-composing with `φ : A →ₐ[R] B` changes the coefficients of the
Witt vector along `φ` (`TruncatedWittVector.algHomEquiv_comp`).

So the polynomial ring corepresents the set-valued functor `A ↦ W_n(A)`; transporting the
additive group law of `W_n` (addition, zero and negation) along this bijection gives its
coordinate Hopf algebra.

More generally, for a type `κ`, an algebra map out of the polynomial ring on `κ × Fin n` is the same
as a family of truncated Witt vectors indexed by `κ` (`TruncatedWittVector.piAlgHomEquiv`): it is
the image of the *generic family* (`TruncatedWittVector.generic`), whose coordinates are the
variables. Taking `κ` to be the set of positions of a matrix, or of two matrices, describes matrices
and pairs of matrices over `W_n(A)` (`TruncatedWittVector.matrixAlgHomEquiv`,
`TruncatedWittVector.matrixProdAlgHomEquiv`) as the images of matrices with independent coordinates
(`TruncatedWittVector.genericMatrix`).
-/

public section

noncomputable section

open MvPolynomial

namespace TruncatedWittVector

variable (p : ℕ) [Fact p.Prime] (n : ℕ) (R : Type*) [CommSemiring R]
variable {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- An `R`-algebra map out of the polynomial ring `R[X₀, …, X_{n-1}]` is the same as the
truncated Witt vector of length `n` whose coordinates are its values on the variables. -/
def algHomEquiv : (MvPolynomial (Fin n) R →ₐ[R] A) ≃ TruncatedWittVector p n A :=
  (aevalEquiv (Fin n) R A).symm.trans (coeffEquiv p n A).symm

/-- The coordinates of the Witt vector of an algebra map are its values on the variables. -/
@[simp]
theorem coeff_algHomEquiv (f : MvPolynomial (Fin n) R →ₐ[R] A) (i : Fin n) :
    (algHomEquiv p n R f).coeff i = f (X i) :=
  (coeff_coeffEquiv_symm _ i).trans (aevalEquiv_symm_apply f i)

/-- The algebra map attached to a Witt vector sends the variable `X_i` to the `i`-th
coordinate. -/
@[simp]
theorem algHomEquiv_symm_apply_X (x : TruncatedWittVector p n A) (i : Fin n) :
    (algHomEquiv p n R).symm x (X i) = x.coeff i := by
  rw [← coeff_algHomEquiv p n R, Equiv.apply_symm_apply]

/-- The Witt vector of an algebra map is natural in the value algebra: post-composing with
`φ : A →ₐ[R] B` changes the coefficients of the Witt vector along `φ`. -/
theorem algHomEquiv_comp (φ : A →ₐ[R] B)
    (f : MvPolynomial (Fin n) R →ₐ[R] A) :
    algHomEquiv p n R (φ.comp f) = map n φ.toRingHom (algHomEquiv p n R f) := by
  ext i
  simp

section Family

variable (κ : Type*)

/-- An `R`-algebra map out of the polynomial ring on `κ × Fin n` is the same as a family of
truncated Witt vectors of length `n` indexed by `κ`: the `i`-th coordinate of the member at `c` is
the value of the map on `X (c, i)`. -/
def piAlgHomEquiv :
    (MvPolynomial (κ × Fin n) R →ₐ[R] A) ≃ (κ → TruncatedWittVector p n A) :=
  (aevalEquiv (κ × Fin n) R A).symm.trans <|
    (Equiv.curry κ (Fin n) A).trans (.piCongrRight fun _ ↦ (coeffEquiv p n A).symm)

variable {κ}

/-- The coordinates of the family of an algebra map are its values on the variables. -/
@[simp]
theorem coeff_piAlgHomEquiv (f : MvPolynomial (κ × Fin n) R →ₐ[R] A) (c : κ) (i : Fin n) :
    (piAlgHomEquiv p n R κ f c).coeff i = f (X (c, i)) :=
  (coeff_coeffEquiv_symm _ i).trans (aevalEquiv_symm_apply f (c, i))

/-- The algebra map attached to a family sends the variable `X (c, i)` to the `i`-th coordinate of
the member at `c`. -/
@[simp]
theorem piAlgHomEquiv_symm_apply_X (x : κ → TruncatedWittVector p n A) (c : κ) (i : Fin n) :
    (piAlgHomEquiv p n R κ).symm x (X (c, i)) = (x c).coeff i := by
  rw [← coeff_piAlgHomEquiv p n R, Equiv.apply_symm_apply]

variable (R : Type*) [CommRing R] [Algebra R A]

/-- The *generic family* of truncated Witt vectors indexed by `κ`: the `i`-th coordinate of its
member at `c` is the variable `X (c, i)`. -/
def generic (c : κ) : TruncatedWittVector p n (MvPolynomial (κ × Fin n) R) :=
  mk p fun i ↦ X (c, i)

/-- The coordinates of the generic family are the variables. -/
@[simp]
theorem coeff_generic (c : κ) (i : Fin n) : (generic p n R c).coeff i = X (c, i) :=
  coeff_mk _ i

/-- The family of an algebra map is the image of the generic family under this map. -/
theorem map_generic (f : MvPolynomial (κ × Fin n) R →ₐ[R] A) (c : κ) :
    map n (f : MvPolynomial (κ × Fin n) R →+* A) (generic p n R c) = piAlgHomEquiv p n R κ f c := by
  ext i
  simp

end Family

section Matrix

variable (R : Type*) [CommRing R] [Algebra R A] {κ : Type*} (l m : Type*) (c : l × m → κ)

/-- The *generic matrix* over the truncated Witt vectors `W_n` of the polynomial ring on `κ × Fin n`
attached to `c : l × m → κ`: the `k`-th Witt coordinate of its `(i, j)` entry is the variable
`X (c (i, j), k)`. -/
def genericMatrix : Matrix l m (TruncatedWittVector p n (MvPolynomial (κ × Fin n) R)) :=
  .of fun i j ↦ generic p n R (c (i, j))

variable {l m}

/-- The entries of a generic matrix are members of the generic family of truncated Witt vectors. -/
@[simp]
theorem genericMatrix_apply (i : l) (j : m) :
    genericMatrix p n R l m c i j = generic p n R (c (i, j)) :=
  (rfl)

variable (l m)

/-- An `R`-algebra map out of the polynomial ring on `(l × m) × Fin n` is the same as an `l × m`
matrix of truncated Witt vectors of length `n`: the `k`-th coordinate of its `(i, j)` entry is the
value of the map on `X ((i, j), k)`. -/
def matrixAlgHomEquiv :
    (MvPolynomial ((l × m) × Fin n) R →ₐ[R] A) ≃ Matrix l m (TruncatedWittVector p n A) :=
  (piAlgHomEquiv p n R (l × m)).trans <| (Equiv.curry _ _ _).trans Matrix.of

/-- An `R`-algebra map out of the polynomial ring on `(l × m ⊕ l' × m') × Fin n` is the same as a
pair of matrices of truncated Witt vectors of length `n`, of sizes `l × m` and `l' × m'`. -/
def matrixProdAlgHomEquiv (l' m' : Type*) :
    (MvPolynomial ((l × m ⊕ l' × m') × Fin n) R →ₐ[R] A) ≃
      Matrix l m (TruncatedWittVector p n A) × Matrix l' m' (TruncatedWittVector p n A) :=
  (piAlgHomEquiv p n R _).trans <| (Equiv.sumArrowEquivProdArrow _ _ _).trans <|
    Equiv.prodCongr ((Equiv.curry _ _ _).trans Matrix.of) ((Equiv.curry _ _ _).trans Matrix.of)

variable {l m} {l' m' : Type*}

/-- The coordinates of the matrix of an algebra map are its values on the variables. -/
@[simp]
theorem coeff_matrixAlgHomEquiv (f : MvPolynomial ((l × m) × Fin n) R →ₐ[R] A) (i : l) (j : m)
    (k : Fin n) : (matrixAlgHomEquiv p n R l m f i j).coeff k = f (X ((i, j), k)) := by
  simp [matrixAlgHomEquiv]

/-- The algebra map attached to a matrix sends the variables to the coordinates of the matrix. -/
@[simp]
theorem matrixAlgHomEquiv_symm_apply_X (M : Matrix l m (TruncatedWittVector p n A)) (i : l) (j : m)
    (k : Fin n) : (matrixAlgHomEquiv p n R l m).symm M (X ((i, j), k)) = (M i j).coeff k := by
  rw [← coeff_matrixAlgHomEquiv p n R, Equiv.apply_symm_apply]

/-- The coordinates of the first matrix of an algebra map are its values on the first variables. -/
@[simp]
theorem coeff_matrixProdAlgHomEquiv_fst (f : MvPolynomial ((l × m ⊕ l' × m') × Fin n) R →ₐ[R] A)
    (i : l) (j : m) (k : Fin n) :
    ((matrixProdAlgHomEquiv p n R l m l' m' f).1 i j).coeff k = f (X (.inl (i, j), k)) := by
  simp [matrixProdAlgHomEquiv]

/-- The coordinates of the second matrix of an algebra map are its values on the second
variables. -/
@[simp]
theorem coeff_matrixProdAlgHomEquiv_snd (f : MvPolynomial ((l × m ⊕ l' × m') × Fin n) R →ₐ[R] A)
    (i : l') (j : m') (k : Fin n) :
    ((matrixProdAlgHomEquiv p n R l m l' m' f).2 i j).coeff k = f (X (.inr (i, j), k)) := by
  simp [matrixProdAlgHomEquiv]

/-- The algebra map attached to a pair of matrices sends the first variables to the coordinates of
the first matrix. -/
@[simp]
theorem matrixProdAlgHomEquiv_symm_apply_X_inl
    (q : Matrix l m (TruncatedWittVector p n A) × Matrix l' m' (TruncatedWittVector p n A))
    (i : l) (j : m) (k : Fin n) :
    (matrixProdAlgHomEquiv p n R l m l' m').symm q (X (.inl (i, j), k)) = (q.1 i j).coeff k := by
  rw [← coeff_matrixProdAlgHomEquiv_fst p n R, Equiv.apply_symm_apply]

/-- The algebra map attached to a pair of matrices sends the second variables to the coordinates of
the second matrix. -/
@[simp]
theorem matrixProdAlgHomEquiv_symm_apply_X_inr
    (q : Matrix l m (TruncatedWittVector p n A) × Matrix l' m' (TruncatedWittVector p n A))
    (i : l') (j : m') (k : Fin n) :
    (matrixProdAlgHomEquiv p n R l m l' m').symm q (X (.inr (i, j), k)) = (q.2 i j).coeff k := by
  rw [← coeff_matrixProdAlgHomEquiv_snd p n R, Equiv.apply_symm_apply]

/-- The matrix of an algebra map is the image of the generic matrix under this map. -/
theorem genericMatrix_map (f : MvPolynomial ((l × m) × Fin n) R →ₐ[R] A) :
    (genericMatrix p n R l m id).map (map n (f : MvPolynomial ((l × m) × Fin n) R →+* A)) =
      matrixAlgHomEquiv p n R l m f := by
  ext i j k
  simp

/-- The first matrix of an algebra map is the image of the first generic matrix under this map. -/
theorem genericMatrix_inl_map (f : MvPolynomial ((l × m ⊕ l' × m') × Fin n) R →ₐ[R] A) :
    (genericMatrix p n R l m Sum.inl).map
        (map n (f : MvPolynomial ((l × m ⊕ l' × m') × Fin n) R →+* A)) =
      (matrixProdAlgHomEquiv p n R l m l' m' f).1 := by
  ext i j k
  simp

/-- The second matrix of an algebra map is the image of the second generic matrix under this
map. -/
theorem genericMatrix_inr_map (f : MvPolynomial ((l × m ⊕ l' × m') × Fin n) R →ₐ[R] A) :
    (genericMatrix p n R l' m' Sum.inr).map
        (map n (f : MvPolynomial ((l × m ⊕ l' × m') × Fin n) R →+* A)) =
      (matrixProdAlgHomEquiv p n R l m l' m' f).2 := by
  ext i j k
  simp

end Matrix

end TruncatedWittVector
