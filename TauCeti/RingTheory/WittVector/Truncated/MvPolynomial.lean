/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
variables. For `κ` a set of matrix positions this describes matrices over `W_n(A)`.
-/

public section

noncomputable section

open MvPolynomial

namespace TruncatedWittVector

variable (p : ℕ) [Fact p.Prime] (n : ℕ) (R : Type*) [CommSemiring R]
variable {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- A truncated Witt vector of length `n` is the same as the tuple of its `n` coordinates. -/
def coeffEquiv (A : Type*) [CommRing A] : (Fin n → A) ≃ TruncatedWittVector p n A where
  toFun := mk p
  invFun x i := x.coeff i
  left_inv x := _root_.funext (coeff_mk x)
  right_inv := mk_coeff

/-- The Witt vector of a tuple has the entries of the tuple as coordinates. -/
@[simp]
theorem coeff_coeffEquiv (x : Fin n → A) (i : Fin n) : (coeffEquiv p n A x).coeff i = x i :=
  coeff_mk x i

/-- The tuple of a Witt vector consists of its coordinates. -/
@[simp]
theorem coeffEquiv_symm_apply (x : TruncatedWittVector p n A) (i : Fin n) :
    (coeffEquiv p n A).symm x i = x.coeff i :=
  (rfl)

/-- An `R`-algebra map out of the polynomial ring `R[X₀, …, X_{n-1}]` is the same as the
truncated Witt vector of length `n` whose coordinates are its values on the variables. -/
def algHomEquiv : (MvPolynomial (Fin n) R →ₐ[R] A) ≃ TruncatedWittVector p n A :=
  (aevalEquiv (Fin n) R A).symm.trans (coeffEquiv p n A)

/-- The coordinates of the Witt vector of an algebra map are its values on the variables. -/
@[simp]
theorem coeff_algHomEquiv (f : MvPolynomial (Fin n) R →ₐ[R] A) (i : Fin n) :
    (algHomEquiv p n R f).coeff i = f (X i) :=
  (coeff_coeffEquiv p n _ i).trans (aevalEquiv_symm_apply f i)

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
    (Equiv.curry κ (Fin n) A).trans (.piCongrRight fun _ ↦ coeffEquiv p n A)

variable {κ}

/-- The coordinates of the family of an algebra map are its values on the variables. -/
@[simp]
theorem coeff_piAlgHomEquiv (f : MvPolynomial (κ × Fin n) R →ₐ[R] A) (c : κ) (i : Fin n) :
    (piAlgHomEquiv p n R κ f c).coeff i = f (X (c, i)) :=
  (coeff_coeffEquiv p n _ i).trans (aevalEquiv_symm_apply f (c, i))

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

end TruncatedWittVector
