/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Ideal
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic
import Mathlib.Algebra.MvPolynomial.Nilpotent
import TauCeti.Algebra.MvPolynomial.Degrees

/-!
# Polynomial automorphisms: the Jacobian and coordinates

An `R`-algebra endomorphism `φ` of `R[X_σ]` is determined by the family `(φ (X i))ᵢ` of its values
on the variables, and composition of endomorphisms is substitution of these families
(Mathlib's `MvPolynomial.aeval_unique` and `MvPolynomial.comp_aeval`). This file studies the
Jacobian of such families, and the *coordinates*, the values `α (X i)` of an automorphism `α`.

By the chain rule (`TauCeti.jacobian_aeval`), the Jacobian determinant of `φ.comp ψ` is that of
`ψ`, with `φ` applied, times that of `φ`. For an automorphism `α`, composing with `α.symm` gives
the Jacobian determinant of the identity, which is one, so the Jacobian determinant of `α` is a
unit of `R[X_σ]`; over a reduced ring it is a constant unit `C c`. Evaluating at a point, the
Jacobian matrix of `α` is invertible everywhere, in particular at the origin, where it records
the linear coefficients of the `α (X i)`. So in finitely many variables over a nontrivial ring
the linear part of every coordinate is nonzero.

A coordinate `α (X i)` is the image of the variable `X i` under a ring automorphism. Hence it is
prime over a domain, and the quotient of `R[X_σ]` by it is the polynomial ring in the remaining
variables (`AlgEquiv.quotientSpanImageEquiv`); in two variables the quotient is a polynomial ring
`R[X]` in one variable.

## Main results

* `MvPolynomial.algEquiv_ext`: two algebra isomorphisms from `R[X_σ]` to the same algebra that
  agree on every variable are equal.
* `AlgEquiv.mapCoeffs`: the extension of an algebra isomorphism between polynomial rings along a
  homomorphism of the coefficient rings, with values `map φ (α (X i))` on the variables. It is
  functorial in the isomorphism (`AlgEquiv.mapCoeffs_trans`, `AlgEquiv.mapCoeffs_mul`) and in the
  homomorphism (`AlgEquiv.mapCoeffs_mapCoeffs`).
* `AlgHom.jacobian_comp`, `AlgEquiv.jacobian_mul`: the chain rule for Jacobian determinants of
  endomorphisms and of automorphisms.
* `AlgEquiv.isUnit_jacobian`: the Jacobian determinant of an automorphism is a unit.
* `AlgEquiv.exists_jacobian_eq_C`: over a reduced ring it is a constant unit.
* `AlgEquiv.isUnit_jacobiMatrixAt`: the Jacobian matrix of an automorphism is invertible at every
  point.
* `AlgEquiv.exists_coeff_single_apply_X_ne_zero`: in finitely many variables over a nontrivial
  ring, every coordinate has a nonzero linear coefficient.
* `AlgEquiv.prime_apply_X`: over a domain, every coordinate is prime.
* `AlgEquiv.quotientSpanApplyXEquivPolynomial`: in two variables, the quotient by a coordinate
  `α (X i)` is the polynomial ring `R[X]`.

For the polynomial ring in one variable, see `AlgEquiv.exists_apply_X_eq_C_mul_X_add_C`: over a
reduced ring every automorphism of `R[X]` is `X ↦ a X + b` with `a` a unit.
-/

public section

open MvPolynomial TauCeti

namespace MvPolynomial

variable {R σ τ A : Type*} [CommSemiring R]

/-- Two algebra isomorphisms out of `R[X_σ]` that agree on every variable are equal. -/
@[ext high]
theorem algEquiv_ext [Semiring A] [Algebra R A] {α β : MvPolynomial σ R ≃ₐ[R] A}
    (h : ∀ i, α (X i) = β (X i)) : α = β :=
  AlgEquiv.coe_toAlgHom_injective (algHom_ext h)

/-- An algebra isomorphism between polynomial rings over `R` fixes the constants. -/
@[simp]
theorem algEquiv_C (α : MvPolynomial σ R ≃ₐ[R] MvPolynomial τ R) (r : R) : α (C r) = C r :=
  α.commutes r

end MvPolynomial

namespace AlgEquiv

section MapCoeffs

variable {R S σ τ : Type*} [CommSemiring R] [CommSemiring S]

/-- The defining property of `AlgEquiv.mapCoeffs`, before the two inverse maps are bundled. -/
private theorem aeval_map_apply_X_map (φ : R →+* S)
    (α : MvPolynomial σ R ≃ₐ[R] MvPolynomial τ R) (p : MvPolynomial σ R) :
    aeval (fun i ↦ map φ (α (X i))) (map φ p) = map φ (α p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [← algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- **Extension of the coefficients.** An algebra isomorphism `α` between polynomial rings over `R`
extends along a ring homomorphism `φ : R →+* S` to the polynomial rings over `S`: the values on the
variables are those of `α`, with `φ` applied to the coefficients. -/
noncomputable def mapCoeffs (α : MvPolynomial σ R ≃ₐ[R] MvPolynomial τ R) (φ : R →+* S) :
    MvPolynomial σ S ≃ₐ[S] MvPolynomial τ S :=
  AlgEquiv.ofAlgHom (aeval fun i ↦ map φ (α (X i))) (aeval fun i ↦ map φ (α.symm (X i)))
    (algHom_ext fun i ↦ by simp [aeval_map_apply_X_map])
    (algHom_ext fun i ↦ by simp [aeval_map_apply_X_map])

variable (α : MvPolynomial σ R ≃ₐ[R] MvPolynomial τ R) (φ : R →+* S)

/-- The extension of `α` along `φ` commutes with the application of `φ` to the coefficients. -/
@[simp]
theorem mapCoeffs_map (p : MvPolynomial σ R) : α.mapCoeffs φ (map φ p) = map φ (α p) :=
  aeval_map_apply_X_map φ α p

/-- The extension of `α` along `φ` sends the variable `X i` to `α (X i)`, with `φ` applied to the
coefficients. -/
@[simp]
theorem mapCoeffs_X (i : σ) : α.mapCoeffs φ (X i) = map φ (α (X i)) := by
  rw [← map_X φ i, mapCoeffs_map]

/-- The inverse of the extension of `α` along `φ` is the extension of the inverse. -/
@[simp]
theorem mapCoeffs_symm : (α.mapCoeffs φ).symm = α.symm.mapCoeffs φ :=
  algEquiv_ext fun i ↦ by
    rw [AlgEquiv.symm_apply_eq, mapCoeffs_X, mapCoeffs_map, AlgEquiv.apply_symm_apply, map_X]

/-- The extension of the identity is the identity. -/
@[simp]
theorem mapCoeffs_refl :
    (AlgEquiv.refl : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R).mapCoeffs φ = AlgEquiv.refl :=
  algEquiv_ext fun i ↦ by simp

/-- The extension of a composition is the composition of the extensions. -/
@[simp]
theorem mapCoeffs_trans {υ : Type*} (β : MvPolynomial τ R ≃ₐ[R] MvPolynomial υ R) :
    (α.trans β).mapCoeffs φ = (α.mapCoeffs φ).trans (β.mapCoeffs φ) :=
  algEquiv_ext fun i ↦ by simp

/-- Extension along the identity of the coefficient ring does nothing. -/
@[simp]
theorem mapCoeffs_id : α.mapCoeffs (RingHom.id R) = α :=
  algEquiv_ext fun i ↦ by simp [MvPolynomial.map_id]

/-- Extending along `φ` and then along `ψ` is extending along `ψ.comp φ`. -/
@[simp]
theorem mapCoeffs_mapCoeffs {T : Type*} [CommSemiring T] (ψ : S →+* T) :
    (α.mapCoeffs φ).mapCoeffs ψ = α.mapCoeffs (ψ.comp φ) :=
  algEquiv_ext fun i ↦ by simp [map_map]

/-- The extension of the identity automorphism is the identity. -/
@[simp]
theorem mapCoeffs_one : (1 : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R).mapCoeffs φ = 1 :=
  algEquiv_ext fun i ↦ by simp

/-- The extension of a product of automorphisms is the product of the extensions. -/
@[simp]
theorem mapCoeffs_mul (α β : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R) :
    (α * β).mapCoeffs φ = α.mapCoeffs φ * β.mapCoeffs φ :=
  algEquiv_ext fun i ↦ by simp

/-- The extension of the inverse automorphism is the inverse of the extension. -/
@[simp]
theorem mapCoeffs_inv (α : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R) :
    α⁻¹.mapCoeffs φ = (α.mapCoeffs φ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← mapCoeffs_mul, inv_mul_cancel, mapCoeffs_one])

/-- Extending an algebra isomorphism along an injective homomorphism of the coefficients preserves
the total degrees of the values on the variables. -/
theorem totalDegree_mapCoeffs_X {φ : R →+* S} (hφ : Function.Injective φ) (i : σ) :
    (α.mapCoeffs φ (X i)).totalDegree = (α (X i)).totalDegree := by
  rw [mapCoeffs_X, totalDegree_map_of_injective _ hφ]

end MapCoeffs

end AlgEquiv

variable {R σ : Type*} [CommRing R]

namespace AlgHom

/-- **The chain rule for endomorphisms.** The Jacobian determinant of the family
`((φ.comp ψ) (X i))ᵢ` is the Jacobian determinant of `ψ`, with `φ` applied, times that of `φ`. -/
theorem jacobian_comp [Fintype σ] [DecidableEq σ] (φ ψ : MvPolynomial σ R →ₐ[R] MvPolynomial σ R) :
    jacobian (fun i ↦ (φ.comp ψ) (X i)) =
      φ (jacobian fun i ↦ ψ (X i)) * jacobian fun i ↦ φ (X i) := by
  have hφ : ∀ p, φ p = aeval (fun i ↦ φ (X i)) p := fun p ↦ DFunLike.congr_fun (aeval_unique φ) p
  simp only [AlgHom.comp_apply]
  rw [show (fun i ↦ φ (ψ (X i))) = fun i ↦ aeval (fun i ↦ φ (X i)) (ψ (X i)) from
    funext fun i ↦ hφ _, hφ (jacobian _)]
  exact jacobian_aeval _ _

end AlgHom

namespace AlgEquiv

section Jacobian

variable [Fintype σ] [DecidableEq σ] (α : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R)

/-- **The chain rule for automorphisms.** The Jacobian determinant of `α * β` is that of `β`, with
`α` applied, times that of `α`. -/
theorem jacobian_mul (α β : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R) :
    jacobian (fun i ↦ (α * β) (X i)) =
      α (jacobian fun i ↦ β (X i)) * jacobian fun i ↦ α (X i) := by
  simpa using AlgHom.jacobian_comp (α : MvPolynomial σ R →ₐ[R] MvPolynomial σ R)
    (β : MvPolynomial σ R →ₐ[R] MvPolynomial σ R)

/-- The Jacobian determinant of an automorphism of `R[X_σ]` is a unit. -/
theorem isUnit_jacobian : IsUnit (jacobian fun i ↦ α (X i)) := by
  have h := AlgHom.jacobian_comp (α : MvPolynomial σ R →ₐ[R] MvPolynomial σ R)
    (α.symm : MvPolynomial σ R →ₐ[R] MvPolynomial σ R)
  simp only [AlgEquiv.comp_symm, AlgHom.id_apply, jacobian_X] at h
  exact IsUnit.of_mul_eq_one_right _ h.symm

/-- Over a reduced ring, the Jacobian determinant of an automorphism of `R[X_σ]` is a constant
unit. Reducedness is needed: over `R = ℚ[ε]/(ε²)`, the automorphism `X ↦ X + ε X²` of `R[X]`, with
inverse `X ↦ X - ε X²`, has Jacobian determinant `1 + 2 ε X`. -/
theorem exists_jacobian_eq_C [IsReduced R] :
    ∃ c : Rˣ, (jacobian fun i ↦ α (X i)) = C (c : R) := by
  obtain ⟨r, ⟨c, rfl⟩, h⟩ := isUnit_iff_eq_C_of_isReduced.1 α.isUnit_jacobian
  exact ⟨c, h⟩

/-- The Jacobian matrix of an automorphism of `R[X_σ]` is invertible at every point. -/
theorem isUnit_jacobiMatrixAt (v : σ → R) : IsUnit (jacobiMatrixAt (fun i ↦ α (X i)) v) := by
  rw [Matrix.isUnit_iff_isUnit_det, ← eval_jacobian]
  exact α.isUnit_jacobian.map (eval v)

omit [Fintype σ] [DecidableEq σ] in
/-- **The linear part of a coordinate is nonzero.** Every value `α (X i)` of an automorphism `α`
of `R[X_σ]`, in finitely many variables over a nontrivial ring, has a nonzero coefficient on some
variable `X j`. -/
theorem exists_coeff_single_apply_X_ne_zero [Finite σ] [Nontrivial R] (i : σ) :
    ∃ j, (α (X i)).coeff (Finsupp.single j 1) ≠ 0 := by
  classical
  have := Fintype.ofFinite σ
  by_contra! h
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 (α.isUnit_jacobiMatrixAt 0)
  rw [jacobiMatrixAt_zero, Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ by simp [h]] at hdet
  exact not_isUnit_zero hdet

end Jacobian

section Coordinate

variable (α : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R)

/-- Over a domain, every coordinate `α (X i)` of an automorphism of `R[X_σ]` is prime, in
particular irreducible. -/
theorem prime_apply_X [IsDomain R] (i : σ) : Prime (α (X i)) :=
  (MulEquiv.prime_iff α).2 prime_X

/-- **The quotient by a coordinate of the plane.** For an automorphism `α` of `R[x, y]`, the
quotient of `R[x, y]` by a coordinate `α (X i)` is a polynomial ring `R[X]` in one variable. This
is `AlgEquiv.quotientSpanImageEquiv` for `s = {i}`. -/
noncomputable def quotientSpanApplyXEquivPolynomial (α : MvPolynomial (Fin 2) R ≃ₐ[R]
    MvPolynomial (Fin 2) R) (i : Fin 2) :
    (MvPolynomial (Fin 2) R ⧸ Ideal.span {α (X i)}) ≃ₐ[R] Polynomial R :=
  letI : Unique {j : Fin 2 // j ∉ ({i} : Set (Fin 2))} :=
    ((Equiv.subtypeEquivRight fun _ ↦ Set.mem_singleton_iff.not).trans
      (finSuccAboveEquiv i).symm).unique
  (Ideal.quotientEquivAlgOfEq R (by rw [Set.image_singleton])).trans <|
    (α.quotientSpanImageEquiv {i}).trans (uniqueAlgEquiv R _)

/-- On a representative polynomial, `quotientSpanApplyXEquivPolynomial i` applies `α.symm`, then
sends `X i` to `0` and the other variable to `X`. -/
theorem quotientSpanApplyXEquivPolynomial_mk
    (α : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R) (i : Fin 2)
    (p : MvPolynomial (Fin 2) R) :
    α.quotientSpanApplyXEquivPolynomial i (Ideal.Quotient.mk _ p) =
      aeval (fun k ↦ if k = i then 0 else Polynomial.X) (α.symm p) := by
  obtain ⟨q, rfl⟩ := α.surjective p
  rw [α.symm_apply_apply]
  refine DFunLike.congr_fun (algHom_ext (f := (α.quotientSpanApplyXEquivPolynomial i).toAlgHom.comp
    ((Ideal.Quotient.mkₐ R _).comp α.toAlgHom)) fun k ↦ ?_) q
  by_cases hk : k = i
  · subst hk
    simp [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]
  · simp [quotientSpanApplyXEquivPolynomial, Set.mem_singleton_iff.not.2 hk, hk]

/-- The isomorphism `quotientSpanApplyXEquivPolynomial` sends the class of the other coordinate
`α (X j)`, `j ≠ i`, to the variable `X`. -/
@[simp]
theorem quotientSpanApplyXEquivPolynomial_mk_apply_X
    (α : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R) {i j : Fin 2} (hj : j ≠ i) :
    α.quotientSpanApplyXEquivPolynomial i (Ideal.Quotient.mk _ (α (X j))) = Polynomial.X := by
  simp [quotientSpanApplyXEquivPolynomial_mk, hj]

/-- The inverse of `quotientSpanApplyXEquivPolynomial i` sends the variable `X` to the class of
the other coordinate `α (X i.rev)`. -/
@[simp]
theorem quotientSpanApplyXEquivPolynomial_symm_X
    (α : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R) (i : Fin 2) :
    (α.quotientSpanApplyXEquivPolynomial i).symm Polynomial.X =
      Ideal.Quotient.mk _ (α (X i.rev)) := by
  rw [AlgEquiv.symm_apply_eq, quotientSpanApplyXEquivPolynomial_mk_apply_X]
  fin_cases i <;> decide

end Coordinate

end AlgEquiv
