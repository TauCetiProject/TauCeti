/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Node.NormalForm

/-!
# The quotients of the nodal algebra by its coordinates

Setting one coordinate of `R[x, y] ⧸ (xy - a)` equal to zero kills `a` and leaves the other
coordinate free: the quotient is the polynomial ring `(R ⧸ a)[X]`. For `a = 0` this is the
restriction to a branch of the split node, `TauCeti.NodeAlgebra.branchRestriction`. The quotient by
both coordinates is `R ⧸ a`, see `TauCeti.NodeAlgebra.jacobianQuotientEquiv`.

## Main definitions

* `TauCeti.NodeAlgebra.quotientCoordEquiv a i`: the isomorphism from the quotient by the coordinate
  `i` to `(R ⧸ a)[X]`, sending the other coordinate to `X`.

## Main results

* `TauCeti.NodeAlgebra.coord_dvd_of_dvd_coord_one_sub_mul`: each coordinate is a nonzerodivisor
  modulo the other one.
* `TauCeti.NodeAlgebra.quotientCoordEquiv_zero_mk_Z`,
  `TauCeti.NodeAlgebra.quotientCoordEquiv_one_mk_Z`: the values on the normal-form basis.
-/

public section

noncomputable section

open Polynomial

namespace TauCeti.NodeAlgebra

variable {R : Type*} [CommRing R] (a : R) (i : Fin 2)

/-- Set the coordinate `i` equal to zero. -/
private def evalCoordZero : NodeAlgebra R a →ₐ[R] (R ⧸ Ideal.span {a})[X] :=
  lift a (if i = 0 then 0 else X) (if i = 0 then X else 0) (by
    have h : algebraMap R (R ⧸ Ideal.span {a})[X] a = 0 := by
      simp [IsScalarTower.algebraMap_apply R (R ⧸ Ideal.span {a}) (R ⧸ Ideal.span {a})[X]]
    split_ifs <;> simp [h])

private theorem evalCoordZero_coord_self : evalCoordZero a i (coord a i) = 0 := by
  fin_cases i <;> simp [evalCoordZero]

private theorem evalCoordZero_coord_one_sub : evalCoordZero a i (coord a (1 - i)) = X := by
  fin_cases i <;> simp [evalCoordZero]

/-- The coefficients modulo `a` act on the quotient by a coordinate. -/
private def coeffToQuotient : R ⧸ Ideal.span {a} →ₐ[R] NodeAlgebra R a ⧸ Ideal.span {coord a i} :=
  Ideal.Quotient.liftₐ _ (Algebra.ofId R _) fun r hr ↦ by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hr
    rw [Algebra.ofId_apply, ← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq_zero_iff_mem, map_mul,
      ← coord_mul_coord_one_sub a i]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))

/-- `evalCoordZero` on the quotient by the coordinate. -/
private def quotientEval :
    (NodeAlgebra R a ⧸ Ideal.span {coord a i}) →ₐ[R] (R ⧸ Ideal.span {a})[X] :=
  Ideal.Quotient.liftₐ _ (evalCoordZero a i) fun x hx ↦ by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [map_mul, evalCoordZero_coord_self, mul_zero]

private theorem quotientEval_mk (x : NodeAlgebra R a) :
    quotientEval a i (Ideal.Quotient.mk _ x) = evalCoordZero a i x :=
  (Ideal.Quotient.liftₐ_apply _ _ _ _).trans (Ideal.Quotient.lift_mk _ _ _)

/-- The quotient of `R[x, y] ⧸ (xy - a)` by one of its coordinates is the polynomial ring over
`R ⧸ a` in the other coordinate. -/
def quotientCoordEquiv :
    (NodeAlgebra R a ⧸ Ideal.span {coord a i}) ≃ₐ[R] (R ⧸ Ideal.span {a})[X] :=
  AlgEquiv.ofAlgHom (quotientEval a i)
    (aevalTower (coeffToQuotient a i) (Ideal.Quotient.mk _ (coord a (1 - i))))
    (Polynomial.algHom_ext' (Ideal.Quotient.algHom_ext _ (Subsingleton.elim _ _))
      (by simp [quotientEval_mk, evalCoordZero_coord_one_sub]))
    (Ideal.Quotient.algHom_ext _ (by
      fin_cases i <;> ext <;> simp [quotientEval_mk, evalCoordZero]))

/-- The coordinate which is not set to zero becomes the variable. -/
@[simp]
theorem quotientCoordEquiv_mk_coord_one_sub :
    quotientCoordEquiv a i (Ideal.Quotient.mk _ (coord a (1 - i))) = X := by
  rw [quotientCoordEquiv, AlgEquiv.ofAlgHom_apply, quotientEval_mk, evalCoordZero_coord_one_sub]

/-- Modulo `x`, the coordinate `y` becomes the variable. -/
@[simp]
theorem quotientCoordEquiv_zero_mk_coord_one :
    quotientCoordEquiv a 0 (Ideal.Quotient.mk _ (coord a 1)) = X := by
  simpa using quotientCoordEquiv_mk_coord_one_sub a 0

/-- Modulo `y`, the coordinate `x` becomes the variable. -/
@[simp]
theorem quotientCoordEquiv_one_mk_coord_zero :
    quotientCoordEquiv a 1 (Ideal.Quotient.mk _ (coord a 0)) = X := by
  simpa using quotientCoordEquiv_mk_coord_one_sub a 1

@[simp]
theorem quotientCoordEquiv_symm_X :
    (quotientCoordEquiv a i).symm X = Ideal.Quotient.mk _ (coord a (1 - i)) := by
  rw [AlgEquiv.symm_apply_eq, quotientCoordEquiv_mk_coord_one_sub]

/-- A constant polynomial corresponds to the class of a constant. -/
@[simp]
theorem quotientCoordEquiv_symm_C_mk (r : R) :
    (quotientCoordEquiv a i).symm (C (Ideal.Quotient.mk _ r)) =
      Ideal.Quotient.mk _ (algebraMap R (NodeAlgebra R a) r) := by
  simpa only [Polynomial.algebraMap_apply, Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.mk_algebraMap] using (quotientCoordEquiv a i).symm.commutes r

variable {a i} in
/-- Each coordinate of the nodal algebra is a nonzerodivisor modulo the other one: modulo the
coordinate `i`, the other coordinate is the variable of the polynomial ring `(R ⧸ a)[X]`. -/
theorem coord_dvd_of_dvd_coord_one_sub_mul {c : NodeAlgebra R a}
    (h : coord a i ∣ coord a (1 - i) * c) : coord a i ∣ c := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem,
    ← EmbeddingLike.map_eq_zero_iff (f := quotientCoordEquiv a i)] at h ⊢
  rwa [map_mul, map_mul, quotientCoordEquiv_mk_coord_one_sub,
    isRegular_X.left.mul_left_eq_zero_iff] at h

/-- Modulo `x`, the basis element of weight `n` is `Xⁿ` for `n ≥ 0`, and vanishes for `n < 0`. -/
@[simp]
theorem quotientCoordEquiv_zero_mk_Z (n : ℤ) :
    quotientCoordEquiv a 0 (Ideal.Quotient.mk _ (Z a n)) = if n < 0 then 0 else X ^ n.natAbs := by
  have h0 : quotientCoordEquiv a 0 (Ideal.Quotient.mk _ (coord a 0)) = 0 := by simp
  rw [Z_def]
  split_ifs with h
  · rw [map_pow, map_pow, h0, zero_pow (Int.natAbs_ne_zero.mpr h.ne)]
  · rw [map_pow, map_pow, quotientCoordEquiv_zero_mk_coord_one]

/-- Modulo `y`, the basis element of weight `n` is `X⁻ⁿ` for `n ≤ 0`, and vanishes for `n > 0`. -/
@[simp]
theorem quotientCoordEquiv_one_mk_Z (n : ℤ) :
    quotientCoordEquiv a 1 (Ideal.Quotient.mk _ (Z a n)) = if 0 < n then 0 else X ^ n.natAbs := by
  have h1 : quotientCoordEquiv a 1 (Ideal.Quotient.mk _ (coord a 1)) = 0 := by simp
  obtain h | rfl | h := lt_trichotomy n 0
  · rw [Z_of_neg a h, map_pow, map_pow, quotientCoordEquiv_one_mk_coord_zero,
      ite_eq_right h.not_gt]
  · simp
  · rw [Z_of_nonneg a h.le, map_pow, map_pow, h1, zero_pow (Int.natAbs_ne_zero.mpr h.ne'),
      ite_eq_left h]

end TauCeti.NodeAlgebra
