/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Opposites
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Evaluation
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Polynomial

/-!
# Polynomial scalars for the composite of cyclotomic resolution maps

The composite of the cyclotomic induction differential with its reverse map is already
computed by right multiplication on representatives. Here this calculation is expressed in
the polynomial module structure on the partial cyclotomic quotient `K₁`. Coefficients pass
to the smaller cyclotomic algebra and then to its opposite, since they act on the right.

On the first-colour summand `c`, the kernel of the differential is annihilated by the
polynomial scalar coming from `T ^ Λ(c) * resolutionParameterPolynomial P n c`.
This identifies the scalar whose injectivity must be established to prove injectivity of
the differential. No injectivity, projectivity, or basis theorem is assumed here.
All statements hold over arbitrary commutative coefficient rings and for all parameters.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.3, Theorem 4.15 and Remark 4.20(i).
-/

public section

noncomputable section

namespace TauCeti.KLR.BlockCyclotomicModule

open Polynomial QuiverHeckeAlgebra MulOpposite

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) (n : ℕ)

/-- Pass each coefficient of a resolution polynomial to the opposite smaller cyclotomic
algebra. This is a linear map; multiplication of coefficients reverses order. -/
def resolutionPolynomialScalar :
    Polynomial (QuiverHeckeAlgebra P n) →ₗ[k]
      Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ :=
  { toFun := fun p => Polynomial.opRingEquiv _
      (op (Polynomial.mapAlgHom
        (CyclotomicQuiverHeckeAlgebra.mkAlgHom (P := P) (n := n) (Λ := Λ)) p))
    map_add' := by intros; simp
    map_smul' := by intros; ext; simp }

/-- A monomial scalar has the same exponent and its coefficient is the opposite cyclotomic
class of the original coefficient. -/
@[simp]
theorem resolutionPolynomialScalar_monomial (d : ℕ) (z : QuiverHeckeAlgebra P n) :
    resolutionPolynomialScalar P Λ n (monomial d z) =
      monomial d (op (CyclotomicQuiverHeckeAlgebra.mkAlgHom z)) := by
  simp [resolutionPolynomialScalar]

/-- The coefficients characterize the polynomial scalar without unfolding its construction. -/
@[simp]
theorem coeff_resolutionPolynomialScalar (p : Polynomial (QuiverHeckeAlgebra P n)) (d : ℕ) :
    (resolutionPolynomialScalar P Λ n p).coeff d =
      op (CyclotomicQuiverHeckeAlgebra.mkAlgHom (p.coeff d)) := by
  simp [resolutionPolynomialScalar]

/-- A constant scalar is the opposite cyclotomic class of its coefficient. -/
@[simp]
theorem resolutionPolynomialScalar_C (z : QuiverHeckeAlgebra P n) :
    resolutionPolynomialScalar P Λ n (C z) =
      C (op (CyclotomicQuiverHeckeAlgebra.mkAlgHom z)) := by
  simp [resolutionPolynomialScalar]

/-- The polynomial variable is preserved by coefficient transport. -/
@[simp]
theorem resolutionPolynomialScalar_X : resolutionPolynomialScalar P Λ n X = X := by
  simp [resolutionPolynomialScalar]

/-- Powers of the polynomial variable are preserved by coefficient transport. -/
@[simp]
theorem resolutionPolynomialScalar_X_pow (d : ℕ) :
    resolutionPolynomialScalar P Λ n (X ^ d) = X ^ d := by
  simp [resolutionPolynomialScalar, op_pow]

/-- Products of resolution polynomials become products of scalars in reverse order. -/
@[simp]
theorem resolutionPolynomialScalar_mul (p q : Polynomial (QuiverHeckeAlgebra P n)) :
    resolutionPolynomialScalar P Λ n (p * q) =
      resolutionPolynomialScalar P Λ n q * resolutionPolynomialScalar P Λ n p := by
  simp [resolutionPolynomialScalar, op_mul]

/-- The unit polynomial gives the unit scalar. -/
@[simp]
theorem resolutionPolynomialScalar_one : resolutionPolynomialScalar P Λ n 1 = 1 := by
  simp [resolutionPolynomialScalar]

/-- A central resolution polynomial gives a central scalar after imposing the cyclotomic
relations and passing to the opposite coefficient algebra. -/
theorem resolutionPolynomialScalar_mem_center (p : Polynomial (QuiverHeckeAlgebra P n))
    (hp : p ∈ Subalgebra.center k (Polynomial (QuiverHeckeAlgebra P n))) :
    resolutionPolynomialScalar P Λ n p ∈
      Subalgebra.center k (Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ) := by
  apply (Polynomial.mem_center_iff _).mpr
  intro d
  rw [coeff_resolutionPolynomialScalar]
  exact MulOpposite.op_mem_center_iff.mpr
    (Subalgebra.map_center_le_center CyclotomicQuiverHeckeAlgebra.mkAlgHom_surjective
      (Subalgebra.mem_map.mpr ⟨p.coeff d, (Polynomial.mem_center_iff _).mp hp d, rfl⟩))

/-- The actual polynomial scalar action on `K₁` agrees with right multiplication by the
resolution polynomial evaluated at the first dot. -/
@[simp]
theorem polynomialRightAction_resolutionPolynomialScalar
    (p : Polynomial (QuiverHeckeAlgebra P n)) :
    polynomialRightAction P Λ 1 n (n + 1) (by omega) (b := 0) (by omega)
        (.inr (by omega)) (resolutionPolynomialScalar P Λ n p) =
      resolutionPolynomialRight P Λ n p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial d z =>
    rw [resolutionPolynomialScalar_monomial, polynomialRightAction_monomial,
      ← resolutionPolynomialRight_C, ← resolutionPolynomialRight_X]
    have hpow : resolutionPolynomialRight P Λ n (X ^ d) =
        resolutionPolynomialRight P Λ n X ^ d := by
      induction d with
      | zero => simp
      | succ d ih => rw [pow_succ, resolutionPolynomialRight_mul, ih, pow_succ']
    rw [← hpow, ← resolutionPolynomialRight_mul, X_pow_mul, C_mul_X_pow_eq_monomial]

/-- On the whole first-colour summand, the composite of the resolution maps is multiplication
by its polynomial scalar in the opposite smaller cyclotomic algebra. -/
theorem resolutionIntertwinerMap_resolutionDifferential_disjointBlockRight
    (c : I) (v : BlockCyclotomicModule P Λ 1 n (n + 1) (by omega)) :
    resolutionIntertwinerMap P Λ n (resolutionDifferential P Λ n
        (disjointBlockRight P Λ 1 n (n + 1) (by omega) (b := 0) (l := 1)
          (by omega) (.inr (by omega)) (e (fun _ => c)) v)) =
      polynomialRightAction P Λ 1 n (n + 1) (by omega) (b := 0) (by omega)
        (.inr (by omega))
        (resolutionPolynomialScalar P Λ n (X ^ Λ c * resolutionParameterPolynomial P n c))
        (disjointBlockRight P Λ 1 n (n + 1) (by omega) (b := 0) (l := 1)
          (by omega) (.inr (by omega)) (e (fun _ => c)) v) := by
  obtain ⟨x, rfl⟩ := mk_surjective P Λ 1 n (n + 1) (by omega) v
  rw [polynomialRightAction_resolutionPolynomialScalar, disjointBlockRight_mk]
  exact resolutionIntertwinerMap_resolutionDifferential_mk_mul_firstColor P Λ n x c

/-- The polynomial scalar of the resolution annihilates every kernel element supported on
its first-colour summand. This is an annihilation result, with no regularity assumption on
the polynomial action. -/
theorem resolutionPolynomialScalar_smul_eq_zero_of_resolutionDifferential_eq_zero
    (c : I) (v : BlockCyclotomicModule P Λ 1 n (n + 1) (by omega))
    (hc : disjointBlockRight P Λ 1 n (n + 1) (by omega) (b := 0) (l := 1)
      (by omega) (.inr (by omega)) (e (fun _ => c)) v = v)
    (hv : resolutionDifferential P Λ n v = 0) :
    letI := polynomialModule P Λ 1 n (n + 1) (by omega) (b := 0) (by omega) (.inr (by omega))
    resolutionPolynomialScalar P Λ n (X ^ Λ c * resolutionParameterPolynomial P n c) • v = 0 := by
  rw [polynomialModule_smul]
  have h := resolutionIntertwinerMap_resolutionDifferential_disjointBlockRight P Λ n c v
  rw [hc, hv, map_zero] at h
  exact h.symm

end TauCeti.KLR.BlockCyclotomicModule
