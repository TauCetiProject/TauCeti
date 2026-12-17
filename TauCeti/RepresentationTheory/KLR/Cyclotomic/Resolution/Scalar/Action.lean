/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Scalar.Basic
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Evaluation

/-!
# Compression of the cyclotomic resolution scalar

The regular scalar for cyclotomic induction has coefficients in a fixed-content corner.
Its coefficients, viewed in the full strand-count algebra, are those of the parameter
polynomial multiplied by the content idempotent. This remains true after imposing the
cyclotomic relations.

The lifted polynomial acts on the partial cyclotomic module as the composite of the
resolution differential and its reverse map on the selected content and first-colour
summand. Thus compression identifies the regular corner scalar with the scalar occurring
in the resolution calculation; no faithfulness or projectivity is assumed here.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.3, Theorem 4.15 and Remark 4.20(i).
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open Polynomial

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k)

/-- Inclusion of each coefficient of the corner scalar into the strand-count algebra
agrees with cutting the full scalar by the content idempotent. -/
@[simp]
theorem val_coeff_contentResolutionPolynomial (ν : I →₀ ℕ) (Λ : I → ℕ) (c : I) (d : ℕ) :
    ((contentResolutionPolynomial P ν Λ c).coeff d).val =
      (C (contentIdempotent ν) *
        (X ^ Λ c * resolutionParameterPolynomial P ν.degree c)).coeff d := by
  rw [contentResolutionPolynomial_def, X_pow_mul, coeff_mul_X_pow']
  rw [coeff_C_mul, X_pow_mul, coeff_mul_X_pow']
  split_ifs <;> simp [coeff_map, IsIdempotentElem.val_compressAlgHom]

end TauCeti.KLR.QuiverHeckeAlgebra

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open Polynomial QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k)

/-- The cyclotomic corner scalar has the same coefficientwise lift, followed by the
cyclotomic quotient map. In particular its lift uses the same content cut as the resolution. -/
@[simp]
theorem val_coeff_contentResolutionPolynomial (ν : I →₀ ℕ) (Λ : I → ℕ) (c : I) (d : ℕ) :
    ((contentResolutionPolynomial P ν Λ c).coeff d).val =
      mkAlgHom (Λ := Λ)
        ((C (contentIdempotent ν) *
          (X ^ Λ c * resolutionParameterPolynomial P ν.degree c)).coeff d) := by
  rw [contentResolutionPolynomial_def, coeff_map]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [val_contentMkAlgHom_apply,
    QuiverHeckeAlgebra.val_coeff_contentResolutionPolynomial]

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

namespace TauCeti.KLR.BlockCyclotomicModule

open Polynomial QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ)

/-- The coefficientwise lift of the fixed-content scalar acts by the resolution composite
on the first-colour summand, projecting the remaining strands onto content `ν`. -/
theorem resolutionIntertwinerMap_resolutionDifferential_mk_mul_firstColor_mul_content
    (ν : I →₀ ℕ) (c : I) (x : QuiverHeckeAlgebra P (ν.degree + 1)) :
    resolutionIntertwinerMap P Λ ν.degree
        (resolutionDifferential P Λ ν.degree
          (mk P Λ 1 ν.degree (ν.degree + 1) (by omega)
            (x * blockMap P 0 1 (ν.degree + 1) (by omega) (e (fun _ => c)) *
              blockMap P 1 ν.degree (ν.degree + 1) (by omega) (contentIdempotent ν)))) =
      resolutionPolynomialRight P Λ ν.degree
        (C (contentIdempotent ν) *
          (X ^ Λ c * resolutionParameterPolynomial P ν.degree c))
        (mk P Λ 1 ν.degree (ν.degree + 1) (by omega)
          (x * blockMap P 0 1 (ν.degree + 1) (by omega) (e (fun _ => c)))) := by
  have hc := commute_blockMap (P := P) (a := 0) (n := 1)
    (b := 1) (n' := ν.degree) (m := ν.degree + 1)
    (by omega) (by omega) (by omega) (e (fun _ => c)) (contentIdempotent ν)
  rw [resolutionPolynomialRight_mul, mul_apply_eq_comp, resolutionPolynomialRight_C,
    rightAction_mkAlgHom_mk]
  simpa only [mul_assoc, hc.eq] using
    resolutionIntertwinerMap_resolutionDifferential_mk_mul_firstColor P Λ ν.degree
      (x * blockMap P 1 ν.degree (ν.degree + 1) (by omega) (contentIdempotent ν)) c

end TauCeti.KLR.BlockCyclotomicModule
