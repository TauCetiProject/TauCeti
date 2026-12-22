/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Scalar.Basic
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Evaluation
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Action

/-!
# Compression of the cyclotomic resolution scalar

The regular scalar for cyclotomic induction has coefficients in a fixed-content corner.
Its coefficientwise lift to the full strand-count algebra is
`C (contentIdempotent ν) * (X ^ Λ c * resolutionParameterPolynomial P ν.degree c)`.
After imposing the cyclotomic relations, its coefficients are the images of these
coefficients under the quotient map.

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

namespace TauCeti.KLR.BlockCyclotomicModule

open Polynomial QuiverHeckeAlgebra
open CyclotomicQuiverHeckeAlgebra
  (isIdempotentElem_mkAlgHom_contentIdempotent isMulCentral_mkAlgHom_contentIdempotent)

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

/-- Compression of the strand-count resolution scalar is the coefficientwise opposite
of the regular content-corner resolution polynomial. -/
theorem map_resolutionPolynomialScalar (β : I →₀ ℕ) (c : I) :
    (resolutionPolynomialScalar P Λ β.degree
      (X ^ Λ c * resolutionParameterPolynomial P β.degree c)).map
        (((isIdempotentElem_mkAlgHom_contentIdempotent β).compressAlgHom k
          (isMulCentral_mkAlgHom_contentIdempotent β)).toRingHom.op) =
      Polynomial.opRingEquiv _
        (MulOpposite.op (CyclotomicQuiverHeckeAlgebra.contentResolutionPolynomial P β Λ c)) := by
  ext d
  simp only [coeff_map, coeff_resolutionPolynomialScalar, RingHom.op_apply_apply,
    MulOpposite.unop_op, coeff_opRingEquiv]
  apply congrArg MulOpposite.op
  apply Subtype.ext
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [IsIdempotentElem.val_compressAlgHom,
    CyclotomicQuiverHeckeAlgebra.val_coeff_contentResolutionPolynomial,
    coeff_C_mul, map_mul]

end TauCeti.KLR.BlockCyclotomicModule
