/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.ResolutionIntertwiner.Scalars
public import TauCeti.RepresentationTheory.KLR.Parameters.Content
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Basic

/-!
# Regular central scalars for cyclotomic induction

On a fixed content `ν`, the polynomial `T ^ Λ(c) ∏ Q(c,iᵣ)(T,yᵣ)`, omitting strands of
colour `c`, has a leading unit independent of the sequence. Assemble this polynomial in
`R(ν)[T]` and pass it to `R^Λ(ν)[T]`. Both polynomials have central coefficients and become
monic on multiplying by the inverse leading unit. In particular they are nonzerodivisors,
even over a coefficient ring with zero divisors or when the cyclotomic quotient is zero.

These are the scalars appearing in the composite of the maps presenting cyclotomic
induction. Their regularity is the scalar input to injectivity of that presentation's
differential; this file does not assert injectivity of the differential itself.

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

omit [Fintype I] in
private theorem coeff_parameterProduct_of_content (ν : I →₀ ℕ) (c : I)
    (i : Fin ν.degree → I) (hi : content i = ν) (m : ℕ)
    (hm : ν.sum (fun j a => a * edgeDegree A c j) ≤ m) :
    (∏ r : Fin ν.degree, if i r = c then 1 else
      MvPolynomial.eval₂ (C.comp MvPolynomial.C) ![X, C (MvPolynomial.X r)]
        (P.Q c (i r))).coeff m =
      if m = ν.sum (fun j a => a * edgeDegree A c j) then
        MvPolynomial.C (P.parameterProductLeadingUnit ν c : k) else 0 := by
  classical
  nontriviality k
  let s : Seq ν := Seq.ofCounts i (fun j => by
    simpa only [content_apply] using congrArg (fun v : I →₀ ℕ => v j) hi)
  have heq : (∏ r : Fin ν.degree, if i r = c then 1 else
      MvPolynomial.eval₂ (C.comp MvPolynomial.C) ![X, C (MvPolynomial.X r)] (P.Q c (i r))) =
      ∏ r ∈ Finset.univ.filter (fun r => c ≠ s r),
        MvPolynomial.eval₂ (C.comp MvPolynomial.C) ![X, C (MvPolynomial.X r)]
          (P.Q c (s r)) := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
    simp only [s, Seq.ofCounts_apply, ne_eq, eq_comm]
  rw [heq]
  have hd := P.natDegree_prod_eval₂_Q_seq s c MvPolynomial.C MvPolynomial.X
  by_cases h : m = ν.sum (fun j a => a * edgeDegree A c j)
  · rw [ite_eq_left h, h, ← hd, ← leadingCoeff]
    exact P.leadingCoeff_prod_eval₂_Q_seq s c MvPolynomial.C MvPolynomial.X
  · rw [ite_eq_right h]
    exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt (lt_of_le_of_ne hm (Ne.symm h)))

/-- On content `ν`, the highest possible coefficient of the central parameter polynomial
is the content-dependent leading unit; all higher coefficients vanish. -/
theorem coeff_resolutionParameterPolynomial_mul_contentIdempotent (ν : I →₀ ℕ) (c : I)
    (m : ℕ) (hm : ν.sum (fun j a => a * edgeDegree A c j) ≤ m) :
    (resolutionParameterPolynomial P ν.degree c).coeff m * contentIdempotent ν =
      if m = ν.sum (fun j a => a * edgeDegree A c j) then
        algebraMap k _ (P.parameterProductLeadingUnit ν c : k) * contentIdempotent ν else 0 := by
  rw [contentIdempotent_def, Finset.mul_sum]
  simp_rw [coeff_resolutionParameterPolynomial_mul_e]
  split_ifs with h
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [coeff_parameterProduct_of_content P ν c i (Finset.mem_filter.mp hi).2 m hm,
      ite_eq_left h, orderedProdEval_C]
  · apply Finset.sum_eq_zero
    intro i hi
    rw [coeff_parameterProduct_of_content P ν c i (Finset.mem_filter.mp hi).2 m hm,
      ite_eq_right h, map_zero, zero_mul]

/-- The scalar of the cyclotomic induction resolution, as a polynomial over `R(ν)`.
Its indeterminate is the extra strand's dot, independent of all dots in `R(ν)`. -/
def contentResolutionPolynomial (ν : I →₀ ℕ) (Λ : I → ℕ) (c : I) :
    Polynomial (isIdempotentElem_contentIdempotent (P := P) (n := ν.degree) ν).Corner :=
  X ^ Λ c * (resolutionParameterPolynomial P ν.degree c).map
    ((isIdempotentElem_contentIdempotent ν).compressAlgHom k
      (isMulCentral_contentIdempotent ν)).toRingHom

/-- The content resolution scalar is the cyclotomic power times the compressed parameter
polynomial. -/
theorem contentResolutionPolynomial_def (ν : I →₀ ℕ) (Λ : I → ℕ) (c : I) :
    contentResolutionPolynomial P ν Λ c =
      X ^ Λ c * (resolutionParameterPolynomial P ν.degree c).map
        ((isIdempotentElem_contentIdempotent ν).compressAlgHom k
          (isMulCentral_contentIdempotent ν)).toRingHom := (rfl)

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

/-- The fixed-content parameter polynomial has its predicted leading coefficient and no
higher coefficients, including when the content algebra is zero. -/
private theorem coeff_compress_resolutionParameterPolynomial (ν : I →₀ ℕ) (c : I)
    (m : ℕ) (hm : ν.sum (fun j a => a * edgeDegree A c j) ≤ m) :
    ((resolutionParameterPolynomial P ν.degree c).map
      ((isIdempotentElem_contentIdempotent ν).compressAlgHom k
        (isMulCentral_contentIdempotent ν)).toRingHom).coeff m =
      if m = ν.sum (fun j a => a * edgeDegree A c j) then
        algebraMap k _ (P.parameterProductLeadingUnit ν c : k) else 0 := by
  rw [coeff_map]
  apply Subtype.ext
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    IsIdempotentElem.val_compressAlgHom]
  rw [(isMulCentral_contentIdempotent ν).comm _ |>.eq]
  rw [coeff_resolutionParameterPolynomial_mul_contentIdempotent P ν c m hm]
  split_ifs <;> simp [IsIdempotentElem.Corner.val_algebraMap, Algebra.smul_def, Algebra.commutes]

/-- Dividing the content resolution scalar by its prescribed leading unit makes it monic.
No domain, homogeneity or nonzero quotient hypothesis is needed. -/
theorem monic_normalized_contentResolutionPolynomial (ν : I →₀ ℕ) (Λ : I → ℕ) (c : I) :
    (C (algebraMap k _ ((P.parameterProductLeadingUnit ν c)⁻¹ : kˣ)) *
      contentResolutionPolynomial P ν Λ c).Monic := by
  let q := (resolutionParameterPolynomial P ν.degree c).map
    ((isIdempotentElem_contentIdempotent ν).compressAlgHom k
      (isMulCentral_contentIdempotent ν)).toRingHom
  have hq : (C (algebraMap k _ ((P.parameterProductLeadingUnit ν c)⁻¹ : kˣ)) * q).Monic := by
    apply monic_of_natDegree_le_of_coeff_eq_one
      (ν.sum (fun j a => a * edgeDegree A c j))
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro m hm
      rw [coeff_C_mul, coeff_compress_resolutionParameterPolynomial P ν c m hm.le,
        ite_eq_right hm.ne', mul_zero]
    · rw [coeff_C_mul, coeff_compress_resolutionParameterPolynomial P ν c _ le_rfl,
        ite_eq_left rfl, ← map_mul]
      simp
  simpa only [contentResolutionPolynomial_def, q, X_pow_mul, mul_assoc] using
    hq.mul (monic_X_pow (Λ c))

/-- The resolution scalar belongs to the centre of `R(ν)[T]`. -/
theorem contentResolutionPolynomial_mem_center (ν : I →₀ ℕ) (Λ : I → ℕ) (c : I) :
    contentResolutionPolynomial P ν Λ c ∈ Subalgebra.center k
      (Polynomial (isIdempotentElem_contentIdempotent (P := P) (n := ν.degree) ν).Corner) := by
  rw [contentResolutionPolynomial_def]
  apply (Subalgebra.center k _).mul_mem
  · exact Subalgebra.mem_center_iff.mpr fun q => (commute_X_pow q (Λ c)).symm.eq
  · apply (Polynomial.mem_center_iff _).mpr
    intro m
    rw [coeff_map]
    exact Subalgebra.map_center_le_center
      ((isIdempotentElem_contentIdempotent ν).compressAlgHom_surjective k
        (isMulCentral_contentIdempotent ν))
      ⟨_, coeff_resolutionParameterPolynomial_mem_center P c m, rfl⟩

/-- The central resolution scalar is a nonzerodivisor in `R(ν)[T]`. -/
theorem isRegular_contentResolutionPolynomial (ν : I →₀ ℕ) (Λ : I → ℕ) (c : I) :
    IsRegular (contentResolutionPolynomial P ν Λ c) := by
  apply (Commute.isRegular_iff fun b =>
    (Subalgebra.mem_center_iff.mp (contentResolutionPolynomial_mem_center P ν Λ c) b).symm).mpr
  exact (monic_normalized_contentResolutionPolynomial P ν Λ c).isRegular.left.of_mul

end TauCeti.KLR.QuiverHeckeAlgebra

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open Polynomial QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k)

/-- The central resolution scalar after imposing the cyclotomic relations on `R(ν)`. -/
def contentResolutionPolynomial (ν : I →₀ ℕ) (Λ : I → ℕ) (c : I) :
    Polynomial (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := ν.degree) (Λ := Λ) ν).Corner :=
  (QuiverHeckeAlgebra.contentResolutionPolynomial P ν Λ c).map
    (contentMkAlgHom (Λ := Λ) ν).toRingHom

/-- The scalar in the cyclotomic quotient is the coefficientwise image of the scalar
in the unquotiented content algebra. -/
theorem contentResolutionPolynomial_def (ν : I →₀ ℕ) (Λ : I → ℕ) (c : I) :
    contentResolutionPolynomial P ν Λ c =
      (QuiverHeckeAlgebra.contentResolutionPolynomial P ν Λ c).map
        (contentMkAlgHom (Λ := Λ) ν).toRingHom := (rfl)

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

/-- Normalization by the same content-dependent unit makes the cyclotomic scalar monic. -/
theorem monic_normalized_contentResolutionPolynomial (ν : I →₀ ℕ) (Λ : I → ℕ) (c : I) :
    (C (algebraMap k _ ((P.parameterProductLeadingUnit ν c)⁻¹ : kˣ)) *
      contentResolutionPolynomial P ν Λ c).Monic := by
  simpa only [Polynomial.map_mul, map_C, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, AlgHom.commutes, contentResolutionPolynomial_def] using
    (QuiverHeckeAlgebra.monic_normalized_contentResolutionPolynomial P ν Λ c).map
      (contentMkAlgHom (Λ := Λ) ν).toRingHom

/-- The cyclotomic scalar is central, since compression and the quotient map are surjective. -/
theorem contentResolutionPolynomial_mem_center (ν : I →₀ ℕ) (Λ : I → ℕ) (c : I) :
    contentResolutionPolynomial P ν Λ c ∈ Subalgebra.center k
      (Polynomial (isIdempotentElem_mkAlgHom_contentIdempotent
        (P := P) (n := ν.degree) (Λ := Λ) ν).Corner) := by
  exact Subalgebra.map_center_le_center
    (f := Polynomial.mapAlgHom (contentMkAlgHom (P := P) (n := ν.degree) (Λ := Λ) ν))
    (Polynomial.map_surjective _ (contentMkAlgHom_surjective ν))
    ⟨_, QuiverHeckeAlgebra.contentResolutionPolynomial_mem_center P ν Λ c, rfl⟩

/-- The resolution scalar remains a nonzerodivisor in `R^Λ(ν)[T]`. Regularity here follows
from monicity after normalization, rather than from regularity before taking the quotient. -/
theorem isRegular_contentResolutionPolynomial (ν : I →₀ ℕ) (Λ : I → ℕ) (c : I) :
    IsRegular (contentResolutionPolynomial P ν Λ c) := by
  apply (Commute.isRegular_iff fun b =>
    (Subalgebra.mem_center_iff.mp (contentResolutionPolynomial_mem_center P ν Λ c) b).symm).mpr
  exact (monic_normalized_contentResolutionPolynomial P ν Λ c).isRegular.left.of_mul

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
