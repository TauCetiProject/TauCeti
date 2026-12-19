/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Content.Scalars
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Content.ReverseMap
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Scalar.Action

/-!
# The cyclotomic resolution composite over content-corner coefficients

The reverse map of the fixed-content cyclotomic presentation is linear over
`R^Λ(β)ᵐᵒᵖ[T]`, the same coefficient ring as the differential. On the summand with extra
colour `c`, their composite is multiplication by the coefficientwise opposite of
`CyclotomicQuiverHeckeAlgebra.contentResolutionPolynomial P β Λ c`.

This identifies the composite with the scalar already known to be regular in the
content-corner polynomial ring. Regularity in that ring alone does not imply injectivity
on the presenting module; that requires a separate assertion about the module. All
coefficient rings and parameter families are allowed here.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.3, Proposition 4.14 and Theorem 4.15.
-/

public section

noncomputable section

namespace TauCeti.KLR.BlockCyclotomicModule

open QuiverHeckeAlgebra Polynomial
open CyclotomicQuiverHeckeAlgebra
  (isIdempotentElem_mkAlgHom_contentIdempotent isMulCentral_mkAlgHom_contentIdempotent)

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ)

/-- The reverse map of the cyclotomic induction presentation over the opposite smaller
cyclotomic content algebra, with the extra dot as polynomial variable. -/
def contentResolutionIntertwinerMapCorner (n : ℕ) (β ν : I →₀ ℕ) :
    letI := contentPolynomialModule P Λ 0 n (n + 1) (by omega) β
      (b := n) (by omega) (.inl (by omega)) ν
    letI := contentPolynomialModule P Λ 1 n (n + 1) (by omega) β
      (b := 0) (by omega) (.inr (by omega)) ν
    polynomialContentSummand P Λ 0 n (n + 1) (by omega) β
      (b := n) (by omega) (.inl (by omega)) ν →ₗ[Polynomial
        (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) β).Cornerᵐᵒᵖ]
    polynomialContentSummand P Λ 1 n (n + 1) (by omega) β
      (b := 0) (by omega) (.inr (by omega)) ν := by
  letI := contentPolynomialModule P Λ 0 n (n + 1) (by omega) β
    (b := n) (by omega) (.inl (by omega)) ν
  letI := contentPolynomialModule P Λ 1 n (n + 1) (by omega) β
    (b := 0) (by omega) (.inr (by omega)) ν
  refine
    { toFun := contentResolutionIntertwinerMap P Λ n β ν
      map_add' := map_add _
      map_smul' := ?_ }
  intro p x
  obtain ⟨p, rfl⟩ := map_compressAlgHom_op_surjective P Λ n β p
  apply Subtype.ext
  rw [RingHom.id_apply, contentPolynomialModule_mapRingHom_smul,
    coe_contentResolutionIntertwinerMap, contentPolynomialModule_mapRingHom_smul]
  let _ := polynomialModule P Λ 0 n (n + 1) (by omega)
    (b := n) (by omega) (.inl (by omega))
  let _ := polynomialModule P Λ 1 n (n + 1) (by omega)
    (b := 0) (by omega) (.inr (by omega))
  simpa only [coe_contentResolutionIntertwinerMap, Submodule.coe_smul] using
    congrArg Subtype.val ((contentResolutionIntertwinerMap P Λ n β ν).map_smul p x)

/-- Changing to content-corner scalars preserves the underlying reverse map. -/
@[simp]
theorem coe_contentResolutionIntertwinerMapCorner (n : ℕ) (β ν : I →₀ ℕ)
    (x : polynomialContentSummand P Λ 0 n (n + 1) (by omega) β
      (b := n) (by omega) (.inl (by omega)) ν) :
    (contentResolutionIntertwinerMapCorner P Λ n β ν x :
      BlockCyclotomicModule P Λ 1 n (n + 1) (by omega)) =
      resolutionIntertwinerMap P Λ n x := by
  exact coe_contentResolutionIntertwinerMap P Λ n β ν x

/-- On the fixed-content presenting term, the reverse map after the differential is
multiplication by the opposite of the regular content resolution polynomial. The scalar
and both maps use the actual content-corner coefficient ring. -/
theorem contentResolutionIntertwinerMapCorner_contentResolutionDifferentialCorner
    (β : I →₀ ℕ) (c : I)
    (x : polynomialContentSummand P Λ 1 β.degree (β.degree + 1) (by omega) β
      (b := 0) (by omega) (.inr (by omega)) (Finsupp.single c 1)) :
    let _ := contentPolynomialModule P Λ 1 β.degree (β.degree + 1) (by omega) β
      (b := 0) (by omega) (.inr (by omega)) (Finsupp.single c 1)
    contentResolutionIntertwinerMapCorner P Λ β.degree β (Finsupp.single c 1)
        (contentResolutionDifferentialCorner P Λ β.degree β (Finsupp.single c 1) x) =
      Polynomial.opRingEquiv _
        (MulOpposite.op
          (CyclotomicQuiverHeckeAlgebra.contentResolutionPolynomial P β Λ c)) • x := by
  let _ := contentPolynomialModule P Λ 1 β.degree (β.degree + 1) (by omega) β
    (b := 0) (by omega) (.inr (by omega)) (Finsupp.single c 1)
  apply Subtype.ext
  rw [← map_resolutionPolynomialScalar P Λ β c,
    ← Polynomial.coe_mapRingHom, contentPolynomialModule_mapRingHom_smul,
    coe_contentResolutionIntertwinerMapCorner, coe_contentResolutionDifferentialCorner]
  let _ := polynomialModule P Λ 1 β.degree (β.degree + 1) (by omega)
    (b := 0) (by omega) (.inr (by omega))
  simpa only [coe_contentResolutionIntertwinerMap, coe_contentResolutionDifferential,
    Submodule.coe_smul, polynomialModule_smul] using congrArg Subtype.val
      (contentResolutionIntertwinerMap_contentResolutionDifferential P Λ β.degree β c x)

end TauCeti.KLR.BlockCyclotomicModule
