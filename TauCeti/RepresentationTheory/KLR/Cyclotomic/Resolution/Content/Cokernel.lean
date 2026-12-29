/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Content.Scalars
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Annihilator

/-!
# A monic annihilator for fixed-content cyclotomic cokernels

The fixed-content cyclotomic induction differential is linear over polynomials with
coefficients in the opposite smaller cyclotomic content algebra. Its cokernel is
annihilated by a central monic polynomial over that same coefficient ring. Thus the
monic-annihilator input for descent of projectivity is available over the content corner,
including when the corner is the zero ring.

The annihilator comes from dot integrality in the full cyclotomic quotient. Coefficient
compression preserves monicity and centrality, and its action on each presenting term
agrees with the original polynomial action. Exactness on the content summand then places
this action in the image of the content differential. Neither injectivity of that
differential nor projectivity of either presenting term is assumed. All parameters and
commutative coefficient rings are allowed.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.3, Lemmas 4.18–4.19.
-/

public section

noncomputable section

namespace TauCeti.KLR.BlockCyclotomicModule

open QuiverHeckeAlgebra Polynomial
open CyclotomicQuiverHeckeAlgebra
  (isIdempotentElem_mkAlgHom_contentIdempotent isMulCentral_mkAlgHom_contentIdempotent)

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) (n : ℕ) (β ν : I →₀ ℕ)

/-- A central monic scalar over the smaller cyclotomic content corner sends every element
of the target presenting term into the image of the content differential. -/
theorem exists_monic_smul_mem_range_contentResolutionDifferentialCorner :
    letI := contentPolynomialModule P Λ 1 n (n + 1) (by omega) β
      (b := 0) (by omega) (.inr (by omega)) ν
    letI := contentPolynomialModule P Λ 0 n (n + 1) (by omega) β
      (b := n) (by omega) (.inl (by omega)) ν
    ∃ p : Polynomial
      (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) β).Cornerᵐᵒᵖ,
      p.Monic ∧ (∀ q, Commute p q) ∧
        ∀ x : polynomialContentSummand P Λ 0 n (n + 1) (by omega) β
          (b := n) (by omega) (.inl (by omega)) ν,
          p • x ∈ LinearMap.range (contentResolutionDifferentialCorner P Λ n β ν) := by
  let _ := contentPolynomialModule P Λ 1 n (n + 1) (by omega) β
    (b := 0) (by omega) (.inr (by omega)) ν
  let _ := contentPolynomialModule P Λ 0 n (n + 1) (by omega) β
    (b := n) (by omega) (.inl (by omega)) ν
  let f := Polynomial.mapRingHom
    (((isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) β).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent β)).toRingHom.op)
  obtain ⟨p, hp, hc, hr⟩ :=
    exists_monic_polynomialRightAction_mem_range_resolutionDifferential P Λ n
  refine ⟨f p, hp.map _, ?_, ?_⟩
  · intro q
    obtain ⟨q, rfl⟩ := map_compressAlgHom_op_surjective P Λ n β q
    exact (hc q).map f
  · intro x
    apply (mem_range_contentResolutionDifferentialCorner P Λ n β ν _).mpr
    rw [contentPolynomialModule_mapRingHom_smul, polynomialModule_smul]
    have hx := hr x.val
    rwa [range_resolutionDifferential, LinearMap.mem_ker] at hx

end TauCeti.KLR.BlockCyclotomicModule
