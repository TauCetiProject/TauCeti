/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Summands
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Action

/-!
# The reverse map on fixed-content cyclotomic presentations

The reverse map of the cyclotomic induction presentation transports the last colour to the
first strand while preserving the content of the cyclotomic block. It therefore restricts
to a polynomial-linear map between the fixed-content presenting terms.

On the summand with extra colour `c`, composing the differential with this reverse map is
multiplication by the central polynomial scalar
`T ^ Λ(c) * resolutionParameterPolynomial P n c`. This identity takes place on the actual
polynomial submodules used in the presentation. It identifies the scalar action whose
injectivity is needed to deduce injectivity of the differential; it makes no regularity or
projectivity assumption on these modules. The coefficient ring may have zero divisors.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.3, Proposition 4.14 and Theorem 4.15.
-/

public section

noncomputable section

namespace TauCeti.KLR.BlockCyclotomicModule

open QuiverHeckeAlgebra Polynomial

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) (n : ℕ)

/-- The reverse map transports the content of the initial block and last strand to the
same contents on the final block and first strand. -/
@[simp]
theorem resolutionIntertwinerMap_blockContentProjection (β ν : I →₀ ℕ)
    (x : BlockCyclotomicModule P Λ 0 n (n + 1) (by omega)) :
    resolutionIntertwinerMap P Λ n
        (blockContentProjection P Λ 0 n (n + 1) (by omega) β
          (b := n) (l := 1) (by omega) (.inl (by omega)) ν x) =
      blockContentProjection P Λ 1 n (n + 1) (by omega) β
        (b := 0) (l := 1) (by omega) (.inr (by omega)) ν
        (resolutionIntertwinerMap P Λ n x) := by
  simp only [blockContentProjection_def, mul_apply_eq_comp]
  rw [← resolutionIntertwinerMap_disjointBlockRight, rightAction_apply, rightAction_apply]
  exact resolutionIntertwinerMap_op_smul P Λ n _ _

/-- The reverse map of the fixed-content cyclotomic presentation, linear over polynomial
scalars in the extra dot with coefficients in the opposite smaller cyclotomic algebra. -/
def contentResolutionIntertwinerMap (β ν : I →₀ ℕ) :
    letI := polynomialModule P Λ 0 n (n + 1) (by omega) (b := n) (by omega) (.inl (by omega))
    letI := polynomialModule P Λ 1 n (n + 1) (by omega) (b := 0) (by omega) (.inr (by omega))
    polynomialContentSummand P Λ 0 n (n + 1) (by omega) β
      (b := n) (by omega) (.inl (by omega)) ν →ₗ[
        Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ]
    polynomialContentSummand P Λ 1 n (n + 1) (by omega) β
      (b := 0) (by omega) (.inr (by omega)) ν := by
  letI := polynomialModule P Λ 0 n (n + 1) (by omega) (b := n) (by omega) (.inl (by omega))
  letI := polynomialModule P Λ 1 n (n + 1) (by omega) (b := 0) (by omega) (.inr (by omega))
  exact (resolutionIntertwinerMapPolynomial P Λ n).restrict fun x hx => by
    rw [mem_polynomialContentSummand] at hx ⊢
    rw [resolutionIntertwinerMapPolynomial_apply,
      ← resolutionIntertwinerMap_blockContentProjection, hx]

/-- The restricted reverse map agrees with the reverse map on underlying partial classes. -/
@[simp]
theorem coe_contentResolutionIntertwinerMap (β ν : I →₀ ℕ)
    (x : polynomialContentSummand P Λ 0 n (n + 1) (by omega) β
      (b := n) (by omega) (.inl (by omega)) ν) :
    (contentResolutionIntertwinerMap P Λ n β ν x :
      BlockCyclotomicModule P Λ 1 n (n + 1) (by omega)) =
      resolutionIntertwinerMap P Λ n x := by
  simp only [contentResolutionIntertwinerMap, LinearMap.coe_restrict_apply,
    resolutionIntertwinerMapPolynomial_apply]

/-- The first-colour projector fixes every element of the corresponding content summand. -/
private theorem firstColor_fixed (β : I →₀ ℕ) (c : I)
    (x : polynomialContentSummand P Λ 1 n (n + 1) (by omega) β
      (b := 0) (by omega) (.inr (by omega)) (Finsupp.single c 1)) :
    disjointBlockRight P Λ 1 n (n + 1) (by omega) (b := 0) (l := 1)
      (by omega) (.inr (by omega)) (e (fun _ => c)) x.val = x.val := by
  have hx := (mem_polynomialContentSummand P Λ _ _ _ _ _ _ _ _ _).mp x.property
  obtain ⟨z, hz⟩ := mk_surjective P Λ 1 n (n + 1) (by omega) x.val
  rw [← hx, ← hz, blockContentProjection_mk, contentIdempotent_single,
    disjointBlockRight_mk]
  congr 1
  have hc := commute_blockMap (P := P) (a := 0) (n := 1) (b := 1) (n' := n)
    (m := n + 1) (by omega) (by omega) (by omega) (e (fun _ => c)) (contentIdempotent β)
  have he := (isIdempotentElem_e P 1 (fun _ => c)).map
    (blockMap P 0 1 (n + 1) (by omega))
  rw [mul_assoc z]
  congr 1
  rw [mul_assoc, ← hc.eq, ← mul_assoc, he.eq]

/-- **The fixed-content resolution composite.** On the summand with extra colour `c`, the
reverse map after the differential is multiplication by the central resolution scalar.
This is an equality in the polynomial content submodule, without an injectivity assumption. -/
theorem contentResolutionIntertwinerMap_contentResolutionDifferential (β : I →₀ ℕ) (c : I)
    (x : polynomialContentSummand P Λ 1 n (n + 1) (by omega) β
      (b := 0) (by omega) (.inr (by omega)) (Finsupp.single c 1)) :
    let _ := polynomialModule P Λ 1 n (n + 1) (by omega) (b := 0) (by omega) (.inr (by omega))
    contentResolutionIntertwinerMap P Λ n β (Finsupp.single c 1)
        (contentResolutionDifferential P Λ n β (Finsupp.single c 1) x) =
      resolutionPolynomialScalar P Λ n (X ^ Λ c * resolutionParameterPolynomial P n c) • x := by
  let _ := polynomialModule P Λ 1 n (n + 1) (by omega) (b := 0) (by omega) (.inr (by omega))
  apply Subtype.ext
  simp only [coe_contentResolutionIntertwinerMap, coe_contentResolutionDifferential,
    Submodule.coe_smul, polynomialModule_smul]
  have h := resolutionIntertwinerMap_resolutionDifferential_disjointBlockRight P Λ n c x.val
  rwa [firstColor_fixed P Λ n β c x] at h

end TauCeti.KLR.BlockCyclotomicModule
