/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Content.Basic
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Finite
import Mathlib.LinearAlgebra.Projection

/-!
# Polynomial content summands of cyclotomic induction presentations

The content projections on the partial cyclotomic quotients commute with the extra dot
as well as the cyclotomic block action. Thus they are idempotent polynomial-linear maps,
and their ranges are finite polynomial submodules. These are the fixed-content presenting
terms for cyclotomic induction, with coefficients in the opposite smaller cyclotomic algebra.

The differential restricts to a polynomial-linear map between these summands. Its image
consists exactly of the elements killed by the full cyclotomic quotient map. Injectivity
and projectivity of the presenting terms are separate assertions.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.3, (4.11) and Theorem 4.15.
-/

public section

noncomputable section

namespace TauCeti.KLR.BlockCyclotomicModule

open QuiverHeckeAlgebra Polynomial

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ)

section Block

variable (a n m : ℕ) (h : a + n ≤ m) (β : I →₀ ℕ)
  {b : ℕ} (hb : b + 1 ≤ m) (hab : a + n ≤ b ∨ b + 1 ≤ a) (ν : I →₀ ℕ)

/-- Cutting by content commutes with the polynomial variable on the disjoint strand. -/
theorem commute_blockContentProjection_disjointBlockRight_y :
    Commute (blockContentProjection P Λ a n m h β hb hab ν)
      (disjointBlockRight P Λ a n m h hb hab (y 0)) := by
  have hc := (commute_disjointBlockRight_rightAction P Λ a n m h hb hab (y 0)
    (MulOpposite.op (CyclotomicQuiverHeckeAlgebra.mkAlgHom (contentIdempotent β)))).symm
  have hd : Commute (disjointBlockRight P Λ a n m h hb hab (contentIdempotent ν))
      (disjointBlockRight P Λ a n m h hb hab (y 0)) := by
    have he := (commute_contentIdempotent_y (P := P) ν (0 : Fin 1)).map
      (blockMap P b 1 m hb)
    apply hom_ext
    intro x
    simp only [mul_apply_eq_comp, disjointBlockRight_mk, mul_assoc, he.eq]
  rw [blockContentProjection_def]
  exact hc.mul_left hd

/-- Every polynomial scalar preserves the content cut. -/
theorem commute_blockContentProjection_polynomialRightAction
    (p : Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ) :
    Commute (blockContentProjection P Λ a n m h β hb hab ν)
      (polynomialRightAction P Λ a n m h hb hab p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using hp.add_right hq
  | monomial d z =>
    rw [polynomialRightAction_monomial]
    exact (commute_blockContentProjection_rightAction P Λ a n m h β hb hab ν z).mul_right
      ((commute_blockContentProjection_disjointBlockRight_y P Λ a n m h β hb hab ν).pow_right d)

/-- The content projection, linear over polynomial scalars in the extra dot. -/
def polynomialContentProjection :
    letI := polynomialModule P Λ a n m h hb hab
    Module.End (Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
      (BlockCyclotomicModule P Λ a n m h) := by
  letI := polynomialModule P Λ a n m h hb hab
  exact
    { toFun := blockContentProjection P Λ a n m h β hb hab ν
      map_add' := map_add _
      map_smul' := fun p x => by
        simpa only [RingHom.id_apply, polynomialModule_smul, mul_apply_eq_comp] using
          DFunLike.congr_fun
            (commute_blockContentProjection_polynomialRightAction P Λ a n m h β hb hab ν p).eq x }

/-- Polynomial bundling preserves the underlying content projection. -/
@[simp]
theorem polynomialContentProjection_apply (x : BlockCyclotomicModule P Λ a n m h) :
    polynomialContentProjection P Λ a n m h β hb hab ν x =
      blockContentProjection P Λ a n m h β hb hab ν x := (rfl)

/-- The polynomial-linear content projection is idempotent. Its range and kernel therefore
split the polynomial module into complementary submodules. -/
theorem isIdempotentElem_polynomialContentProjection :
    letI := polynomialModule P Λ a n m h hb hab
    IsIdempotentElem (polynomialContentProjection P Λ a n m h β hb hab ν) := by
  let _ := polynomialModule P Λ a n m h hb hab
  ext x
  exact blockContentProjection_blockContentProjection P Λ a n m h β hb hab ν x

/-- The fixed-content presenting term, as a polynomial submodule of the partial quotient. -/
def polynomialContentSummand :
    letI := polynomialModule P Λ a n m h hb hab
    Submodule (Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
      (BlockCyclotomicModule P Λ a n m h) := by
  letI := polynomialModule P Λ a n m h hb hab
  exact LinearMap.range (polynomialContentProjection P Λ a n m h β hb hab ν)

/-- The polynomial content summand consists exactly of the elements fixed by the content cut. -/
@[simp]
theorem mem_polynomialContentSummand (x : BlockCyclotomicModule P Λ a n m h) :
    x ∈ polynomialContentSummand P Λ a n m h β hb hab ν ↔
      blockContentProjection P Λ a n m h β hb hab ν x = x := by
  let _ := polynomialModule P Λ a n m h hb hab
  rw [polynomialContentSummand]
  exact LinearMap.IsIdempotentElem.mem_range_iff
    (isIdempotentElem_polynomialContentProjection P Λ a n m h β hb hab ν)

end Block

/-- Each content summand of either cyclotomic presenting term is finite over the
polynomial ring, as the image of the finite partial quotient under a polynomial-linear map. -/
theorem finite_polynomialContentSummand (a n : ℕ) (h : a + n ≤ n + 1) (β : I →₀ ℕ)
    {b : ℕ} (hb : b + 1 ≤ n + 1) (hab : a + n ≤ b ∨ b + 1 ≤ a) (ν : I →₀ ℕ) :
    letI := polynomialModule P Λ a n (n + 1) h hb hab
    Module.Finite (Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
      (polynomialContentSummand P Λ a n (n + 1) h β hb hab ν) := by
  let _ := polynomialModule P Λ a n (n + 1) h hb hab
  let _ := finite_polynomialModule P Λ a n h hb hab
  exact Module.Finite.range (polynomialContentProjection P Λ a n (n + 1) h β hb hab ν)

section Resolution

variable (n : ℕ) (β ν : I →₀ ℕ)

/-- The cyclotomic differential restricted to its two polynomial content summands. -/
def contentResolutionDifferential :
    letI := polynomialModule P Λ 1 n (n + 1) (by omega) (b := 0) (by omega) (.inr (by omega))
    letI := polynomialModule P Λ 0 n (n + 1) (by omega) (b := n) (by omega) (.inl (by omega))
    polynomialContentSummand P Λ 1 n (n + 1) (by omega) β
      (b := 0) (by omega) (.inr (by omega)) ν →ₗ[
        Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ]
    polynomialContentSummand P Λ 0 n (n + 1) (by omega) β
      (b := n) (by omega) (.inl (by omega)) ν := by
  letI := polynomialModule P Λ 1 n (n + 1) (by omega) (b := 0) (by omega) (.inr (by omega))
  letI := polynomialModule P Λ 0 n (n + 1) (by omega) (b := n) (by omega) (.inl (by omega))
  exact (resolutionDifferentialPolynomial P Λ n).restrict fun x hx => by
    rw [mem_polynomialContentSummand] at hx ⊢
    rw [resolutionDifferentialPolynomial_apply, ← resolutionDifferential_blockContentProjection, hx]

/-- The restricted differential is the original differential on underlying partial classes. -/
@[simp]
theorem coe_contentResolutionDifferential
    (x : polynomialContentSummand P Λ 1 n (n + 1) (by omega) β
      (b := 0) (by omega) (.inr (by omega)) ν) :
    (contentResolutionDifferential P Λ n β ν x :
      BlockCyclotomicModule P Λ 0 n (n + 1) (by omega)) =
      resolutionDifferential P Λ n x := by
  simp only [contentResolutionDifferential, LinearMap.coe_restrict_apply,
    resolutionDifferentialPolynomial_apply]

/-- The image of the restricted polynomial-linear differential is exactly the kernel of
the cyclotomic projection on the target content summand. -/
theorem mem_range_contentResolutionDifferential
    (x : polynomialContentSummand P Λ 0 n (n + 1) (by omega) β
      (b := n) (by omega) (.inl (by omega)) ν) :
    x ∈ LinearMap.range (contentResolutionDifferential P Λ n β ν) ↔
      toCyclotomic P Λ (by omega) x.val = 0 := by
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    simpa only [coe_contentResolutionDifferential] using
      toCyclotomic_resolutionDifferential P Λ n y.val
  · intro hx
    obtain ⟨y, hy, hyx⟩ := (exists_resolutionDifferential_eq_iff P Λ n β ν x.val
      ((mem_polynomialContentSummand P Λ _ _ _ _ _ _ _ _ _).mp x.property)).mpr hx
    refine ⟨⟨y, (mem_polynomialContentSummand P Λ _ _ _ _ _ _ _ _ _).mpr hy⟩, ?_⟩
    apply Subtype.ext
    simpa only [coe_contentResolutionDifferential] using hyx

end Resolution

end TauCeti.KLR.BlockCyclotomicModule
