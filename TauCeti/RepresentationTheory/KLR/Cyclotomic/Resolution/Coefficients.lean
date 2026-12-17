/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Content
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Polynomial

/-!
# Content compression of cyclotomic resolution coefficients

On a partial cyclotomic quotient cut by block content `β`, polynomial scalars depend only
on their coefficients compressed to `R^Λ(β)`. In particular the kernel of coefficient
compression annihilates the content cut. This identifies the scalar action needed to
regard the fixed-content induction presentation over the polynomial ring of its content
corner, rather than over the full strand algebra.

The disjoint block may have any prescribed one-strand content. The assertions hold over
arbitrary commutative coefficient rings and for all parameters, without projectivity or
faithfulness assumptions.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.3, (4.11) and Theorem 4.15.
-/

public section

noncomputable section

namespace TauCeti.KLR.BlockCyclotomicModule

open QuiverHeckeAlgebra Polynomial
open CyclotomicQuiverHeckeAlgebra
  (isIdempotentElem_mkAlgHom_contentIdempotent isMulCentral_mkAlgHom_contentIdempotent)

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ)
  (a n m : ℕ) (h : a + n ≤ m) (β : I →₀ ℕ)
  {b : ℕ} (hb : b + 1 ≤ m) (hab : a + n ≤ b ∨ b + 1 ≤ a) (ν : I →₀ ℕ)

/-- A cyclotomic coefficient whose compression to the block content is zero annihilates
that content projection. -/
theorem rightAction_blockContentProjection_eq_zero
    (z : (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
    (hz : ((isIdempotentElem_mkAlgHom_contentIdempotent β).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent β)) z.unop = 0) :
    rightAction P Λ a n m h z * blockContentProjection P Λ a n m h β hb hab ν = 0 := by
  have hzero : CyclotomicQuiverHeckeAlgebra.mkAlgHom (contentIdempotent β) * z.unop = 0 := by
    simpa only [IsIdempotentElem.val_compressAlgHom, IsIdempotentElem.Corner.val_zero] using
      congrArg Subtype.val hz
  rw [blockContentProjection_def, ← mul_assoc, ← map_mul]
  have hop : z * MulOpposite.op
      (CyclotomicQuiverHeckeAlgebra.mkAlgHom (contentIdempotent β)) = 0 := by
    exact MulOpposite.unop_injective hzero
  rw [hop, map_zero, zero_mul]

/-- Polynomial scalars in the kernel of content compression annihilate the corresponding
partial cyclotomic content cut. -/
theorem polynomialRightAction_blockContentProjection_eq_zero
    (p : Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
    (hp : p.map
      (((isIdempotentElem_mkAlgHom_contentIdempotent β).compressAlgHom k
          (isMulCentral_mkAlgHom_contentIdempotent β)).toRingHom.op)
        = 0) :
    polynomialRightAction P Λ a n m h hb hab p *
      blockContentProjection P Λ a n m h β hb hab ν = 0 := by
  classical
  have hz (d : ℕ) :
      ((isIdempotentElem_mkAlgHom_contentIdempotent β).compressAlgHom k
          (isMulCentral_mkAlgHom_contentIdempotent β))
        (p.coeff d).unop = 0 := by
    have hd := congrArg (fun q => (q.coeff d).unop) hp
    simpa using hd
  conv_lhs => rw [← p.sum_monomial_eq, Polynomial.sum_def]
  rw [map_sum, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro d _
  rw [polynomialRightAction_monomial]
  have hc := (commute_disjointBlockRight_rightAction P Λ a n m h hb hab (y 0)
    (p.coeff d)).pow_left d
  rw [← hc.eq, mul_assoc, rightAction_blockContentProjection_eq_zero P Λ a n m h β hb hab ν
    (p.coeff d) (hz d), mul_zero]

/-- Two polynomial scalars with the same content-compressed coefficients act identically
on the content projection. This is the compatibility required for descent to polynomial
scalars over the opposite fixed-content cyclotomic algebra. -/
theorem polynomialRightAction_blockContentProjection_eq_of_map_eq
    (p q : Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
    (hpq : p.map
      (((isIdempotentElem_mkAlgHom_contentIdempotent β).compressAlgHom k
          (isMulCentral_mkAlgHom_contentIdempotent β)).toRingHom.op) =
      q.map
        (((isIdempotentElem_mkAlgHom_contentIdempotent β).compressAlgHom k
            (isMulCentral_mkAlgHom_contentIdempotent β)).toRingHom.op)) :
    polynomialRightAction P Λ a n m h hb hab p *
        blockContentProjection P Λ a n m h β hb hab ν =
      polynomialRightAction P Λ a n m h hb hab q *
        blockContentProjection P Λ a n m h β hb hab ν := by
  have hz := polynomialRightAction_blockContentProjection_eq_zero P Λ a n m h β hb hab ν
    (p - q) (by rw [Polynomial.map_sub, hpq, sub_self])
  rwa [map_sub, sub_mul, sub_eq_zero] at hz

end TauCeti.KLR.BlockCyclotomicModule
