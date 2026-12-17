/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Content.Basic
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Polynomial

/-!
# Content compression of cyclotomic resolution coefficients

On a partial cyclotomic quotient cut by block content `β`, polynomial scalars depend only
on their coefficients compressed to the opposite of the corner cut out by the `β` idempotent
in the `n`-strand cyclotomic algebra. When `β.degree = n`, this corner is `R^Λ(β)`.
In particular the kernel of coefficient compression annihilates the content cut. This identifies
the scalar action needed to
regard the fixed-content induction presentation over the polynomial ring of its content
corner, rather than over the full strand algebra.

The dot strand requires no prescribed content. The assertions hold over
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
  {b : ℕ} (hb : b + 1 ≤ m) (hab : a + n ≤ b ∨ b + 1 ≤ a)

/-- Polynomial scalars in the kernel of content compression annihilate the corresponding
partial cyclotomic content cut. -/
theorem polynomialRightAction_mul_contentIdempotent_eq_zero
    (p : Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
    (hp : p.map
      (((isIdempotentElem_mkAlgHom_contentIdempotent β).compressAlgHom k
          (isMulCentral_mkAlgHom_contentIdempotent β)).toRingHom.op)
        = 0) :
    polynomialRightAction P Λ a n m h hb hab p *
      rightAction P Λ a n m h (MulOpposite.op
        (CyclotomicQuiverHeckeAlgebra.mkAlgHom (contentIdempotent β))) = 0 := by
  classical
  have hz (d : ℕ) :
      ((isIdempotentElem_mkAlgHom_contentIdempotent β).compressAlgHom k
          (isMulCentral_mkAlgHom_contentIdempotent β))
        (p.coeff d).unop = 0 := by
    have hd := congrArg (fun q => (q.coeff d).unop) hp
    simpa using hd
  conv_lhs => rw [p.as_sum_support]
  rw [map_sum, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro d _
  rw [polynomialRightAction_monomial]
  have hc := (commute_disjointBlockRight_rightAction P Λ a n m h hb hab (y 0)
    (p.coeff d)).pow_left d
  rw [← hc.eq, mul_assoc, rightAction_mul_contentIdempotent_eq_zero P Λ a n m h β
    (p.coeff d) (hz d), mul_zero]

/-- Two polynomial scalars with the same content-compressed coefficients act identically
after postmultiplication by the right action of the content idempotent. This is the compatibility
required for descent to polynomial scalars over the opposite content corner. -/
theorem polynomialRightAction_mul_contentIdempotent_eq_of_map_eq
    (p q : Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
    (hpq : p.map
      (((isIdempotentElem_mkAlgHom_contentIdempotent β).compressAlgHom k
          (isMulCentral_mkAlgHom_contentIdempotent β)).toRingHom.op) =
      q.map
        (((isIdempotentElem_mkAlgHom_contentIdempotent β).compressAlgHom k
            (isMulCentral_mkAlgHom_contentIdempotent β)).toRingHom.op)) :
    polynomialRightAction P Λ a n m h hb hab p *
        rightAction P Λ a n m h (MulOpposite.op
          (CyclotomicQuiverHeckeAlgebra.mkAlgHom (contentIdempotent β))) =
      polynomialRightAction P Λ a n m h hb hab q *
        rightAction P Λ a n m h (MulOpposite.op
          (CyclotomicQuiverHeckeAlgebra.mkAlgHom (contentIdempotent β))) := by
  have hz := polynomialRightAction_mul_contentIdempotent_eq_zero P Λ a n m h β hb hab
    (p - q) (by rw [Polynomial.map_sub, hpq, sub_self])
  rwa [map_sub, sub_mul, sub_eq_zero] at hz

end TauCeti.KLR.BlockCyclotomicModule
