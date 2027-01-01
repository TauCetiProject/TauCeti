/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.GroupRingAction
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-!
# The orbit polynomial and its specializations

Let a finite group `G` act on a commutative ring `A`. Mathlib's orbit polynomial
`prodXSubSMul G A a` is the product of the `X - b` over the distinct translates `b` of `a`. It is
monic, has `a` as a root, and its coefficients are invariant. This file describes the coefficients
in terms of generators of the invariants, and the root `φ a` of the polynomial obtained by applying
a ring homomorphism `φ : A →+* B` to the coefficients.

## Main results

* `prodXSubSMul.exists_map_aeval_eq`: if `f` generates the invariants, then the coefficients of
  the orbit polynomial are polynomials in `f`.
* `prodXSubSMul.rootMultiplicity_map_eq_one`: if `φ` separates `a` from its other translates, then
  `φ a` is a simple root of the image of the orbit polynomial under `φ`.
-/

public section

open MulAction
open scoped Polynomial

namespace prodXSubSMul

variable {G A : Type*} [Group G] [Fintype G] [CommRing A] [MulSemiringAction G A]

/-- If `f` generates the invariants, the orbit polynomial of every `a` has coefficients which are
polynomials in `f`. -/
theorem exists_map_aeval_eq {R ι : Type*} [CommRing R] [Algebra R A] [SMulCommClass G R A]
    {f : ι → A} (hf : Algebra.adjoin R (Set.range f) = FixedPoints.subalgebra R A G) (a : A) :
    ∃ P : (MvPolynomial ι R)[X],
      P.map (MvPolynomial.aeval (R := R) f : MvPolynomial ι R →+* A) = prodXSubSMul G A a := by
  refine (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts _).2 fun n ↦ ?_)
  have h := hf.ge (FixedPoints.mem_subalgebra.2 fun g ↦ prodXSubSMul.coeff G A a g n)
  rw [Algebra.adjoin_range_eq_range_aeval] at h
  exact h

/-- If a ring homomorphism `φ` to a domain separates `a` from its other translates, then `φ a` is a
simple root of the image of the orbit polynomial of `a`. -/
theorem rootMultiplicity_map_eq_one {B : Type*} [CommRing B] [IsDomain B] {φ : A →+* B} {a : A}
    (h : ∀ g : G, φ (g • a) = φ a → g • a = a) :
    ((prodXSubSMul G A a).map φ).rootMultiplicity (φ a) = 1 := by
  classical
  -- Split off the factor `X - φ a` of the coset of `1`; the other factors do not vanish at `φ a`.
  let t₀ : G ⧸ stabilizer G a := QuotientGroup.mk 1
  let q : B[X] := ∏ t ∈ Finset.univ.erase t₀,
    (Polynomial.X - Polynomial.C (φ (ofQuotientStabilizer G a t)))
  have hmap : (prodXSubSMul G A a).map φ = q * (Polynomial.X - Polynomial.C (φ a)) ^ 1 := by
    have ht₀ : ofQuotientStabilizer G a t₀ = a := by
      rw [ofQuotientStabilizer_mk, one_smul]
    rw [prodXSubSMul, Polynomial.map_prod, ← Finset.prod_erase_mul _ _ (Finset.mem_univ t₀)]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, ht₀, pow_one, q]
  have hq : ¬ q.IsRoot (φ a) := by
    rw [Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    rintro ⟨t, ht, hzero⟩
    refine Finset.ne_of_mem_erase ht ?_
    induction t using QuotientGroup.induction_on with | H g => ?_
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, ofQuotientStabilizer_mk,
      sub_eq_zero] at hzero
    exact QuotientGroup.eq.2 (by simpa using h g hzero.symm)
  have hq0 : q ≠ 0 := fun h0 ↦ hq (by rw [h0, Polynomial.IsRoot, Polynomial.eval_zero])
  rw [hmap, Polynomial.rootMultiplicity_mul_X_sub_C_pow hq0, Polynomial.rootMultiplicity_eq_zero hq]

end prodXSubSMul
