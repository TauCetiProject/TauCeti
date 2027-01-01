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
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import TauCeti.RingTheory.Polynomial.Roots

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
* `prodXSubSMul.rootMultiplicity_map_eq_one`: if `B` is a domain and `φ` separates `a` from its
  other translates, then `φ a` is a simple root of the image of the orbit polynomial under `φ`.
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
  obtain ⟨p, hp⟩ := (AlgHom.mem_range _).1 h
  exact ⟨p, by rw [AlgHom.coe_toRingHom, hp]⟩

/-- If a ring homomorphism `φ` to a domain separates `a` from its other translates, then `φ a` is a
simple root of the image of the orbit polynomial of `a`. -/
theorem rootMultiplicity_map_eq_one {B : Type*} [CommRing B] [IsDomain B] {φ : A →+* B} {a : A}
    (h : ∀ g : G, φ (g • a) = φ a → g • a = a) :
    ((prodXSubSMul G A a).map φ).rootMultiplicity (φ a) = 1 := by
  classical
  -- The multiplicity is the number of cosets at which the translate of `a` has the value `φ a`.
  rw [prodXSubSMul, Polynomial.map_prod]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  rw [Polynomial.rootMultiplicity_prod_X_sub_C_map, Finset.card_eq_one]
  refine ⟨QuotientGroup.mk 1, Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun t ht ↦ ?_⟩⟩
  · rw [Finset.mem_filter_univ, ofQuotientStabilizer_mk, one_smul]
  · induction t using QuotientGroup.induction_on with | H g => ?_
    rw [Finset.mem_filter_univ, ofQuotientStabilizer_mk] at ht
    exact QuotientGroup.eq.2 (by simpa using h g ht)

end prodXSubSMul
