/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Invariant.Defs
public import TauCeti.Algebra.Polynomial.AdditivePolynomial
import TauCeti.RingTheory.Invariant.Basic

/-!
# Descent of additive polynomials to the ring of invariants

Let a group `G` act on a domain `B` by `A`-algebra automorphisms, such that every element of `B`
fixed by `G` comes from `A`. For a finite additive subgroup `V` of `B`, the additive polynomial
`a_V = ∏_{c ∈ V} (X - c)` has its coefficients in the image of `A` exactly when `V` is stable under
`G`. This applies to the Galois group of a Galois extension `B / A` of fields, possibly infinite.

## Main statements

* `AddSubgroup.additivePolynomial_mem_lifts_iff`: the descent criterion for `a_V`.

## References

* D. Goss, *Basic Structures of Function Field Arithmetic*, Springer, 1996, §1.2.
-/

public section

open Polynomial

/-- **Descent of `a_V`.** Let `G` act on a domain `B` by `A`-algebra automorphisms, such that every
element of `B` fixed by `G` comes from `A`. For a finite additive subgroup `V` of `B`, the
polynomial `a_V = ∏_{c ∈ V} (X - c)` lifts to a polynomial over `A` exactly when `V` is stable under
`G`. -/
theorem AddSubgroup.additivePolynomial_mem_lifts_iff {A B : Type*} (G : Type*) [CommSemiring A]
    [CommRing B] [IsDomain B] [Algebra A B] [Group G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G] (V : AddSubgroup B) [Fintype V] :
    V.additivePolynomial ∈ lifts (algebraMap A B) ↔ ∀ g : G, ∀ x ∈ V, g • x ∈ V := by
  rw [additivePolynomial_eq_prod,
    ← Finset.prod_subtype (V : Set B).toFinset (by simp) fun c : B ↦ X - C c,
    TauCeti.Algebra.IsInvariant.prod_X_sub_C_mem_lifts_iff G]
  simp
