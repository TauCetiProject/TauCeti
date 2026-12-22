/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Flatness of polynomial quotients from monomial spanning sets

Let `T` be an ideal of `A[X_s : s ∈ σ]` and `S j` sets of exponents such that modulo `T` every
polynomial of total degree at most `j` is congruent to one supported on `S j`, while no nonzero
polynomial supported on `S j` lies in `T`. Then `A[X] ⧸ T` is flat over `A`
(`TauCeti.flat_of_exists_restrictSupport_of_eq_zero`): a relation in the quotient lifts to a
relation in the polynomial ring, which is free over `A`, so the relation is trivial.

## References

* Ported from leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean), file
  `src/Lib/Shimura/ThetaModuli/FlatClosure.lean` (the flatness step of
  `New.Variety.ThetaNull.eq_map_and_flat_of_isCutOut`).
-/

public section

open MvPolynomial Module Ideal.Quotient

namespace TauCeti

/-- Let `S j` be sets of exponents such that modulo `T` every polynomial of total degree at most
`j` is congruent to one supported on `S j`, and no nonzero polynomial supported on `S j` lies in
`T`. Then `A[X] ⧸ T` is flat over `A`. -/
theorem flat_of_exists_restrictSupport_of_eq_zero {σ A : Type*} [CommRing A]
    (T : Ideal (MvPolynomial σ A)) {S : ℕ → Set (σ →₀ ℕ)}
    (h_span : ∀ (j : ℕ) (x : MvPolynomial σ A), x.totalDegree ≤ j →
      ∃ s ∈ restrictSupport A (S j), mkₐ A T s = mkₐ A T x)
    (h_free : ∀ (j : ℕ) (s : MvPolynomial σ A), s ∈ restrictSupport A (S j) → s ∈ T → s = 0) :
    Flat A (MvPolynomial σ A ⧸ T) := by
  -- Lift the `x l` to polynomials supported on one `S j`. The relation then holds in the
  -- polynomial ring, which is flat over `A`, so it is trivial there and in the quotient.
  refine .of_forall_isTrivialRelation fun {len b x} hx ↦ ?_
  have h_lift (l : Fin len) : ∃ s ∈ restrictSupport A (S (⨆ l, (x l).out.totalDegree)),
      mkₐ A T s = x l := by
    simpa using h_span _ (x l).out
      (le_ciSup (f := fun l ↦ (x l).out.totalDegree) (Set.finite_range _).bddAbove l)
  choose s hs hsx using h_lift
  have h_sum_mem : ∑ l, b l • s l ∈ T := by
    rw [← eq_zero_iff_mem, ← mkₐ_eq_mk A]
    simpa only [map_sum, map_smul, hsx] using hx
  have h_rel : ∑ l, b l • s l = 0 :=
    h_free _ _ (Submodule.sum_smul_mem _ b fun l _ ↦ hs l) h_sum_mem
  obtain ⟨q, a, y, hy_s, hy_b⟩ := Flat.isTrivialRelation_of_sum_smul_eq_zero h_rel
  have hx_sum (l : Fin len) : x l = ∑ i, a l i • mk T (y i) := by simp [← hsx, hy_s]
  exact ⟨q, a, mk T ∘ y, hx_sum, hy_b⟩

end TauCeti
