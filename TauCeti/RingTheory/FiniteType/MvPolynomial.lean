/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.FiniteType

import Mathlib.Algebra.MvPolynomial.Supported
import TauCeti.Algebra.MvPolynomial.Equiv

/-!
# Polynomial rings and finite generation

A polynomial algebra over a nontrivial commutative semiring is of finite type exactly when it has
finitely many variables.

Finitely many polynomials over an `A`-algebra `L` have only finitely many coefficients, so they are
defined over a finitely generated `A`-subalgebra of `L`.

## Main results

* `MvPolynomial.finiteType_iff_finite`: finite type means finitely many variables.
* `Polynomial.exists_fg_forall_exists_map_map_eq`: finitely many polynomials in one variable over
  a polynomial ring over `L` are defined over a finitely generated `A`-subalgebra of `L`.
-/

public section

/-- A polynomial algebra over a nontrivial commutative semiring is of finite type exactly when it
has finitely many variables. -/
theorem MvPolynomial.finiteType_iff_finite {R σ : Type*} [CommSemiring R] [Nontrivial R] :
    Algebra.FiniteType R (MvPolynomial σ R) ↔ Finite σ := by
  classical
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun _ ↦ inferInstance⟩
  -- Every polynomial involves only variables of the finitely many generators.
  have h : supported R (t.biUnion vars : Set σ) = ⊤ := eq_top_iff.mpr <| ht ▸
    Algebra.adjoin_le fun p hp ↦ mem_supported.mpr <|
      Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem vars hp)
  exact Set.finite_univ_iff.mp <| (t.biUnion vars).finite_toSet.subset fun i _ ↦
    (X_mem_supported (R := R)).mp (h ▸ Algebra.mem_top)

namespace Polynomial

/-- Finitely many polynomials in one variable, with coefficients in a polynomial ring over an
`A`-algebra `L`, are defined over a finitely generated `A`-subalgebra of `L`. -/
theorem exists_fg_forall_exists_map_map_eq {A L σ : Type*} [CommRing A] [CommRing L] [Algebra A L]
    (s : Finset (MvPolynomial σ L)[X]) : ∃ A' : Subalgebra A L, A'.FG ∧ ∀ p ∈ s,
      ∃ q : (MvPolynomial σ A')[X], q.map (MvPolynomial.map (algebraMap A' L)) = p := by
  classical
  let t : Finset L := s.biUnion fun p ↦ ((MvPolynomial.optionEquivLeft L σ).symm p).coeffs
  refine ⟨Algebra.adjoin A t, ⟨t, rfl⟩, fun p hp ↦ ?_⟩
  obtain ⟨q, hq⟩ : (MvPolynomial.optionEquivLeft L σ).symm p ∈
      Set.range (MvPolynomial.map (algebraMap (Algebra.adjoin A (t : Set L)) L)) := by
    refine MvPolynomial.mem_range_map_iff_coeffs_subset.mpr fun c hc ↦ ?_
    exact ⟨⟨c, Algebra.subset_adjoin
      (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨p, hp, hc⟩))⟩, rfl⟩
  exact ⟨MvPolynomial.optionEquivLeft _ σ q, by
    rw [← MvPolynomial.optionEquivLeft_map, hq, AlgEquiv.apply_symm_apply]⟩

end Polynomial
