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
* `MvPolynomial.exists_fg_forall_mem_range_map`: finitely many polynomials over an `A`-algebra `L`
  are defined over a finitely generated `A`-subalgebra of `L`.
* `Polynomial.exists_fg_forall_exists_map_map_eq`: the same for polynomials in one variable
  over a polynomial ring.
-/

public section

open scoped Polynomial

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

/-- Finitely many polynomials over an `A`-algebra `L` are defined over a finitely generated
`A`-subalgebra of `L`. -/
theorem MvPolynomial.exists_fg_forall_mem_range_map {A L σ : Type*} [CommSemiring A]
    [CommSemiring L] [Algebra A L] (s : Finset (MvPolynomial σ L)) :
    ∃ A' : Subalgebra A L, A'.FG ∧ ∀ p ∈ s, p ∈ Set.range (map (σ := σ) (algebraMap A' L)) := by
  classical
  refine ⟨Algebra.adjoin A (s.biUnion coeffs), ⟨_, rfl⟩, fun p hp ↦ ?_⟩
  rw [mem_range_map_iff_coeffs_subset, Subalgebra.setRange_algebraMap]
  exact (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem coeffs hp)).trans
    Algebra.subset_adjoin

/-- Finitely many polynomials in one variable, with coefficients in a polynomial ring over an
`A`-algebra `L`, are defined over a finitely generated `A`-subalgebra of `L`. -/
theorem Polynomial.exists_fg_forall_exists_map_map_eq {A L σ : Type*} [CommSemiring A]
    [CommSemiring L] [Algebra A L] (s : Finset (MvPolynomial σ L)[X]) :
    ∃ A' : Subalgebra A L, A'.FG ∧ ∀ p ∈ s,
      ∃ q : (MvPolynomial σ A')[X], q.map (MvPolynomial.map (algebraMap A' L)) = p := by
  classical
  obtain ⟨A', hA', h⟩ := MvPolynomial.exists_fg_forall_mem_range_map (A := A)
    (s.image (MvPolynomial.optionEquivLeft L σ).symm)
  refine ⟨A', hA', fun p hp ↦ ?_⟩
  obtain ⟨q, hq⟩ := h _ (Finset.mem_image_of_mem _ hp)
  exact ⟨MvPolynomial.optionEquivLeft A' σ q, by
    rw [← MvPolynomial.optionEquivLeft_map, hq, AlgEquiv.apply_symm_apply]⟩
