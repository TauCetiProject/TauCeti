/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FiniteType

import Mathlib.Algebra.MvPolynomial.Supported

/-!
# Polynomial algebras of finite type

A polynomial algebra over a nontrivial commutative semiring is of finite type exactly when it has
finitely many variables.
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
