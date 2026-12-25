/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.RingTheory.Henselian.IntegrallyClosed
import TauCeti.RingTheory.MvPolynomial.Evaluation.Valuation
import TauCeti.Topology.Algebra.Valued.NormedValued

/-!
# Simultaneous attainment of polynomial Gauss norms

A finite family of polynomials over a separably closed ultrametric normed field admits one point
of the closed unit polydisc at which each polynomial attains its unit Gauss norm. The point can
be chosen in the coefficient field itself, even if it is not complete. In particular this applies
over the algebraic closure of `ℚ_[p]` without passing to the completed algebraic closure.

This is the normed form of `Valuation.exists_val_coeff_le_val_eval`, which holds over every valued
field with infinite residue field: the residue field of a separably closed valued field is
separably closed, hence infinite.

This is a finite-family form of the unit-polydisc maximum principle; see Bosch, Güntzer and
Remmert, *Non-Archimedean Analysis*, §5.1.4.
-/

public section

open MvPolynomial

namespace Finset

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [IsSepClosed K]

/-- A finite family of multivariate polynomials over a separably closed ultrametric field
has a common point on the closed unit polydisc at which every evaluation dominates all
coefficient norms of its polynomial. The coefficient field need not be complete. -/
theorem exists_forall_norm_coeff_le_norm_eval {σ ι : Type*} (s : Finset ι)
    (P : ι → MvPolynomial σ K) :
    ∃ x : σ → K, (∀ j, ‖x j‖ ≤ 1) ∧ ∀ i ∈ s, ∀ d, ‖(P i).coeff d‖ ≤ ‖eval x (P i)‖ := by
  let v := NormedField.valuation (K := K)
  have := TauCeti.isSepClosed_residueField_of_isIntegrallyClosed (R := v.valuationSubring) K
  obtain ⟨y, hy⟩ := v.exists_val_coeff_le_val_eval fun i : s ↦ P i
  refine ⟨algebraMap v.valuationSubring K ∘ y,
    fun j ↦ (Valuation.valuationSubring.integers v).norm_algebraMap_le_one (y j), fun i hi d ↦ ?_⟩
  simpa only [v, NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnNorm] using hy ⟨i, hi⟩ d

end Finset
