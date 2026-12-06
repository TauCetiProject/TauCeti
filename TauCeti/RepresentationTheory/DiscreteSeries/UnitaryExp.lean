/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import TauCeti.Analysis.Matrix.Exponential.UnitaryGroupOf
public import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Polar
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary

/-!
# Exponential factorization and real-analytic paths in `U(ε)`

Let `n` be a finite index type and `ε, ε' : n → ℤˣ` sign vectors. Combining the polar
decomposition `Matrix.unitaryGroupOf.existsUnique_unitary_mul_exp` with exponential surjectivity
onto the maximal compact subgroup (`TauCeti.Fock.exists_expU_eq_maxCompact`), every element of
`TauCeti.Fock.unitaryGroup ε` factors as a product `TauCeti.expU X * TauCeti.expU Y` of two
exponentials (`TauCeti.DiscreteSeries.exists_eq_expU_mul_expU`).

Furthermore, by uniqueness of the polar decomposition and conjugation invariance under
`TauCeti.Fock.signMatrix ε'`, both factors preserve any block-diagonal centralizer
`TauCeti.Fock.blockDiagonalSubalgebra ε'`, yielding a real-analytic path from `1` to `g` inside
`TauCeti.Fock.unitaryGroup ε` staying in `TauCeti.Fock.blockDiagonalSubalgebra ε'`
(`TauCeti.DiscreteSeries.exists_analytic_path`).

## Main results

* `TauCeti.DiscreteSeries.exists_eq_expU_mul_expU`: every `g ∈ TauCeti.Fock.unitaryGroup ε` is a
  product `TauCeti.expU X * TauCeti.expU Y` of two exponentials from `𝔲(J)`.
* `TauCeti.DiscreteSeries.exists_analytic_path`: for arbitrary sign vectors `ε, ε' : n → ℤˣ`,
  every `g ∈ TauCeti.Fock.unitaryGroup ε` in `TauCeti.Fock.blockDiagonalSubalgebra ε'` is joined
  to `1` by a real-analytic path in `TauCeti.Fock.unitaryGroup ε` staying inside
  `TauCeti.Fock.blockDiagonalSubalgebra ε'`.

## Provenance

Adapted from `New.exists_eq_expU_mul_expU` and `New.exists_analytic_path`
(`src/Lib/DiscreteSeries/Holomorphic/HighestVectorExtension.lean`) of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), generalized to arbitrary sign partitions `ε'` via uniqueness of
`Matrix.unitaryGroupOf.existsUnique_unitary_mul_exp`.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace TauCeti.DiscreteSeries

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem conj_signMatrix_mem_unitaryGroupOf {ε ε' : n → ℤˣ}
    {u : Matrix.unitaryGroup n ℂ}
    (hu : Unitary.toUnits u ∈ Matrix.unitaryGroupOf (TauCeti.Fock.signMatrix ε))
    (hJ'_unit : TauCeti.Fock.signMatrix ε' ∈ Matrix.unitaryGroup n ℂ) :
    Unitary.toUnits (⟨TauCeti.Fock.signMatrix ε', hJ'_unit⟩ * u *
      ⟨TauCeti.Fock.signMatrix ε', hJ'_unit⟩) ∈
      Matrix.unitaryGroupOf (TauCeti.Fock.signMatrix ε) := by
  rw [Matrix.mem_unitaryGroupOf_iff]
  simp only [Unitary.val_toUnits_apply, Submonoid.coe_mul, star_mul]
  set J : Matrix n n ℂ := TauCeti.Fock.signMatrix ε
  set J' : Matrix n n ℂ := TauCeti.Fock.signMatrix ε'
  have hJ'_sq : J' * J' = 1 := TauCeti.Fock.signMatrix_mul_signMatrix
  have hJ'_star : star J' = J' := by
    rw [Matrix.star_eq_conjTranspose]; exact TauCeti.Fock.conjTranspose_signMatrix
  have hJJ' : Commute J J' := by
    simp only [J, J', TauCeti.Fock.signMatrix_eq_diagonal, Commute, SemiconjBy,
      Matrix.diagonal_mul_diagonal, mul_comm]
  have hJ'JJ' : J' * J * J' = J := by
    rw [hJJ'.symm.eq, Matrix.mul_assoc, hJ'_sq, Matrix.mul_one]
  have huJ : star (u : Matrix n n ℂ) * J * (u : Matrix n n ℂ) = J := by
    simpa [J] using Matrix.mem_unitaryGroupOf_iff.1 hu
  rw [hJ'_star]
  calc J' * (star (u : Matrix n n ℂ) * J') * J * (J' * (u : Matrix n n ℂ) * J')
      = J' * (star (u : Matrix n n ℂ) * (J' * J * J') * (u : Matrix n n ℂ)) * J' := by
        simp only [Matrix.mul_assoc]
    _ = J' * (star (u : Matrix n n ℂ) * J * (u : Matrix n n ℂ)) * J' := by rw [hJ'JJ']
    _ = J' * J * J' := by rw [huJ]
    _ = J := hJ'JJ'

private theorem signMatrix_conj_polar {ε ε' : n → ℤˣ} (g : TauCeti.Fock.unitaryGroup ε)
    (hg : ((g : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε')
    {u : Matrix.unitaryGroup n ℂ} {hu : Unitary.toUnits u ∈ Matrix.unitaryGroupOf
      (TauCeti.Fock.signMatrix ε)}
    {Y : selfAdjoint (Matrix n n ℂ)}
    {hY : TauCeti.Fock.signMatrix ε * (Y : Matrix n n ℂ) +
      (Y : Matrix n n ℂ) * TauCeti.Fock.signMatrix ε = 0}
    (hmul : ((g : GL n ℂ) : Matrix n n ℂ) =
      (u : Matrix n n ℂ) * NormedSpace.exp (Y : Matrix n n ℂ))
    (huniq : ∀ p : {u : Matrix.unitaryGroup n ℂ // Unitary.toUnits u ∈
        Matrix.unitaryGroupOf (TauCeti.Fock.signMatrix ε)} ×
        {X : selfAdjoint (Matrix n n ℂ) // TauCeti.Fock.signMatrix ε * (X : Matrix n n ℂ) +
          (X : Matrix n n ℂ) * TauCeti.Fock.signMatrix ε = 0},
      ((g : GL n ℂ) : Matrix n n ℂ) =
        (p.1.1 : Matrix n n ℂ) * NormedSpace.exp (p.2.1 : Matrix n n ℂ) →
      p = (⟨u, hu⟩, ⟨Y, hY⟩)) :
    (u : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' ∧
      (Y : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' := by
  set J : Matrix n n ℂ := TauCeti.Fock.signMatrix ε
  set J' : Matrix n n ℂ := TauCeti.Fock.signMatrix ε'
  have hJ'_sq : J' * J' = 1 := TauCeti.Fock.signMatrix_mul_signMatrix
  have hJ'_star : star J' = J' := by
    rw [Matrix.star_eq_conjTranspose]; exact TauCeti.Fock.conjTranspose_signMatrix
  have hJ'_unit : J' ∈ Matrix.unitaryGroup n ℂ :=
    Unitary.mem_iff.2 ⟨by rw [hJ'_star, hJ'_sq], by rw [hJ'_star, hJ'_sq]⟩
  have hJJ' : Commute J J' := by
    simp only [J, J', TauCeti.Fock.signMatrix_eq_diagonal, Commute, SemiconjBy,
      Matrix.diagonal_mul_diagonal, mul_comm]
  let u' : Matrix.unitaryGroup n ℂ := ⟨J', hJ'_unit⟩ * u * ⟨J', hJ'_unit⟩
  let Y' : selfAdjoint (Matrix n n ℂ) := ⟨J' * (Y : Matrix n n ℂ) * J', by
    rw [selfAdjoint.mem_iff, star_mul, star_mul, hJ'_star, Y.property.star_eq, Matrix.mul_assoc]⟩
  have hY' : J * (Y' : Matrix n n ℂ) + (Y' : Matrix n n ℂ) * J = 0 := by
    calc J * (J' * (Y : Matrix n n ℂ) * J') + (J' * (Y : Matrix n n ℂ) * J') * J
        = J' * (J * (Y : Matrix n n ℂ)) * J' + J' * ((Y : Matrix n n ℂ) * J) * J' := by
          simp only [← Matrix.mul_assoc, hJJ'.eq]
          rw [Matrix.mul_assoc (J' * (Y : Matrix n n ℂ)) J' J, hJJ'.symm.eq, ← Matrix.mul_assoc]
      _ = J' * (J * (Y : Matrix n n ℂ) + (Y : Matrix n n ℂ) * J) * J' := by
          rw [← Matrix.add_mul, ← Matrix.mul_add]
      _ = 0 := by rw [hY, Matrix.mul_zero, Matrix.zero_mul]
  let J'u : (Matrix n n ℂ)ˣ := ⟨J', J', hJ'_sq, hJ'_sq⟩
  have hexp : NormedSpace.exp (Y' : Matrix n n ℂ) =
      J' * NormedSpace.exp (Y : Matrix n n ℂ) * J' :=
    NormedSpace.exp_units_conj J'u (Y : Matrix n n ℂ)
  have hconj := huniq (⟨u', conj_signMatrix_mem_unitaryGroupOf hu hJ'_unit⟩, ⟨Y', hY'⟩) (by
    have hAg : J' * ((g : GL n ℂ) : Matrix n n ℂ) * J' = ((g : GL n ℂ) : Matrix n n ℂ) := by
      rw [← (TauCeti.Fock.mem_blockDiagonalSubalgebra.1 hg).eq, Matrix.mul_assoc, hJ'_sq,
        Matrix.mul_one]
    calc ((g : GL n ℂ) : Matrix n n ℂ)
        = J' * ((u : Matrix n n ℂ) * NormedSpace.exp (Y : Matrix n n ℂ)) * J' := by
          rw [← hmul, hAg]
      _ = (J' * (u : Matrix n n ℂ) * J') * (J' * NormedSpace.exp (Y : Matrix n n ℂ) * J') := by
          simp only [← Matrix.mul_assoc]
          rw [Matrix.mul_assoc (J' * (u : Matrix n n ℂ)) J' J', hJ'_sq, Matrix.mul_one]
      _ = (u' : Matrix n n ℂ) * NormedSpace.exp (Y' : Matrix n n ℂ) := by rw [hexp]; rfl)
  have hcomm_of (A : Matrix n n ℂ) (hA : J' * A * J' = A) :
      A ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' := by
    rw [TauCeti.Fock.mem_blockDiagonalSubalgebra]
    calc A * J' = (J' * A * J') * J' := by rw [hA]
      _ = J' * A := by rw [Matrix.mul_assoc, hJ'_sq, Matrix.mul_one]
  exact ⟨hcomm_of _ (congrArg (fun p ↦ (p.1.1 : Matrix n n ℂ)) hconj),
    hcomm_of _ (congrArg (fun p ↦ (p.2.1 : Matrix n n ℂ)) hconj)⟩

private theorem exists_eq_expU_mul_expU_of_mem {ε ε' : n → ℤˣ} (g : TauCeti.Fock.unitaryGroup ε)
    (hg : ((g : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε') :
    ∃ X Y : Matrix.unitaryLieAlgebraOf (TauCeti.Fock.signMatrix ε),
      g = TauCeti.expU X * TauCeti.expU Y ∧
      (X : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' ∧
      (Y : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' := by
  obtain ⟨⟨⟨u, hu⟩, ⟨Y, hY⟩⟩, hmul, huniq⟩ :=
    Matrix.unitaryGroupOf.existsUnique_unitary_mul_exp
      (J := TauCeti.Fock.signMatrix ε) TauCeti.Fock.signMatrix_mul_signMatrix g
  obtain ⟨hu_comm, hY_comm⟩ := signMatrix_conj_polar g hg hmul huniq
  let k : TauCeti.Fock.maxCompact ε :=
    ⟨Unitary.toUnits u, (TauCeti.Fock.mem_maxCompact_iff ε).2
      ⟨hu, TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.2 (by simp)⟩⟩
  obtain ⟨X, hX, hX_mem⟩ := TauCeti.Fock.exists_expU_eq_maxCompact k
  have hY_lie : (Y : Matrix n n ℂ) ∈ Matrix.unitaryLieAlgebraOf (TauCeti.Fock.signMatrix ε) := by
    rw [Matrix.mem_unitaryLieAlgebraOf_iff, ← Matrix.star_eq_conjTranspose, Y.property.star_eq]
    exact eq_neg_of_add_eq_zero_right hY
  refine ⟨X, ⟨Y, hY_lie⟩, Subtype.ext (Units.ext ?_), hX_mem ε' hu_comm, hY_comm⟩
  have hX_val : ((TauCeti.expU X : GL n ℂ) : Matrix n n ℂ) = (u : Matrix n n ℂ) := by
    simpa [k] using
      congrArg (fun z : TauCeti.Fock.unitaryGroup ε ↦ ((z : GL n ℂ) : Matrix n n ℂ)) hX
  rw [Subgroup.coe_mul, Units.val_mul, hX_val, TauCeti.coe_expU]
  exact hmul

/-- Every element of `TauCeti.Fock.unitaryGroup ε` is a product `expU X * expU Y` of two
exponentials from `Matrix.unitaryLieAlgebraOf (TauCeti.Fock.signMatrix ε)`. -/
theorem exists_eq_expU_mul_expU {ε : n → ℤˣ} (g : TauCeti.Fock.unitaryGroup ε) :
    ∃ X Y : Matrix.unitaryLieAlgebraOf (TauCeti.Fock.signMatrix ε),
      g = TauCeti.expU X * TauCeti.expU Y := by
  obtain ⟨X, Y, hmul, -, -⟩ := exists_eq_expU_mul_expU_of_mem (ε' := 1) g (by simp)
  exact ⟨X, Y, hmul⟩

/-- For arbitrary sign vectors `ε, ε' : n → ℤˣ`, every element of `TauCeti.Fock.unitaryGroup ε`
lying in `TauCeti.Fock.blockDiagonalSubalgebra ε'` is joined to `1` by a real-analytic path in
`TauCeti.Fock.unitaryGroup ε` staying inside `TauCeti.Fock.blockDiagonalSubalgebra ε'`. -/
theorem exists_analytic_path {ε ε' : n → ℤˣ} (g : TauCeti.Fock.unitaryGroup ε)
    (hg : ((g : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε') :
    ∃ c : ℝ → TauCeti.Fock.unitaryGroup ε,
      c 0 = 1 ∧ c 1 = g ∧
      (∀ t : ℝ, AnalyticAt ℝ (fun s : ℝ ↦ ((c s : GL n ℂ) : Matrix n n ℂ)) t) ∧
      ∀ t : ℝ, ((c t : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' := by
  obtain ⟨X, Y, rfl, hX_mem, hY_mem⟩ := exists_eq_expU_mul_expU_of_mem g hg
  have analytic (Z : Matrix.unitaryLieAlgebraOf (TauCeti.Fock.signMatrix ε)) (t : ℝ) :
      AnalyticAt ℝ (fun s : ℝ ↦ ((TauCeti.expU (s • Z) : GL n ℂ) : Matrix n n ℂ)) t := by
    simp only [TauCeti.coe_expU, SetLike.val_smul]
    exact (NormedSpace.exp_analytic _).comp
      (f := fun s : ℝ ↦ s • (Z : Matrix n n ℂ)) (by fun_prop)
  refine ⟨fun t ↦ TauCeti.expU (t • X) * TauCeti.expU (t • Y), by simp, by simp, fun t ↦ ?_,
    fun t ↦ ?_⟩
  · simp only [Subgroup.coe_mul, Units.val_mul]
    exact (analytic X t).mul (analytic Y t)
  · simp only [Subgroup.coe_mul, Units.val_mul, TauCeti.coe_expU, SetLike.val_smul,
      TauCeti.Fock.mem_blockDiagonalSubalgebra]
    exact (((TauCeti.Fock.mem_blockDiagonalSubalgebra.1 hX_mem).smul_left t).exp_left).mul_left
      (((TauCeti.Fock.mem_blockDiagonalSubalgebra.1 hY_mem).smul_left t).exp_left)

end TauCeti.DiscreteSeries
