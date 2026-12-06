/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import TauCeti.Analysis.Matrix.Exponential.UnitaryGroupOf
public import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Polar
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary

/-!
# Exponential factorization and real-analytic paths in `U(ε)`

Let `n` be a finite index type and `ε, ε' : n → ℤˣ` sign vectors. Combining the polar
decomposition `Matrix.unitaryGroupOf.cartanHomeomorph` with exponential surjectivity
onto the maximal compact subgroup (`TauCeti.Fock.exists_expU_eq_maxCompact`), every element of
`TauCeti.Fock.unitaryGroup ε` factors as a product `TauCeti.expU X * TauCeti.expU Y` of two
exponentials (`TauCeti.DiscreteSeries.exists_eq_expU_mul_expU`).

Furthermore, the two Cartan factors of `g` are its polar unitary factor and `log √(g⋆ g)`, so
both commute with whatever self-adjoint matrix `g` commutes with
(`Units.polarUnitary_mul_eq_mul_polarUnitary`, `IsSelfAdjoint.commute_cfc`). Hence both factors
preserve any block-diagonal centralizer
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
Copyright 2026 Anthropic, PBC), generalized to arbitrary sign partitions `ε'` via the explicit
Cartan factors of `Matrix.unitaryGroupOf.cartanHomeomorph`.
-/

public section

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace TauCeti.DiscreteSeries

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem exists_eq_expU_mul_expU_of_mem {ε ε' : n → ℤˣ} (g : TauCeti.Fock.unitaryGroup ε)
    (hg : ((g : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε') :
    ∃ X Y : Matrix.unitaryLieAlgebraOf (TauCeti.Fock.signMatrix ε),
      g = TauCeti.expU X * TauCeti.expU Y ∧
      (X : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' ∧
      (Y : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' := by
  let J' : Matrix n n ℂ := TauCeti.Fock.signMatrix ε'
  have hJ'_sa : IsSelfAdjoint J' := by
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose]
    exact TauCeti.Fock.conjTranspose_signMatrix
  have hg_comm : Commute ((g : GL n ℂ) : Matrix n n ℂ) J' :=
    TauCeti.Fock.mem_blockDiagonalSubalgebra.1 hg
  -- The Cartan factors of `g` are its polar unitary factor and `log √(g⋆ g)`, and both commute
  -- with `J'` because `g` does.
  have hJ : TauCeti.Fock.signMatrix ε * TauCeti.Fock.signMatrix ε = 1 :=
    TauCeti.Fock.signMatrix_mul_signMatrix
  let p := (Matrix.unitaryGroupOf.cartanHomeomorph hJ).symm g
  let u : Matrix.unitaryGroup n ℂ := p.fst.val
  let Y : selfAdjoint (Matrix n n ℂ) := p.snd.val
  have hu : Unitary.toUnits u ∈ Matrix.unitaryGroupOf (TauCeti.Fock.signMatrix ε) := p.fst.property
  have hY : TauCeti.Fock.signMatrix ε * (Y : Matrix n n ℂ) +
      (Y : Matrix n n ℂ) * TauCeti.Fock.signMatrix ε = 0 := p.snd.property
  have hmul : ((g : GL n ℂ) : Matrix n n ℂ) =
      (u : Matrix n n ℂ) * NormedSpace.exp (Y : Matrix n n ℂ) := by
    have h := Matrix.unitaryGroupOf.val_cartanHomeomorph_apply hJ p
    rw [Homeomorph.apply_symm_apply] at h
    exact h
  have hu_comm : (u : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' := by
    have hu_eq : (u : Matrix n n ℂ) = ((g : GL n ℂ).polarUnitary : Matrix n n ℂ) :=
      congrArg Subtype.val (Matrix.unitaryGroupOf.coe_cartanHomeomorph_symm_apply_fst hJ g)
    rw [TauCeti.Fock.mem_blockDiagonalSubalgebra, hu_eq]
    exact Units.polarUnitary_mul_eq_mul_polarUnitary _ hJ'_sa hJ'_sa hg_comm.eq
  have hY_comm : (Y : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' := by
    have hss : Commute (star ((g : GL n ℂ) : Matrix n n ℂ) * (g : GL n ℂ)) J' :=
      (by simpa [hJ'_sa.star_eq] using hg_comm.star_star : Commute _ J').mul_left hg_comm
    have hsqrt : Commute (CFC.sqrt (star ((g : GL n ℂ) : Matrix n n ℂ) * (g : GL n ℂ))) J' := by
      rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ _ (star_mul_self_nonneg _)]
      exact IsSelfAdjoint.commute_cfc (IsSelfAdjoint.star_mul_self _) hss _
    rw [TauCeti.Fock.mem_blockDiagonalSubalgebra,
      Matrix.unitaryGroupOf.coe_cartanHomeomorph_symm_apply_snd hJ g, CFC.log]
    exact IsSelfAdjoint.commute_cfc (CFC.sqrt_nonneg _).isSelfAdjoint hsqrt _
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
