/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import TauCeti.Analysis.Matrix.Exponential.Unitary.GroupOf
public import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact
import Mathlib.Analysis.Analytic.Uniqueness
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
(`Matrix.unitaryGroupOf.commute_cartanHomeomorph_symm_apply_fst`,
`Matrix.unitaryGroupOf.commute_cartanHomeomorph_symm_apply_snd`). Hence both factors
preserve any block-diagonal centralizer
`TauCeti.Fock.blockDiagonalSubalgebra ε'`, yielding a real-analytic path from `1` to `g` inside
`TauCeti.Fock.unitaryGroup ε` staying in `TauCeti.Fock.blockDiagonalSubalgebra ε'`
(`TauCeti.DiscreteSeries.exists_analytic_path`).

## Main results

* `TauCeti.DiscreteSeries.exists_maxCompact_mul_posDef`: every `g ∈ TauCeti.Fock.unitaryGroup ε`
  factors as `g = k * z` with `k ∈ TauCeti.Fock.maxCompact ε` and `z ∈ TauCeti.Fock.unitaryGroup ε`
  positive definite.
* `TauCeti.DiscreteSeries.exists_eq_expU_mul_expU`: every `g ∈ TauCeti.Fock.unitaryGroup ε` is a
  product `TauCeti.expU X * TauCeti.expU Y` of two exponentials from
  `Matrix.unitaryLieAlgebraOf (TauCeti.Fock.signMatrix ε)`.
* `TauCeti.DiscreteSeries.exists_analytic_path`: for arbitrary sign vectors `ε, ε' : n → ℤˣ`,
  every `g ∈ TauCeti.Fock.unitaryGroup ε` in `TauCeti.Fock.blockDiagonalSubalgebra ε'` is joined
  to `1` by a real-analytic path in `TauCeti.Fock.unitaryGroup ε` staying inside
  `TauCeti.Fock.blockDiagonalSubalgebra ε'`; `TauCeti.DiscreteSeries.exists_entrywise_analytic_path`
  is the same with each entry of the path real-analytic.
* `TauCeti.DiscreteSeries.eq_of_analyticAt_of_eventually_eq`: two functions of the entries that
  are real-analytic at every point of `TauCeti.Fock.unitaryGroup ε` and agree near `1` in the
  group agree on the whole group.

## Provenance

Adapted from `New.exists_eq_expU_mul_expU` and `New.exists_analytic_path`
(`src/Lib/DiscreteSeries/Holomorphic/HighestVectorExtension.lean`) of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), generalized to arbitrary sign partitions `ε'` via the explicit
Cartan factors of `Matrix.unitaryGroupOf.cartanHomeomorph`. The identity theorem is adapted
from `New.USign.eq_of_analyticAt_of_eventually_eq` in
`src/Lib/DiscreteSeries/Holomorphic/ModelFunction.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

namespace TauCeti.DiscreteSeries

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every element `g ∈ TauCeti.Fock.unitaryGroup ε` admits a polar decomposition `g = k * z` with
`k ∈ TauCeti.Fock.maxCompact ε` and `z ∈ TauCeti.Fock.unitaryGroup ε` positive definite. -/
theorem exists_maxCompact_mul_posDef {ε : n → ℤˣ} (g : TauCeti.Fock.unitaryGroup ε) :
    ∃ (k : TauCeti.Fock.maxCompact ε) (z : TauCeti.Fock.unitaryGroup ε),
      ((z : GL n ℂ) : Matrix n n ℂ).PosDef ∧
      (g : GL n ℂ) = (k : GL n ℂ) * (z : GL n ℂ) := by
  obtain ⟨k, hkU, hku, z, hzU, hzpos, hgz⟩ :=
    unitaryGroupOf.exists_unitary_mul_posDef_eq TauCeti.Fock.signMatrix_mul_signMatrix g.property
  exact ⟨⟨k, (TauCeti.Fock.mem_maxCompact_iff ε).2
    ⟨hkU, TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.2 hku⟩⟩,
    ⟨z, hzU⟩, hzpos, hgz⟩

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
  -- Both Cartan factors of `g` commute with `J'` because `g` does.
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
  have hu_comm : (u : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' :=
    TauCeti.Fock.mem_blockDiagonalSubalgebra.2
      (Matrix.unitaryGroupOf.commute_cartanHomeomorph_symm_apply_fst hJ g hJ'_sa hg_comm)
  have hY_comm : (Y : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' :=
    TauCeti.Fock.mem_blockDiagonalSubalgebra.2
      (Matrix.unitaryGroupOf.commute_cartanHomeomorph_symm_apply_snd hJ g hJ'_sa hg_comm)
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

/-- Entrywise form of `exists_analytic_path`: every `g ∈ TauCeti.Fock.unitaryGroup ε` in
`TauCeti.Fock.blockDiagonalSubalgebra ε'` is joined to `1` by a path in the group, staying in
`TauCeti.Fock.blockDiagonalSubalgebra ε'`, whose entries are real-analytic. -/
theorem exists_entrywise_analytic_path {ε ε' : n → ℤˣ} (g : TauCeti.Fock.unitaryGroup ε)
    (hg : ((g : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε') :
    ∃ c : ℝ → TauCeti.Fock.unitaryGroup ε,
      c 0 = 1 ∧ c 1 = g ∧
      (∀ (i j : n) (t : ℝ), AnalyticAt ℝ (fun s : ℝ ↦ ((c s : GL n ℂ) : Matrix n n ℂ) i j) t) ∧
      ∀ t : ℝ, ((c t : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' := by
  obtain ⟨c, hc0, hc1, hcan, hcmem⟩ := exists_analytic_path g hg
  exact ⟨c, hc0, hc1, fun i j t ↦
    ((Matrix.entryLinearMap (R := ℝ) (α := ℂ) i j).toContinuousLinearMap.analyticAt _).comp
      (hcan t), hcmem⟩

/-- **Identity theorem on `U(ε)`.** Let `f` and `f'` be functions of the entries of a matrix, with
values in a real normed space, that are real-analytic at each point of
`TauCeti.Fock.unitaryGroup ε`. If they agree near `1` in the group, they agree on the whole
group: both are analytic along the path of `exists_entrywise_analytic_path` from `1` to `g`. -/
theorem eq_of_analyticAt_of_eventually_eq {ε : n → ℤˣ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f f' : (n → n → ℂ) → F}
    (hf : ∀ g : TauCeti.Fock.unitaryGroup ε,
      AnalyticAt ℝ f fun i j ↦ ((g : GL n ℂ) : Matrix n n ℂ) i j)
    (hf' : ∀ g : TauCeti.Fock.unitaryGroup ε,
      AnalyticAt ℝ f' fun i j ↦ ((g : GL n ℂ) : Matrix n n ℂ) i j)
    (h_near : ∀ᶠ g : TauCeti.Fock.unitaryGroup ε in 𝓝 1,
      f (fun i j ↦ ((g : GL n ℂ) : Matrix n n ℂ) i j) =
        f' fun i j ↦ ((g : GL n ℂ) : Matrix n n ℂ) i j)
    (g : TauCeti.Fock.unitaryGroup ε) :
    f (fun i j ↦ ((g : GL n ℂ) : Matrix n n ℂ) i j) =
      f' fun i j ↦ ((g : GL n ℂ) : Matrix n n ℂ) i j := by
  obtain ⟨c, hc_zero, hc_one, hc_entry, -⟩ :=
    exists_entrywise_analytic_path (ε' := 1) g (by simp)
  have hc_cont : Continuous c :=
    (Matrix.unitaryGroupOf.isClosedEmbedding_val TauCeti.Fock.isUnit_signMatrix).continuous_iff.mpr
      (continuous_matrix fun i j ↦ continuous_iff_continuousAt.2 fun t ↦
        (hc_entry i j t).continuousAt)
  have h_comp {q : (n → n → ℂ) → F} (hq : ∀ g : TauCeti.Fock.unitaryGroup ε,
      AnalyticAt ℝ q fun i j ↦ ((g : GL n ℂ) : Matrix n n ℂ) i j) :
      AnalyticOnNhd ℝ (fun t : ℝ ↦ q fun i j ↦ ((c t : GL n ℂ) : Matrix n n ℂ) i j) Set.univ :=
    fun t _ ↦ (hq (c t)).comp (f := fun s i j ↦ ((c s : GL n ℂ) : Matrix n n ℂ) i j)
      (AnalyticAt.pi fun i ↦ AnalyticAt.pi fun j ↦ hc_entry i j t)
  have h_path := AnalyticOnNhd.eq_of_eventuallyEq (h_comp hf) (h_comp hf') (z₀ := 0)
    ((hc_cont.tendsto' 0 1 hc_zero).eventually h_near)
  simpa [hc_one] using congrFun h_path 1

end TauCeti.DiscreteSeries
