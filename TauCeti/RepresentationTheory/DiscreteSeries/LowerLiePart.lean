/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import TauCeti.Algebra.Lie.Unitary.Form
public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import TauCeti.Analysis.Matrix.Exponential.UnitaryGroupOf
public import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact
public import TauCeti.Topology.Algebra.Module.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Polar
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary

/-!
# The lower Lie part, exponential surjectivity, and analytic paths for `U(ε)`

Let `n` be a finite index type, `ε, ε' : n → ℤˣ` sign vectors and `o : n → ℤ` an ordering
of the indices. The lower Lie part `lowerLiePart ε ε' o c` is a real-linear map from complex
matrices into the unitary Lie algebra `𝔲(J)` of `J = TauCeti.Fock.signMatrix ε`: it takes the
part of a matrix strictly below the diagonal for `o` inside the blocks of `ε'`, adds `c` times
its diagonal, and sends the result into `𝔲(J)` by `N ↦ N - J Nᴴ J`, which is twice the
projection onto `𝔲(J)` along the `J`-Hermitian matrices. It is built from the entry masks
`Matrix.entryMask` of `TauCeti/Topology/Algebra/Module/Matrix.lean`.

These are the real Lie algebra directions of an exponential chart for the coefficient of a
highest vector: the opposite root directions inside the blocks of `ε'` (the `E_ab` with
`ε' a = ε' b` and `o a < o b`) annihilate the highest vector, so among the
`ε'`-block-diagonal directions only the strictly lower part inside the blocks and the
diagonal contribute to the derivative of that coefficient.

## Main definitions and results

* `TauCeti.DiscreteSeries.lowerMask ε' o`: the part of a matrix strictly below the
  diagonal for the order `o`, inside the blocks of `ε'`.
* `TauCeti.DiscreteSeries.lowerLiePart ε ε' o c`: the real linear map
  `X ↦ N - J Nᴴ J`, where `J = TauCeti.Fock.signMatrix ε` and `N` is
  `lowerMask ε' o X` plus `c` times the diagonal of `X`; its values lie in the unitary
  Lie algebra `Matrix.unitaryLieAlgebraOf J`
  (`TauCeti.DiscreteSeries.lowerLiePart_mem_unitaryLieAlgebraOf`).
* `TauCeti.DiscreteSeries.exists_expU_eq_maxCompact`: every element of the maximal compact
  subgroup `TauCeti.Fock.maxCompact ε` is `TauCeti.expU X` for a block-diagonal `X ∈ 𝔲(J)`.
* `TauCeti.DiscreteSeries.exists_eq_expU_mul_expU`: every element of `TauCeti.Fock.unitaryGroup ε`
  is a product `TauCeti.expU X * TauCeti.expU Y` of two exponentials.
* `TauCeti.DiscreteSeries.exists_analytic_path`: for `ε' = 1 ∨ ε' = ε`, every element of
  `TauCeti.Fock.unitaryGroup ε` in `blockDiagonalSubalgebra ε'` is joined to `1` by a
  real-analytic path in `TauCeti.Fock.unitaryGroup ε` staying inside `blockDiagonalSubalgebra ε'`.

## Provenance

Adapted from `New.lowerMask`, `New.lowerLiePart`, `New.lowerLiePart_mem_unitaryLie`,
`New.exists_expU_eq_maxCompactU`, `New.exists_eq_expU_mul_expU`, and `New.exists_analytic_path`
(`src/Lib/DiscreteSeries/Holomorphic/HighestVectorExtension.lean`) of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), using `Matrix.unitaryLieAlgebraOf`, `TauCeti.expU`,
`TauCeti.Fock.maxCompact`, `TauCeti.Fock.blockDiagonalSubalgebra`, and
`Matrix.unitaryGroupOf.existsUnique_unitary_mul_exp`.
-/

public section

open Matrix ContinuousLinearMap
open scoped Matrix.Norms.L2Operator

namespace TauCeti.DiscreteSeries

variable {n : Type*}

/-- The part of a matrix strictly below the diagonal for the order `o`, inside the
blocks of `ε'`: it keeps the entry `(i, j)` when `o j < o i` and `ε' i = ε' j`. -/
noncomputable def lowerMask (ε' : n → ℤˣ) (o : n → ℤ) : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
  entryMask fun i j ↦ o j < o i ∧ ε' i = ε' j

@[simp]
theorem lowerMask_apply (ε' : n → ℤˣ) (o : n → ℤ) (Z : Matrix n n ℂ) (i j : n) :
    lowerMask ε' o Z i j = if o j < o i ∧ ε' i = ε' j then Z i j else 0 := by
  simp [lowerMask]

/-! ### The lower Lie part -/

variable [Fintype n] [DecidableEq n]

/-- The real linear map `X ↦ N - J Nᴴ J` on complex matrices, where
`J = TauCeti.Fock.signMatrix ε` and `N` is `lowerMask ε' o X` plus `c` times the
diagonal of `X`. -/
noncomputable def lowerLiePart (ε ε' : n → ℤˣ) (o : n → ℤ) (c : ℂ) :
    Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  (1 - mulLeftRight ℝ (Matrix n n ℂ) (TauCeti.Fock.signMatrix ε)
      (TauCeti.Fock.signMatrix ε) * starL' (A := Matrix n n ℂ) ℝ) *
    (lowerMask ε' o + c • Matrix.entryMask (R := ℂ) Eq).restrictScalars ℝ

/-- The lower Lie part of `Z` is `N - J Nᴴ J`, where `J = TauCeti.Fock.signMatrix ε` and
`N = lowerMask ε' o Z + c • Matrix.entryMask Eq Z`. -/
theorem lowerLiePart_apply (ε ε' : n → ℤˣ) (o : n → ℤ) (c : ℂ) (Z : Matrix n n ℂ) :
    lowerLiePart ε ε' o c Z
      = (lowerMask ε' o Z + c • Matrix.entryMask (R := ℂ) Eq Z)
        - TauCeti.Fock.signMatrix ε
          * (lowerMask ε' o Z + c • Matrix.entryMask (R := ℂ) Eq Z)ᴴ
          * TauCeti.Fock.signMatrix ε := by
  simp [lowerLiePart, starL'_apply, Matrix.star_eq_conjTranspose]

/-- The values of `lowerLiePart` lie in the unitary Lie algebra of `U(diag ε)`. -/
theorem lowerLiePart_mem_unitaryLieAlgebraOf (ε ε' : n → ℤˣ) (o : n → ℤ) (c : ℂ)
    (Z : Matrix n n ℂ) :
    lowerLiePart ε ε' o c Z ∈ Matrix.unitaryLieAlgebraOf (TauCeti.Fock.signMatrix ε) :=
  lowerLiePart_apply ε ε' o c Z ▸ sub_mul_conjTranspose_mul_mem_unitaryLieAlgebraOf
    TauCeti.Fock.conjTranspose_signMatrix TauCeti.Fock.signMatrix_mul_signMatrix _

/-! ### Exponential surjectivity and analytic paths in `U(ε)` -/

/-- Every `k ∈ TauCeti.Fock.maxCompact ε` is `TauCeti.expU X` for some
`X ∈ Matrix.unitaryLieAlgebraOf (TauCeti.Fock.signMatrix ε)` lying in
`TauCeti.Fock.blockDiagonalSubalgebra ε`. -/
theorem exists_expU_eq_maxCompact {ε : n → ℤˣ} (k : TauCeti.Fock.maxCompact ε) :
    ∃ X : Matrix.unitaryLieAlgebraOf (TauCeti.Fock.signMatrix ε),
      TauCeti.expU X = ⟨k.1, ((TauCeti.Fock.mem_maxCompact_iff ε).1 k.2).1⟩ ∧
        (X : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε := by
  let J : Matrix n n ℂ := TauCeti.Fock.signMatrix ε
  let A : Matrix n n ℂ := (k.1 : Matrix n n ℂ)
  let L : Matrix n n ℂ := cfc (fun z : ℂ ↦ (z.arg : ℂ) * Complex.I) A
  have hk := (TauCeti.Fock.mem_maxCompact_iff ε).1 k.2
  have h_unitary : A ∈ Matrix.unitaryGroup n ℂ :=
    TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 hk.2
  have h_comm : Commute A J := by
    have hA_J : Aᴴ * J * A = J := by
      simpa [A, J, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroupOf_iff.1 hk.1
    have hA_mul : A * Aᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.1 h_unitary).2
    calc A * J = A * (Aᴴ * J * A) := by rw [hA_J]
      _ = (A * Aᴴ) * J * A := by simp only [Matrix.mul_assoc]
      _ = J * A := by rw [hA_mul, Matrix.one_mul]
  have h_comm_star : Commute (star A) J := by
    have h := h_comm.star_star
    simpa [J, Matrix.star_eq_conjTranspose, TauCeti.Fock.conjTranspose_signMatrix] using h
  have h_log_comm : Commute L J := h_comm.cfc h_comm_star _
  have h_skew : Lᴴ = -L := by
    simp [L, ← Matrix.star_eq_conjTranspose, ← cfc_star, cfc_neg]
  have h_lie : L ∈ Matrix.unitaryLieAlgebraOf J := by
    rw [Matrix.mem_unitaryLieAlgebraOf_iff, h_skew, Matrix.neg_mul, h_log_comm.eq]
  have h_exp : ∀ z ∈ spectrum ℂ A, Complex.exp ((z.arg : ℂ) * Complex.I) = z := fun z hz ↦ by
    have h_norm : ‖z‖ = 1 := by simpa using spectrum.subset_circle_of_unitary h_unitary hz
    simpa [h_norm] using Complex.norm_mul_exp_arg_mul_I z
  have h_exp_log : NormedSpace.exp L = A := by
    rw [← CFC.complex_exp_eq_normedSpace_exp,
      ← cfc_comp' (hf := (Matrix.finite_spectrum A).continuousOn _) Complex.exp,
      cfc_congr h_exp, cfc_id' ℂ A]
  exact ⟨⟨L, h_lie⟩, Subtype.ext (Units.ext (by simpa [TauCeti.coe_expU] using h_exp_log)),
    TauCeti.Fock.mem_blockDiagonalSubalgebra.2 h_log_comm⟩

/-- Every element of `TauCeti.Fock.unitaryGroup ε` is a product `expU X * expU Y` of two
exponentials from `Matrix.unitaryLieAlgebraOf (TauCeti.Fock.signMatrix ε)`. -/
theorem exists_eq_expU_mul_expU {ε : n → ℤˣ} (g : TauCeti.Fock.unitaryGroup ε) :
    ∃ X Y : Matrix.unitaryLieAlgebraOf (TauCeti.Fock.signMatrix ε),
      g = TauCeti.expU X * TauCeti.expU Y := by
  obtain ⟨⟨⟨u, hu⟩, ⟨Y, hY⟩⟩, hmul, -⟩ :=
    Matrix.unitaryGroupOf.existsUnique_unitary_mul_exp
      (J := TauCeti.Fock.signMatrix ε) TauCeti.Fock.signMatrix_mul_signMatrix g
  let k : TauCeti.Fock.maxCompact ε :=
    ⟨Unitary.toUnits u, (TauCeti.Fock.mem_maxCompact_iff ε).2
      ⟨hu, TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.2 (by simp)⟩⟩
  obtain ⟨X, hX, -⟩ := exists_expU_eq_maxCompact k
  have hY_lie : (Y : Matrix n n ℂ) ∈ Matrix.unitaryLieAlgebraOf (TauCeti.Fock.signMatrix ε) := by
    rw [Matrix.mem_unitaryLieAlgebraOf_iff, ← Matrix.star_eq_conjTranspose, Y.property.star_eq]
    exact eq_neg_of_add_eq_zero_right hY
  refine ⟨X, ⟨Y, hY_lie⟩, Subtype.ext (Units.ext ?_)⟩
  have hX_val : ((TauCeti.expU X : GL n ℂ) : Matrix n n ℂ) = (u : Matrix n n ℂ) := by
    simpa [k] using
      congrArg (fun z : TauCeti.Fock.unitaryGroup ε ↦ ((z : GL n ℂ) : Matrix n n ℂ)) hX
  rw [Subgroup.coe_mul, Units.val_mul, hX_val, TauCeti.coe_expU]
  exact hmul

/-- For `ε' = 1 ∨ ε' = ε`, every element of `TauCeti.Fock.unitaryGroup ε` lying in
`TauCeti.Fock.blockDiagonalSubalgebra ε'` is joined to `1` by a real-analytic path in
`TauCeti.Fock.unitaryGroup ε` staying inside `TauCeti.Fock.blockDiagonalSubalgebra ε'`. -/
theorem exists_analytic_path {ε ε' : n → ℤˣ} (hε : ε' = 1 ∨ ε' = ε)
    (g : TauCeti.Fock.unitaryGroup ε)
    (hg : ((g : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε') :
    ∃ c : ℝ → TauCeti.Fock.unitaryGroup ε,
      c 0 = 1 ∧ c 1 = g ∧
      (∀ t : ℝ, AnalyticAt ℝ (fun s : ℝ ↦ ((c s : GL n ℂ) : Matrix n n ℂ)) t) ∧
      ∀ t : ℝ, ((c t : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' := by
  have analytic (X : Matrix.unitaryLieAlgebraOf (TauCeti.Fock.signMatrix ε)) (t : ℝ) :
      AnalyticAt ℝ (fun s : ℝ ↦ ((TauCeti.expU (s • X) : GL n ℂ) : Matrix n n ℂ)) t := by
    simp only [TauCeti.coe_expU, SetLike.val_smul]
    exact (NormedSpace.exp_analytic _).comp
      (f := fun s : ℝ ↦ s • (X : Matrix n n ℂ)) (by fun_prop)
  obtain rfl | rfl := hε
  · obtain ⟨X, Y, rfl⟩ := exists_eq_expU_mul_expU g
    refine ⟨fun t ↦ TauCeti.expU (t • X) * TauCeti.expU (t • Y), by simp,
      by simp, fun t ↦ ?_, fun _ ↦ by simp⟩
    simp only [Subgroup.coe_mul, Units.val_mul]
    exact (analytic X t).mul (analytic Y t)
  · have hg_unit : ((g : GL n ℂ) : Matrix n n ℂ) ∈ Matrix.unitaryGroup n ℂ := by
      let J : Matrix n n ℂ := TauCeti.Fock.signMatrix ε'
      let A : Matrix n n ℂ := ((g : GL n ℂ) : Matrix n n ℂ)
      have hcomm : Commute A J := TauCeti.Fock.mem_blockDiagonalSubalgebra.1 hg
      have hAJ : Aᴴ * J * A = J := by
        simpa [A, J, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroupOf_iff.1 g.property
      have h1 : Aᴴ * A = 1 := calc
        Aᴴ * A = Aᴴ * (J * J) * A := by rw [TauCeti.Fock.signMatrix_mul_signMatrix, Matrix.mul_one]
        _ = (Aᴴ * J) * (J * A) := by simp only [Matrix.mul_assoc]
        _ = (Aᴴ * J * A) * J := by rw [← hcomm.eq]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hAJ, TauCeti.Fock.signMatrix_mul_signMatrix]
      exact Unitary.mem_iff.2 ⟨by simpa [Matrix.star_eq_conjTranspose] using h1,
        by simpa [Matrix.star_eq_conjTranspose] using mul_eq_one_comm.1 h1⟩
    let k : TauCeti.Fock.maxCompact ε' :=
      ⟨g.1, (TauCeti.Fock.mem_maxCompact_iff ε').2
        ⟨g.2, TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.2 hg_unit⟩⟩
    obtain ⟨X, hX, hX_mem⟩ := exists_expU_eq_maxCompact k
    refine ⟨fun t ↦ TauCeti.expU (t • X), by simp, by simpa [k] using hX,
      analytic X, fun t ↦ ?_⟩
    rw [TauCeti.coe_expU, SetLike.val_smul, TauCeti.Fock.mem_blockDiagonalSubalgebra]
    exact ((TauCeti.Fock.mem_blockDiagonalSubalgebra.1 hX_mem).smul_left t).exp_left

end TauCeti.DiscreteSeries
