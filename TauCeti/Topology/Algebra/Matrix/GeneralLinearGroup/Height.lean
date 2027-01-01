/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Topology.Algebra.Group.Height
public import TauCeti.Topology.Algebra.Group.Units
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Geometry.Lie.Exponential.Units.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Heights on the real and complex general linear groups

Every height on `GLₙ(ℝ)` or `GLₙ(ℂ)` is bounded by a constant times a power of the standard height
`1 + ‖x‖ + ‖x⁻¹‖`, where `‖x‖` is the operator norm. So a function of moderate growth for some
height has moderate growth for the standard one, and a function that decreases faster than every
power of the standard height does so for every height.

The proof uses the decomposition `x = k₁ a k₂` with `k₁`, `k₂` in the unitary group and `a` diagonal
with positive entries. The matrix `a` is the `m`-th power of a diagonal matrix with entries between
`e⁻¹` and `e`, where `m` is about `log (1 + ‖x‖ + ‖x⁻¹‖)`, and a height grows at most exponentially
along powers (`TauCeti.GroupHeight.exists_forall_mem_pow_le`).

## Main results

* `TauCeti.GroupHeight.hasModerateGrowth_generalLinearGroup`: the bound for an arbitrary height.
-/

public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace TauCeti.GroupHeight

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

/-- The exponential of the real diagonal matrix with entries `s i`, as an invertible matrix. -/
private noncomputable def expDiagonal (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} (s : Fin n → ℝ) :
    GL (Fin n) 𝕜 :=
  expUnit (diagonal fun i ↦ (s i : 𝕜))

private theorem coe_expDiagonal (s : Fin n → ℝ) :
    (expDiagonal 𝕜 s : Matrix (Fin n) (Fin n) 𝕜) = diagonal fun i ↦ ((Real.exp (s i) : ℝ) : 𝕜) := by
  rw [expDiagonal, expUnit_coe, exp_diagonal]
  congr 1
  ext i
  rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]
  exact (NormedSpace.algebraMap_exp_comm (𝔸 := 𝕜) (s i)).symm

private theorem exp_le_norm_expDiagonal (s : Fin n → ℝ) (i : Fin n) :
    Real.exp (s i) ≤ ‖(expDiagonal 𝕜 s : Matrix (Fin n) (Fin n) 𝕜)‖ := by
  rw [coe_expDiagonal, l2_opNorm_diagonal]
  refine le_trans ?_ (norm_le_pi_norm _ i)
  rw [RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]

/-- The exponents of a diagonal matrix are bounded in terms of its standard height. -/
private theorem abs_le_log_expDiagonal (s : Fin n → ℝ) (i : Fin n) :
    |s i| ≤ Real.log (1 + ‖(expDiagonal 𝕜 s : Matrix (Fin n) (Fin n) 𝕜)‖ +
      ‖(↑(expDiagonal 𝕜 s)⁻¹ : Matrix (Fin n) (Fin n) 𝕜)‖) := by
  have h₁ := exp_le_norm_expDiagonal (𝕜 := 𝕜) s i
  have h₂ := exp_le_norm_expDiagonal (𝕜 := 𝕜) (-s) i
  have hneg : expDiagonal 𝕜 (-s) = (expDiagonal 𝕜 s)⁻¹ := by
    simp [expDiagonal, ← expUnit_neg, diagonal_neg]
  rw [hneg, Pi.neg_apply] at h₂
  have h₃ := norm_nonneg (expDiagonal 𝕜 s : Matrix (Fin n) (Fin n) 𝕜)
  have h₄ := norm_nonneg (↑(expDiagonal 𝕜 s)⁻¹ : Matrix (Fin n) (Fin n) 𝕜)
  rw [Real.le_log_iff_exp_le (by positivity)]
  rcases abs_choice (s i) with h | h <;> rw [h] <;> linarith

/-- Every invertible matrix is the product of two unitary matrices and, between them, a diagonal
matrix with positive entries. -/
private theorem exists_eq_mul_expDiagonal_mul (x : GL (Fin n) 𝕜) :
    ∃ k₁ ∈ unitarySubgroup (GL (Fin n) 𝕜), ∃ k₂ ∈ unitarySubgroup (GL (Fin n) 𝕜),
      ∃ s : Fin n → ℝ, x = k₁ * expDiagonal 𝕜 s * k₂ := by
  obtain ⟨d, ⟨hd, -, U, V, h⟩, -⟩ :=
    x.existsUnique_pos_antitone_and_eq_unitary_mul_diagonal_mul_unitary
  let U' := unitarySubgroupUnitsEquiv.symm U
  let V' := unitarySubgroupUnitsEquiv.symm V
  refine ⟨U', U'.property, V', V'.property, fun i ↦ Real.log (d i), Units.ext ?_⟩
  simp [h, U', V', coe_expDiagonal, Real.exp_log (hd _)]

/-- On the diagonal matrices with positive entries, a height grows at most polynomially in the
standard height: such a matrix is the `m`-th power of one in a fixed compact set, where `m` is about
the logarithm of its standard height. -/
private theorem exists_forall_expDiagonal_le (H : GroupHeight (GL (Fin n) 𝕜)) :
    ∃ C, 1 ≤ C ∧ ∀ s : Fin n → ℝ, H (expDiagonal 𝕜 s) ≤ C ^ 2 *
      (1 + ‖(expDiagonal 𝕜 s : Matrix (Fin n) (Fin n) 𝕜)‖ +
        ‖(↑(expDiagonal 𝕜 s)⁻¹ : Matrix (Fin n) (Fin n) 𝕜)‖) ^ Real.log C := by
  have hcont : Continuous (expDiagonal 𝕜 (n := n)) := continuous_expUnit.comp (by fun_prop)
  obtain ⟨C, hC, hpow⟩ := H.exists_forall_mem_pow_le
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (-1 : ℝ)) (b := 1)).image hcont)
  have hC0 := zero_lt_one.trans_le hC
  refine ⟨C, hC, fun s ↦ ?_⟩
  set y := 1 + ‖(expDiagonal 𝕜 s : Matrix (Fin n) (Fin n) 𝕜)‖ +
    ‖(↑(expDiagonal 𝕜 s)⁻¹ : Matrix (Fin n) (Fin n) 𝕜)‖ with hy
  have hy1 : 1 ≤ y := by rw [hy, add_assoc]; exact le_add_of_nonneg_right (by positivity)
  let m : ℕ := ⌊Real.log y⌋₊ + 1
  have hm : Real.log y < m := by exact_mod_cast Nat.lt_floor_add_one _
  have hm0 : (0 : ℝ) < m := by positivity
  have hs : expDiagonal 𝕜 ((1 / (m : ℝ)) • s) ^ m = expDiagonal 𝕜 s := by
    have h := expUnit_one_div_smul_pow (diagonal fun i ↦ (s i : 𝕜)) (Nat.succ_pos ⌊Real.log y⌋₊)
    rw [← diagonal_smul] at h
    simpa [m, expDiagonal, Pi.smul_def, RCLike.real_smul_eq_coe_mul] using h
  have hfloor : (m : ℝ) + 1 ≤ 2 + Real.log y := by
    have := Nat.floor_le (Real.log_nonneg hy1)
    push_cast [m]
    linarith
  calc H (expDiagonal 𝕜 s) ≤ C ^ (m + 1) := by
        rw [← hs]
        refine hpow _ ⟨_, fun i _ ↦ abs_le.1 ?_, rfl⟩ m
        rw [Pi.smul_apply, smul_eq_mul, abs_mul, one_div, abs_inv, abs_of_pos hm0,
          inv_mul_le_one₀ hm0]
        exact (abs_le_log_expDiagonal s i).trans hm.le
    _ = C ^ ((m : ℝ) + 1) := by exact_mod_cast (Real.rpow_natCast C (m + 1)).symm
    _ ≤ C ^ (2 + Real.log y) := Real.rpow_le_rpow_of_exponent_le hC hfloor
    _ = C ^ 2 * y ^ Real.log C := by
        rw [Real.rpow_add hC0, Real.rpow_two, Real.rpow_def_of_pos hC0,
          Real.rpow_def_of_pos (zero_lt_one.trans_le hy1), mul_comm (Real.log C)]

/-- The bound of `hasModerateGrowth_generalLinearGroup` for matrices indexed by `Fin n`, where the
singular values can be listed in decreasing order. -/
private theorem hasModerateGrowth_generalLinearGroup_fin (H : GroupHeight (GL (Fin n) 𝕜)) :
    HasModerateGrowth (fun x : GL (Fin n) 𝕜 ↦ 1 + ‖(x : Matrix (Fin n) (Fin n) 𝕜)‖ +
      ‖(↑x⁻¹ : Matrix (Fin n) (Fin n) 𝕜)‖) H := by
  -- the standard height is one, so that multiplication by unitary matrices changes it little
  let N := ofMonoidHom (Units.coeHom (Matrix (Fin n) (Fin n) 𝕜)) Units.continuous_val
  have hN (x : GL (Fin n) 𝕜) : N x = 1 + ‖(x : Matrix (Fin n) (Fin n) 𝕜)‖ +
      ‖(↑x⁻¹ : Matrix (Fin n) (Fin n) 𝕜)‖ := ofMonoidHom_apply _ _ x
  simp only [← hN]
  obtain ⟨C, hC, hdiag⟩ := H.exists_forall_expDiagonal_le
  obtain ⟨C₁, hC₁, h₁⟩ := H.exists_forall_mem_mul_le
    GeneralLinearGroup.isCompact_unitarySubgroup
  obtain ⟨C₂, hC₂, h₂⟩ := N.exists_forall_mem_mul_le
    GeneralLinearGroup.isCompact_unitarySubgroup
  refine hasModerateGrowth_iff.2 ⟨Real.log C, Real.log_nonneg hC,
    C₁ * C₁ * C ^ 2 * (C₂ * C₂) ^ Real.log C, by positivity, fun x ↦ ?_⟩
  obtain ⟨k₁, hk₁, k₂, hk₂, s, rfl⟩ := exists_eq_mul_expDiagonal_mul x
  set a := expDiagonal 𝕜 s
  have hHa : H (k₁ * a * k₂) ≤ C₁ * C₁ * H a := by
    rw [mul_assoc C₁]
    exact (h₁ k₂ hk₂ _).2.1.trans (mul_le_mul_of_nonneg_left (h₁ k₁ hk₁ a).1.1 hC₁.le)
  have hNa : N a ≤ C₂ * C₂ * N (k₁ * a * k₂) := by
    rw [mul_assoc C₂]
    exact (h₂ k₁ hk₁ a).1.2.trans (mul_le_mul_of_nonneg_left (h₂ k₂ hk₂ _).2.2 hC₂.le)
  rw [Real.norm_of_nonneg (H.nonneg _)]
  calc H (k₁ * a * k₂) ≤ C₁ * C₁ * (C ^ 2 * N a ^ Real.log C) :=
        hHa.trans (by gcongr; exact (hdiag s).trans_eq (by rw [hN]))
    _ ≤ C₁ * C₁ * (C ^ 2 * (C₂ * C₂ * N (k₁ * a * k₂)) ^ Real.log C) := by
        gcongr
        exacts [N.nonneg a, Real.log_nonneg hC]
    _ = _ := by
        rw [Real.mul_rpow (by positivity) (N.nonneg _)]
        ring

/-- **Every height on `GLₙ(ℝ)` or `GLₙ(ℂ)` is polynomially dominated by the standard height**
`1 + ‖x‖ + ‖x⁻¹‖`. -/
theorem hasModerateGrowth_generalLinearGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : GroupHeight (GL ι 𝕜)) :
    HasModerateGrowth (fun x : GL ι 𝕜 ↦ 1 + ‖(x : Matrix ι ι 𝕜)‖ + ‖(↑x⁻¹ : Matrix ι ι 𝕜)‖) H := by
  let e := Fintype.equivFin ι
  have h := (H.comp (e.symm.reindexGL 𝕜).toMonoidHom
    Equiv.continuous_reindexGL).hasModerateGrowth_generalLinearGroup_fin
  rw [← HasModerateGrowth.comp_surjective_iff (e.reindexGL 𝕜).surjective] at h
  convert h using 2 with x x
  · simp [← map_inv, -coe_units_inv, l2_opNorm_submatrix_equiv]
  · ext x
    simp

end TauCeti.GroupHeight
