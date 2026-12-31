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
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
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

/-- The invertible diagonal matrix with entries `exp (s i)`. -/
private noncomputable def expDiagonal (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} (s : Fin n → ℝ) :
    GL (Fin n) 𝕜 :=
  GeneralLinearGroup.diagonal fun i ↦
    Units.mk0 ((Real.exp (s i) : ℝ) : 𝕜) (RCLike.ofReal_ne_zero.2 (Real.exp_pos _).ne')

private theorem coe_expDiagonal (s : Fin n → ℝ) :
    (expDiagonal 𝕜 s : Matrix (Fin n) (Fin n) 𝕜) = diagonal fun i ↦ ((Real.exp (s i) : ℝ) : 𝕜) := by
  rw [expDiagonal, GeneralLinearGroup.coe_diagonal_apply]
  simp only [Units.val_mk0]

private theorem expDiagonal_neg (s : Fin n → ℝ) : (expDiagonal 𝕜 s)⁻¹ = expDiagonal 𝕜 (-s) := by
  refine Units.ext ?_
  have h : (expDiagonal 𝕜 s : Matrix (Fin n) (Fin n) 𝕜) = _ := coe_expDiagonal s
  rw [coe_inv_of_coe_eq_diagonal h, coe_expDiagonal]
  congr 1
  ext i
  simp [Real.exp_neg]

private theorem expDiagonal_nsmul (m : ℕ) (s : Fin n → ℝ) :
    expDiagonal 𝕜 (m • s) = expDiagonal 𝕜 s ^ m := by
  refine Units.ext ?_
  rw [Units.val_pow_eq_pow_val, coe_expDiagonal, coe_expDiagonal, diagonal_pow]
  congr 1
  ext i
  simp [Real.exp_natCast_mul]

private theorem continuous_expDiagonal : Continuous (expDiagonal 𝕜 (n := n)) := by
  have h : Continuous fun s : Fin n → ℝ ↦
      (diagonal fun i ↦ ((Real.exp (s i) : ℝ) : 𝕜) : Matrix (Fin n) (Fin n) 𝕜) := by fun_prop
  refine Units.continuous_iff.2 ⟨h.congr fun s ↦ (coe_expDiagonal s).symm,
    (h.comp continuous_neg).congr fun s ↦ ?_⟩
  rw [Function.comp_apply, expDiagonal_neg, coe_expDiagonal]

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
  rw [← expDiagonal_neg, Pi.neg_apply] at h₂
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

/-- **Every height on `GLₙ(ℝ)` or `GLₙ(ℂ)` is polynomially dominated by the standard height**
`1 + ‖x‖ + ‖x⁻¹‖`. -/
theorem hasModerateGrowth_generalLinearGroup (H : GroupHeight (GL (Fin n) 𝕜)) :
    HasModerateGrowth (fun x : GL (Fin n) 𝕜 ↦ 1 + ‖(x : Matrix (Fin n) (Fin n) 𝕜)‖ +
      ‖(↑x⁻¹ : Matrix (Fin n) (Fin n) 𝕜)‖) H := by
  -- the standard height is one, so that multiplication by unitary matrices changes it little
  let N := ofMonoidHom (Units.coeHom (Matrix (Fin n) (Fin n) 𝕜)) Units.continuous_val
  have hN (x : GL (Fin n) 𝕜) : N x = 1 + ‖(x : Matrix (Fin n) (Fin n) 𝕜)‖ +
      ‖(↑x⁻¹ : Matrix (Fin n) (Fin n) 𝕜)‖ := ofMonoidHom_apply _ _ x
  simp only [← hN]
  obtain ⟨C, hC, hpow⟩ := H.exists_forall_mem_pow_le
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (-1 : ℝ)) (b := 1)).image
      (continuous_expDiagonal (𝕜 := 𝕜) (n := n)))
  obtain ⟨C₁, hC₁, h₁⟩ := H.exists_forall_mem_mul_le
    GeneralLinearGroup.isCompact_unitarySubgroup
  obtain ⟨C₂, hC₂, h₂⟩ := N.exists_forall_mem_mul_le
    GeneralLinearGroup.isCompact_unitarySubgroup
  have hC0 := zero_lt_one.trans_le hC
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
  -- `a` is the `m`-th power of a matrix in a fixed compact set
  let m : ℕ := ⌊Real.log (N a)⌋₊ + 1
  have hm : Real.log (N a) < m := by exact_mod_cast Nat.lt_floor_add_one _
  have hm0 : (0 : ℝ) < m := by positivity
  have hs : expDiagonal 𝕜 ((m : ℝ)⁻¹ • s) ^ m = a := by
    rw [← expDiagonal_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hm0.ne']
  have hHpow : H a ≤ C ^ (m + 1) := by
    rw [← hs]
    refine hpow _ ⟨_, fun i _ ↦ abs_le.1 ?_, rfl⟩ m
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hm0, inv_mul_le_one₀ hm0]
    exact ((abs_le_log_expDiagonal s i).trans_eq (by rw [hN])).trans hm.le
  have hlog : C ^ (m + 1) ≤ C ^ 2 * N a ^ Real.log C := by
    have hfloor : (m : ℝ) + 1 ≤ 2 + Real.log (N a) := by
      have := Nat.floor_le (Real.log_nonneg (N.one_le a))
      push_cast [m]
      linarith
    calc C ^ (m + 1) = C ^ ((m : ℝ) + 1) := by exact_mod_cast (Real.rpow_natCast C (m + 1)).symm
      _ ≤ C ^ (2 + Real.log (N a)) := Real.rpow_le_rpow_of_exponent_le hC hfloor
      _ = _ := by
          rw [Real.rpow_add hC0, Real.rpow_two, Real.rpow_def_of_pos hC0,
            Real.rpow_def_of_pos (N.pos a), mul_comm (Real.log C)]
  rw [Real.norm_of_nonneg (H.nonneg _)]
  calc H (k₁ * a * k₂) ≤ C₁ * C₁ * (C ^ 2 * N a ^ Real.log C) :=
        hHa.trans (by gcongr; exact hHpow.trans hlog)
    _ ≤ C₁ * C₁ * (C ^ 2 * (C₂ * C₂ * N (k₁ * a * k₂)) ^ Real.log C) := by
        gcongr
        exacts [N.nonneg a, Real.log_nonneg hC]
    _ = _ := by
        rw [Real.mul_rpow (by positivity) (N.nonneg _)]
        ring

end TauCeti.GroupHeight
