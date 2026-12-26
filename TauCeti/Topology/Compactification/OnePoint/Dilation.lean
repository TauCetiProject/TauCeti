/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.GroupTheory.GroupAction.Loxodromic

/-!
# Loxodromic dilations on the one-point compactification

Multiplication by a unit extends across infinity. Over a domain every nonidentity dilation
fixes precisely zero and infinity. On the compactified real line this gives both loxodromic
maps (nonzero integer powers of doubling) and an involution with the same fixed points.
-/

public section

namespace OnePoint

open TauCeti MulAction

variable {R : Type*} [Monoid R] [TopologicalSpace R]
  [ContinuousConstSMul Rˣ R]

/-- The action of units by left multiplication, extended to fix infinity. -/
def dilation : Rˣ →* (OnePoint R ≃ₜ OnePoint R) where
  toFun u := (Homeomorph.smul u).onePointCongr
  map_one' := by
    ext x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe x => exact congrArg ((↑) : R → OnePoint R) (one_smul Rˣ x)
  map_mul' u v := by
    ext x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe x => exact congrArg ((↑) : R → OnePoint R) (mul_smul u v x)

/-- On the original space a dilation acts by left multiplication. -/
@[simp] theorem dilation_coe (u : Rˣ) (x : R) :
    dilation u (x : OnePoint R) = ↑((u : R) * x) := by
  simp [dilation, Units.smul_def]

/-- Every dilation fixes the point at infinity. -/
@[simp] theorem dilation_infty (u : Rˣ) : dilation u ∞ = ∞ := by
  simp [dilation]

/-- The image of one determines the multiplier, so the dilation action is faithful. -/
theorem dilation_injective : Function.Injective (dilation (R := R)) := by
  intro u v h
  exact Units.ext (by simpa using DFunLike.congr_fun h (↑(1 : R) : OnePoint R))

section
variable {K : Type*} [MonoidWithZero K] [IsRightCancelMulZero K]
  [TopologicalSpace K] [ContinuousConstSMul Kˣ K]

/-- A nonidentity dilation fixes exactly zero and infinity. -/
theorem fixedBy_dilation {u : Kˣ} (hu : u ≠ 1) :
    fixedBy (OnePoint K) (dilation u) = {↑(0 : K), ∞} := by
  ext x
  induction x using OnePoint.rec with
  | infty => exact iff_of_true (dilation_infty u) (by simp)
  | coe x =>
    change dilation u (x : OnePoint K) = ↑x ↔ _
    by_cases hx : x = 0
    · simp [hx]
    · simp [mul_eq_right₀ hx, hx, show (u : K) ≠ 1 from fun h => hu (Units.ext h)]

/-- The order of the multiplier detects loxodromic dilations. -/
theorem isLoxodromic_dilation_iff (u : Kˣ) :
    IsLoxodromic (OnePoint K) (dilation u) ↔ orderOf u = 0 := by
  rw [isLoxodromic_def, orderOf_injective dilation dilation_injective]
  exact ⟨And.left, fun h => ⟨h, _, _, coe_ne_infty _, fixedBy_dilation (by
    rintro rfl
    simp at h)⟩⟩

end

/-- Every nonzero integer power of doubling is loxodromic on the compactified real line. -/
theorem isLoxodromic_dilation_two_zpow {n : ℤ} (hn : n ≠ 0) :
    IsLoxodromic (OnePoint ℝ) (dilation ((Units.mk0 (2 : ℝ) two_ne_zero) ^ n)) := by
  rw [isLoxodromic_dilation_iff, orderOf_zpow' _ hn, ← orderOf_units]
  have h : orderOf (2 : ℝ) = 0 := orderOf_abs_ne_one (by norm_num)
  simp [h]

/-- Reflection has two fixed points but has order two, so it is not loxodromic. -/
theorem dilation_neg_one :
    fixedBy (OnePoint ℝ) (dilation (-1 : ℝˣ)) = {↑(0 : ℝ), ∞} ∧
      orderOf (dilation (-1 : ℝˣ)) = 2 ∧
      ¬ IsLoxodromic (OnePoint ℝ) (dilation (-1 : ℝˣ)) := by
  have h : orderOf (-1 : ℝˣ) = 2 := by simp [Units.orderOf_neg_one, ringChar.eq_zero]
  rw [orderOf_injective dilation dilation_injective, isLoxodromic_dilation_iff, h]
  exact ⟨fixedBy_dilation (by rintro e; simp [e] at h), rfl, two_ne_zero⟩

end OnePoint
