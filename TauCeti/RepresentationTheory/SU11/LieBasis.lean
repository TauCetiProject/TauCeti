/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU11.ImaginaryAngle
public import TauCeti.Algebra.Lie.Unitary.Form
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FinCases

/-!
# Infinitesimal generators of SU(1,1)

The real boost, imaginary boost and rotation give a real basis of the traceless
infinitesimal isometries of the form with Gram matrix `diag(1, -1)`. The sign in
`⁅lieB₁, lieB₂⁆ = -lieB₃` distinguishes the noncompact real form from the compact one.
The tangents fix the normalization for differentiating representations along these curves.

The conventions follow Vilenkin and Klimyk, *Representation of Lie Groups and Special
Functions*, vol. 1, §6.1.2 (1)–(6).
-/

public section

open Matrix Complex

namespace TauCeti.SU11

noncomputable section

/-- Generator of the real boost. -/
def lieB₁ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1 / 2; 1 / 2, 0]

/-- Generator of the imaginary boost. -/
def lieB₂ : Matrix (Fin 2) (Fin 2) ℂ := !![0, I / 2; -I / 2, 0]

/-- Generator of the diagonal rotation, with half-angle parametrization. -/
def lieB₃ : Matrix (Fin 2) (Fin 2) ℂ := !![I / 2, 0; 0, -I / 2]

theorem lieB₁_def : lieB₁ = !![0, 1 / 2; 1 / 2, 0] := (rfl)

theorem lieB₂_def : lieB₂ = !![0, I / 2; -I / 2, 0] := (rfl)

theorem lieB₃_def : lieB₃ = !![I / 2, 0; 0, -I / 2] := (rfl)

/-- The bracket of the two boosts is the negative rotation generator. -/
@[simp]
theorem lie_lieB₁_lieB₂ : ⁅lieB₁, lieB₂⁆ = -lieB₃ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Ring.lie_def, lieB₁, lieB₂, lieB₃] <;> ring

/-- The imaginary boost bracketed with the rotation gives the real boost. -/
@[simp]
theorem lie_lieB₂_lieB₃ : ⁅lieB₂, lieB₃⁆ = lieB₁ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Ring.lie_def, lieB₁, lieB₂, lieB₃] <;>
    linear_combination (norm := ring) -I_sq / 2

/-- The rotation bracketed with the real boost gives the imaginary boost. -/
@[simp]
theorem lie_lieB₃_lieB₁ : ⁅lieB₃, lieB₁⁆ = lieB₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Ring.lie_def, lieB₁, lieB₂, lieB₃] <;> ring

/-- The two boosts and the rotation are independent over the reals. -/
theorem linearIndependent_lieB : LinearIndependent ℝ ![lieB₁, lieB₂, lieB₃] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [Fin.sum_univ_three] at hc
  have ha := congrArg (fun X ↦ X 0 0) hc
  have hb := congrArg (fun X ↦ X 0 1) hc
  simp [lieB₁, lieB₂, lieB₃, Complex.ext_iff] at ha hb
  fin_cases i <;> simp_all

/-- A matrix is a real linear combination of the three generators exactly when it
satisfies the infinitesimal form and determinant constraints of `SU(1,1)`. -/
theorem mem_span_lieB_iff {X : Matrix (Fin 2) (Fin 2) ℂ} :
    X ∈ Submodule.span ℝ ({lieB₁, lieB₂, lieB₃} : Set (Matrix (Fin 2) (Fin 2) ℂ)) ↔
      X ∈ unitaryLieAlgebraOf (diagonal ![1, -1]) ∧ X.trace = 0 := by
  rw [Submodule.mem_span_triple, mem_unitaryLieAlgebraOf_iff, trace_fin_two]
  constructor
  · rintro ⟨a, b, c, rfl⟩
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [lieB₁, lieB₂, lieB₃] <;> ring
    · simp [lieB₁, lieB₂, lieB₃]
      ring
  · rintro ⟨h, ht⟩
    have ha := congrArg (fun A ↦ A 0 0) h
    have hb := congrArg (fun A ↦ A 1 0) h
    refine ⟨2 * (X 0 1).re, 2 * (X 0 1).im, 2 * (X 0 0).im, ?_⟩
    simp [Complex.ext_iff] at ha hb ht
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lieB₁, lieB₂, lieB₃, Complex.ext_iff] <;>
      constructor <;> linarith

private theorem hasDerivAt_entries {g : ℝ → SU11} {a b : ℂ}
    (ha : HasDerivAt (fun t ↦ (g t).entryA) a 0)
    (hb : HasDerivAt (fun t ↦ (g t).entryB) b 0) (i j : Fin 2) :
    HasDerivAt (fun t ↦ (g t).val.val i j) (!![a, b; star b, star a] i j) 0 := by
  simp_rw [coe_eq_matrix]
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact hb.star
  · exact ha.star

private theorem hasDerivAt_entryA_boost_zero :
    HasDerivAt (fun t ↦ (boost t).entryA) 0 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).div_const 2).cosh.ofReal_comp

private theorem hasDerivAt_entryB_boost_zero :
    HasDerivAt (fun t ↦ (boost t).entryB) (1 / 2) 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).div_const 2).sinh.ofReal_comp

/-- The tangent of the real boost at the identity, entry by entry. -/
theorem hasDerivAt_boost_zero (i j : Fin 2) :
    HasDerivAt (fun t ↦ (boost t).val.val i j) (lieB₁ i j) 0 := by
  simpa [lieB₁] using hasDerivAt_entries
    hasDerivAt_entryA_boost_zero hasDerivAt_entryB_boost_zero i j

/-- The tangent of the imaginary boost at the identity, entry by entry. -/
theorem hasDerivAt_boostY_zero (i j : Fin 2) :
    HasDerivAt (fun t ↦ (boostY t).val.val i j) (lieB₂ i j) 0 := by
  simpa [lieB₂, Complex.star_def] using hasDerivAt_entries (g := boostY) (a := 0) (b := I / 2)
    (by simpa using hasDerivAt_entryA_boost_zero)
    (by simpa [inv_mul_eq_div] using hasDerivAt_entryB_boost_zero.mul_const I) i j

/-- The tangent of the diagonal rotation at the identity, entry by entry. -/
theorem hasDerivAt_rotation_zero (i j : Fin 2) :
    HasDerivAt (fun t ↦ (rotation t).val.val i j) (lieB₃ i j) 0 := by
  have ha : HasDerivAt (fun t ↦ (rotation t).entryA) (I / 2) 0 := by
    simpa [Circle.coe_exp, inv_mul_eq_div] using
      (((hasDerivAt_id' (0 : ℝ)).div_const 2).ofReal_comp.mul_const I).cexp
  simpa [lieB₃, Complex.star_def] using hasDerivAt_entries ha
    (b := 0) (by simpa using hasDerivAt_const (0 : ℝ) (0 : ℂ)) i j

/-- The cyclic commutators of the generators and the one-parameter subgroup laws
and identity tangents of the two boosts and the rotation. -/
theorem lieBasis :
    (lieB₁ * lieB₂ - lieB₂ * lieB₁ = -lieB₃ ∧ lieB₂ * lieB₃ - lieB₃ * lieB₂ = lieB₁ ∧
      lieB₃ * lieB₁ - lieB₁ * lieB₃ = lieB₂) ∧
    (∀ s t : ℝ, boost (s + t) = boost s * boost t ∧ boostY (s + t) = boostY s * boostY t ∧
      rotation (s + t) = rotation s * rotation t) ∧
    ∀ i j : Fin 2, HasDerivAt (fun s ↦ (boost s).val.val i j) (lieB₁ i j) 0 ∧
      HasDerivAt (fun s ↦ (boostY s).val.val i j) (lieB₂ i j) 0 ∧
      HasDerivAt (fun s ↦ (rotation s).val.val i j) (lieB₃ i j) 0 :=
  ⟨⟨(Ring.lie_def _ _).symm.trans lie_lieB₁_lieB₂,
      (Ring.lie_def _ _).symm.trans lie_lieB₂_lieB₃,
      (Ring.lie_def _ _).symm.trans lie_lieB₃_lieB₁⟩,
    fun s t ↦ ⟨boost_add s t, boostY_add s t, rotation_add s t⟩,
    fun i j ↦ ⟨hasDerivAt_boost_zero i j, hasDerivAt_boostY_zero i j, hasDerivAt_rotation_zero i j⟩⟩

end

end TauCeti.SU11
