/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Polynomial
public import TauCeti.Analysis.Matrix.Ultra.MulVec
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.AnalyticSubst.Basic
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Linear substitutions of restricted power series

A matrix whose entries satisfy the bounds `‖Aᵢⱼ‖ sⱼ ≤ rᵢ` pulls restricted series on the
polydisc of radii `r` back to the polydisc of radii `s`. A matrix with a right inverse gives an
injective pullback. The proof uses formal substitution by the right inverse and requires
radius bounds only on the forward matrix. The target coordinate type may be any finite type.
The matrix-first API is `Matrix.restrictedLinearSubst`.
-/

public section

namespace Matrix

open MvPowerSeries TauCeti.MvPowerSeries

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] {k : ℕ} {τ : Type*} [Fintype τ]
  {r : Fin k → ℝ} {s : τ → ℝ}

variable [∀ j, Fact (0 < s j)]

variable [CompleteSpace R] [∀ i, Fact (0 ≤ r i)]

/-- Pullback along the linear map `z ↦ A *ᵥ z` between closed polydiscs. -/
noncomputable def restrictedLinearSubst (A : Matrix (Fin k) τ R)
    (hA : ∀ i j, ‖A i j‖ * s j ≤ r i) :
    IsRestricted.subring (R := R) r →ₐ[R] IsRestricted.subring (R := R) s :=
  restrictedAnalyticSubst
    (fun i ↦ polynomialToRestricted s (A.toMvPolynomial i))
    (fun i ↦ by
      simpa only [Matrix.toMvPolynomial, ← MvPolynomial.C_mul_X_eq_monomial] using
        norm_polynomialToRestricted_sum_C_mul_X_le (Fact.out : 0 ≤ r i) (hA i))

/-- Linear pullback sends each variable to the linear form in the corresponding matrix row. -/
@[simp]
theorem restrictedLinearSubst_X (A : Matrix (Fin k) τ R)
    (hA : ∀ i j, ‖A i j‖ * s j ≤ r i) (i : Fin k) :
    restrictedLinearSubst A hA ⟨X i, isRestricted_monomial r (Finsupp.single i 1) 1⟩ =
      polynomialToRestricted s (A.toMvPolynomial i) :=
  restrictedAnalyticSubst_X _ _ i

omit [∀ i, Fact (0 ≤ r i)] in
/-- Pullback along a bounded linear map does not increase Gauss norms. -/
theorem norm_restrictedLinearSubst_le [∀ i, Fact (0 < r i)] (A : Matrix (Fin k) τ R)
    (hA : ∀ i j, ‖A i j‖ * s j ≤ r i) (f : IsRestricted.subring (R := R) r) :
    letI : ∀ i, Fact (0 ≤ r i) := fun i ↦ ⟨(Fact.out : 0 < r i).le⟩
    ‖restrictedLinearSubst A hA f‖ ≤ ‖f‖ := by
  let : ∀ i, Fact (0 ≤ r i) := fun i ↦ ⟨(Fact.out : 0 < r i).le⟩
  exact norm_restrictedAnalyticSubst_le _ _ f

/-- Linear pullback agrees with formal substitution of the linear forms given by the rows. -/
@[simp]
theorem coe_restrictedLinearSubst (A : Matrix (Fin k) τ R)
    (hA : ∀ i j, ‖A i j‖ * s j ≤ r i) (f : IsRestricted.subring (R := R) r) :
    (restrictedLinearSubst A hA f : MvPowerSeries τ R) =
      subst (fun i ↦ (A.toMvPolynomial i : MvPowerSeries τ R)) (f : MvPowerSeries (Fin k) R) := by
  rw [restrictedLinearSubst, coe_restrictedAnalyticSubst_eq_subst _ _
    (hasSubst_of_constantCoeff_zero (fun i ↦ by simp))]
  simp

/-- Evaluating a linear pullback in a complete ultrametric ring is evaluating the original
series at the image under the coefficient-mapped matrix. -/
theorem restrictedEval₂_restrictedLinearSubst {m : ℕ} {s : Fin m → ℝ}
    [∀ j, Fact (0 < s j)] (A : Matrix (Fin k) (Fin m) R)
    {S : Type*} [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S] (φ : R →+* S)
    (hA : ∀ i j, ‖A i j‖ * s j ≤ r i) (x : Fin m → S)
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hx : ∀ j, ‖x j‖ ≤ s j)
    (f : IsRestricted.subring (R := R) r) :
    restrictedEval₂ φ x hφ hx (restrictedLinearSubst A hA f) =
      restrictedEval₂ φ (A.map φ *ᵥ x) hφ
        (fun i ↦ (A.map φ).norm_mulVec_apply_le_of_bound i Fact.out
          (fun j ↦ (mul_le_mul_of_nonneg_right (hφ _) (Fact.out : 0 < s j).le).trans
            (hA i j)) x hx) f := by
  let g : Fin k → IsRestricted.subring (R := R) s := fun i ↦
    polynomialToRestricted s (A.toMvPolynomial i)
  have hg : ∀ i, ‖g i‖ ≤ r i := fun i ↦ by
    simpa only [g, Matrix.toMvPolynomial, ← MvPolynomial.C_mul_X_eq_monomial] using
      norm_polynomialToRestricted_sum_C_mul_X_le (Fact.out : 0 ≤ r i) (hA i)
  have h : (fun i ↦ restrictedEval₂ φ x hφ hx (g i)) = A.map φ *ᵥ x := by
    funext i
    dsimp only [g]
    rw [polynomialToRestricted_apply, restrictedEval₂_polynomial]
    rw [MvPolynomial.eval₂_eq_eval_map, ← Matrix.toMvPolynomial_map,
      Matrix.toMvPolynomial_eval_eq_apply]
  unfold restrictedLinearSubst
  rw [restrictedEval₂_restrictedAnalyticSubst φ hφ x hx g hg]
  simp only [h]

/-- A linear map with a right inverse gives an injective pullback. Only the forward
matrix needs to satisfy the radius bounds. -/
theorem restrictedLinearSubst_injective (A : Matrix (Fin k) τ R)
    (hA : ∀ i j, ‖A i j‖ * s j ≤ r i) (B : Matrix τ (Fin k) R) (hAB : A * B = 1) :
    Function.Injective (restrictedLinearSubst A hA) := by
  let a : Fin k → MvPowerSeries τ R := fun i ↦ (A.toMvPolynomial i : MvPowerSeries τ R)
  let b : τ → MvPowerSeries (Fin k) R := fun i ↦ (B.toMvPolynomial i : MvPowerSeries (Fin k) R)
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero fun i ↦ by simp [a]
  have hb : HasSubst b := hasSubst_of_constantCoeff_zero fun i ↦ by simp [b]
  have hcomp : (fun i ↦ subst b (a i)) = X := by
    funext i
    have h := congrArg (fun p : MvPolynomial (Fin k) R ↦ (p : MvPowerSeries (Fin k) R))
      (A.toMvPolynomial_mul B i)
    rw [hAB, Matrix.toMvPolynomial_one] at h
    simp only [← MvPowerSeries.subst_coe_eq_coe_aeval, MvPolynomial.coe_X] at h
    exact h.symm
  intro f g hfg
  apply Subtype.ext
  have e := congrArg (fun f : IsRestricted.subring (R := R) s ↦
    subst b (f : MvPowerSeries τ R)) hfg
  have h' : subst b (subst a (f : MvPowerSeries (Fin k) R)) =
      subst b (subst a (g : MvPowerSeries (Fin k) R)) := by
    simpa only [coe_restrictedLinearSubst, a] using e
  rw [subst_comp_subst_apply ha hb, subst_comp_subst_apply ha hb, hcomp] at h'
  simpa only [subst_self, id_eq] using h'

/-- An invertible linear change of variables gives an injective pullback, with radius bounds
only on the forward matrix. -/
theorem restrictedLinearSubst_injective_of_isUnit {s : Fin k → ℝ} [∀ i, Fact (0 < s i)]
    (A : Matrix (Fin k) (Fin k) R) (hA : ∀ i j, ‖A i j‖ * s j ≤ r i) (h : IsUnit A) :
    Function.Injective (restrictedLinearSubst A hA) := by
  obtain ⟨u, rfl⟩ := h
  exact restrictedLinearSubst_injective (r := r) (s := s)
    (↑u : Matrix (Fin k) (Fin k) R) hA (↑(u⁻¹) : Matrix (Fin k) (Fin k) R) u.mul_inv

end Matrix
