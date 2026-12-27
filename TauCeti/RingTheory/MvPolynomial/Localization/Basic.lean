/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.RingTheory.Localization.AlgHom

/-!
# Interpolation inside a principal open of affine space

Two rational points of a principal open factor through a common localized affine line.
-/

public section

namespace MvPolynomial

open Polynomial

/-- Two rational points of a principal open of affine space factor through a common localized
affine line, at the parameters zero and one respectively. -/
theorem exists_algHom_localizationAway_polynomial
    {R σ B : Type*} [CommRing R] [CommRing B] [Algebra R B] [Algebra (MvPolynomial σ R) B]
    [IsScalarTower R (MvPolynomial σ R) B] (r : MvPolynomial σ R)
    [IsLocalization.Away r B] (p q : B →ₐ[R] R) :
    ∃ (f : R[X]) (g : B →ₐ[R] Localization.Away f)
      (e₀ e₁ : Localization.Away f →ₐ[R] R), e₀.comp g = p ∧ e₁.comp g = q ∧
      e₀.comp (IsScalarTower.toAlgHom R R[X] (Localization.Away f)) = Polynomial.aeval 0 ∧
      e₁.comp (IsScalarTower.toAlgHom R R[X] (Localization.Away f)) = Polynomial.aeval 1 := by
  let j := IsScalarTower.toAlgHom R (MvPolynomial σ R) B
  let a (i : σ) := p (j (X i))
  let b (i : σ) := q (j (X i))
  let l : MvPolynomial σ R →ₐ[R] R[X] :=
    MvPolynomial.aeval fun i ↦ Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i - a i)
  have h₀ : (Polynomial.aeval (0 : R)).comp l = p.comp j := by
    ext i
    simp [l, a]
  have h₁ : (Polynomial.aeval (1 : R)).comp l = q.comp j := by
    ext i
    simp [l, b, a]
  let j' := IsScalarTower.toAlgHom R R[X] (Localization.Away (l r))
  have liftEvaluation (v : B →ₐ[R] R) (t : R)
      (hv : (Polynomial.aeval t).comp l = v.comp j) :
      ∃ e : Localization.Away (l r) →ₐ[R] R, e.comp j' = Polynomial.aeval t := by
    have he : Polynomial.aeval t ∈ Set.range
        (fun e : Localization.Away (l r) →ₐ[R] R ↦ e.comp j') := by
      rw [IsLocalization.Away.range_comp_toAlgHom (l r)]
      have hr := DFunLike.congr_fun hv r
      simp only [Set.mem_ofPred_eq, AlgHom.comp_apply, j, IsScalarTower.coe_toAlgHom'] at hr ⊢
      rw [hr]
      exact (IsLocalization.Away.algebraMap_isUnit (S := B) r).map v
    exact he
  let g := IsLocalization.Away.mapₐ B (Localization.Away (l r)) l r
  have hcomp (v : B →ₐ[R] R) (t : R)
      (hv : (Polynomial.aeval t).comp l = v.comp j) (e : Localization.Away (l r) →ₐ[R] R)
      (he : e.comp j' = Polynomial.aeval t) : e.comp g = v := by
    apply IsLocalization.algHom_ext (Submonoid.powers r)
    apply AlgHom.ext
    intro x
    have hg : g (j x) = j' (l x) := by
      simp only [g, j, j', IsScalarTower.coe_toAlgHom', IsLocalization.Away.mapₐ_apply]
      exact IsLocalization.map_eq _ x
    exact (congrArg e hg).trans ((DFunLike.congr_fun he (l x)).trans (DFunLike.congr_fun hv x))
  obtain ⟨e₀, he₀⟩ := liftEvaluation p 0 h₀
  obtain ⟨e₁, he₁⟩ := liftEvaluation q 1 h₁
  exact ⟨l r, g, e₀, e₁, hcomp p 0 h₀ e₀ he₀, hcomp q 1 h₁ e₁ he₁, he₀, he₁⟩

end MvPolynomial
