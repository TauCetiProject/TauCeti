/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.Ideal
import TauCeti.RingTheory.Localization.AlgHom

/-!
# Polynomials and localization

Let `S` be the localization of a commutative ring `R` at a submonoid `M`, so that `S[σ]` is the
localization of `R[σ]` at the constants `C r` with `r ∈ M` (Mathlib's
`MvPolynomial.isLocalization`).

* `MvPolynomial.map_mem_map_iff_exists_C_mul_mem`: a polynomial over `R` lies in the extension of
  an ideal `I` of `R[σ]` to `S[σ]` exactly when some constant from `M` multiplies it into `I`.
* `MvPolynomial.isLocalization_away_C`: if `S = R[1/a]`, then `S[σ]` is the localization of
  `R[σ]` away from the constant `C a`.
* `MvPolynomial.exists_algHom_localizationAway_polynomial`: two rational points of a principal open
  of affine space factor through a common localized affine line.
-/

public section

namespace MvPolynomial

section CoefficientLocalization

attribute [local instance] algebraMvPolynomial

variable {σ R : Type*} [CommRing R]

/-- Let `S` be the localization of `R` at `M`. A polynomial over `R` lies in the extension of an
ideal `I` of `R[σ]` to `S[σ]` exactly when its product with a constant from `M` lies in `I`. -/
theorem map_mem_map_iff_exists_C_mul_mem {S : Type*} [CommRing S] [Algebra R S] (M : Submonoid R)
    [IsLocalization M S] (I : Ideal (MvPolynomial σ R)) (p : MvPolynomial σ R) :
    map (algebraMap R S) p ∈ I.map (map (algebraMap R S)) ↔ ∃ r ∈ M, C r * p ∈ I := by
  rw [← algebraMap_def, IsLocalization.algebraMap_mem_map_algebraMap_iff (M.map C)]
  simp [Submonoid.mem_map]

/-- If `T` is the localization of `R` away from `a`, then `T[σ]` is the localization of `R[σ]`
away from the constant `C a`. This is `MvPolynomial.isLocalization` for the powers of `a`. -/
theorem isLocalization_away_C (a : R) (T : Type*) [CommRing T] [Algebra R T]
    [IsLocalization.Away a T] :
    IsLocalization.Away (C a : MvPolynomial σ R) (MvPolynomial σ T) := by
  have := isLocalization (σ := σ) (Submonoid.powers a) T
  rwa [Submonoid.map_powers] at this

end CoefficientLocalization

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
