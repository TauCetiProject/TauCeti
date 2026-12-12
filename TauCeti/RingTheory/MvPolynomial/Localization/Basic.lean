/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Localization.Away.Basic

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
    {R σ : Type*} [CommRing R] (r : MvPolynomial σ R)
    (p q : Localization.Away r →ₐ[R] R) :
    ∃ (f : R[X]) (g : Localization.Away r →ₐ[R] Localization.Away f)
      (e₀ e₁ : Localization.Away f →ₐ[R] R), e₀.comp g = p ∧ e₁.comp g = q ∧
      e₀.comp (IsScalarTower.toAlgHom R R[X] (Localization.Away f)) = Polynomial.aeval 0 ∧
      e₁.comp (IsScalarTower.toAlgHom R R[X] (Localization.Away f)) = Polynomial.aeval 1 := by
  let j := IsScalarTower.toAlgHom R (MvPolynomial σ R) (Localization.Away r)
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
  have hunit (v : Localization.Away r →ₐ[R] R) (t : R)
      (hv : (Polynomial.aeval t).comp l = v.comp j) :
      ∀ x : Submonoid.powers (l r), IsUnit (Polynomial.aeval t (x : R[X])) := by
    rintro ⟨_, n, rfl⟩
    have hr := DFunLike.congr_fun hv r
    simp only [AlgHom.comp_apply, j, IsScalarTower.coe_toAlgHom'] at hr
    rw [map_pow, hr]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away r) r).map v).pow n
  let g := IsLocalization.Away.mapₐ (Localization.Away r) (Localization.Away (l r)) l r
  have hcomp (v : Localization.Away r →ₐ[R] R) (t : R)
      (hv : (Polynomial.aeval t).comp l = v.comp j) :
      (IsLocalization.liftAlgHom (hunit v t hv)).comp g = v := by
    apply IsLocalization.algHom_ext (Submonoid.powers r)
    ext i
    have hg (x : MvPolynomial σ R) :
        g (algebraMap _ (Localization.Away r) x) =
          algebraMap _ (Localization.Away (l r)) (l x) := by
      simp only [g, IsLocalization.Away.mapₐ_apply]
      exact IsLocalization.map_eq _ x
    -- Express the map from the unlocalized polynomial ring as its algebra map.
    change IsLocalization.liftAlgHom (hunit v t hv)
        (g (algebraMap _ (Localization.Away r) (X i))) =
      v (algebraMap _ (Localization.Away r) (X i))
    rw [hg, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
    exact DFunLike.congr_fun hv (X i)
  refine ⟨l r, g, IsLocalization.liftAlgHom (hunit p 0 h₀),
    IsLocalization.liftAlgHom (hunit q 1 h₁), hcomp p 0 h₀, hcomp q 1 h₁, ?_, ?_⟩
  · exact AlgHom.ext fun x ↦ IsLocalization.lift_eq (hunit p 0 h₀) x
  · exact AlgHom.ext fun x ↦ IsLocalization.lift_eq (hunit q 1 h₁) x

end MvPolynomial
