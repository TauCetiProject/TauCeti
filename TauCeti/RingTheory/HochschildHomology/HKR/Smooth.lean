/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.RingTheory.HochschildHomology.Etale.BaseChange
public import TauCeti.RingTheory.HochschildHomology.HKR.Basic
import Mathlib.RingTheory.LocalProperties.Exactness
import Mathlib.RingTheory.Unramified.LocalStructure
import TauCeti.Algebra.Module.LocalizedModule.BaseChange
import TauCeti.RingTheory.DeRham.FormallyEtale.BaseChange
import TauCeti.RingTheory.HochschildHomology.HKR.MvPolynomial

/-!
# The Hochschild–Kostant–Rosenberg theorem for smooth algebras

Let `k` be a commutative ring and `A` a smooth commutative `k`-algebra. This file proves that the
antisymmetrization map

`εₙ : Ωⁿ → HHₙ(A, A)`, `a₀ da₁ ∧ ⋯ ∧ daₙ ↦ [∑_σ sgn(σ) a₀ ⊗ a_σ(1) ⊗ ⋯ ⊗ a_σ(n)]`,

is an isomorphism of `A`-modules in every degree `n`, with no hypothesis on `k`.

If `B` is weakly étale over `A`, for instance étale, then `HHₙ(B, B)` is the base change of
`HHₙ(A, A)` along `A → B` (`TauCeti.hochschildCommHomologyBaseChange_bijective`). In degree one this
says that `Ω[B⁄k]` is the base change of `Ω[A⁄k]`, so the same holds for `Ωⁿ`, and `εₙ` is
compatible with these identifications. So `εₙ` is bijective for `B` exactly when `B ⊗[A] εₙ` is
bijective, where `εₙ` is that of `A`. A smooth algebra is, locally on its spectrum, étale over a
polynomial algebra `k[X₁, …, Xₘ]`, for which `εₙ` is bijective
(`TauCeti.formsToHochschildCommHomology_mvPolynomial_bijective`). Hence `εₙ` is bijective after
localizing at the members of a family generating the unit ideal, and therefore it is bijective.

## Main definitions

* `TauCeti.hochschildCommHomologyEquivForms`: the isomorphism `HHₙ(A, A) ≃ₗ[A] Ωⁿ` for a smooth
  algebra.

## Main results

* `TauCeti.hochschildCommHomologyBaseChange_tmul_formsToHochschildCommHomology`: compatibility of
  `εₙ` with the base change map `B ⊗[A] HHₙ(A, A) → HHₙ(B, B)`.
* `KaehlerDifferential.mapBaseChange_bijective_of_weaklyEtale`: `B ⊗[A] Ω[A⁄k] → Ω[B⁄k]` is
  bijective for `B` weakly étale over `A`.
* `TauCeti.formsToHochschildCommHomology_bijective_iff_baseChange`: for `B` weakly étale over `A`,
  `εₙ` is bijective for `B` exactly when its base change from `A` is.
* `TauCeti.formsToHochschildCommHomology_bijective_of_weaklyEtale`: the étale transfer of
  bijectivity.
* `TauCeti.formsToHochschildCommHomology_bijective`: `εₙ` is bijective for smooth algebras.

## References

* G. Hochschild, B. Kostant, A. Rosenberg, *Differential forms on regular affine algebras*,
  Trans. Amer. Math. Soc. 102 (1962).
* J.-L. Loday, *Cyclic Homology*, §3.4.
* C. A. Weibel and S. C. Geller, *Étale descent for Hochschild and cyclic homology*,
  Comment. Math. Helv. 66 (1991).
-/

public section

open CategoryTheory Function
open scoped KaehlerDifferential TensorProduct

universe u

namespace TauCeti

section Etale

variable {k A B : Type u} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B] {n : ℕ}

/-- **The antisymmetrization map commutes with base change**: the comparison
`B ⊗[A] HHₙ(A, A) → HHₙ(B, B)` sends `b ⊗ εₙ ω` to `εₙ (b φ^* ω)`, where `φ^*` is the pullback of
forms along `φ : A → B`. -/
@[simp]
theorem hochschildCommHomologyBaseChange_tmul_formsToHochschildCommHomology (b : B)
    (ω : ⋀[A]^n (Ω[A⁄k])) :
    hochschildCommHomologyBaseChange k A B n (b ⊗ₜ formsToHochschildCommHomology k A n ω) =
      formsToHochschildCommHomology k B n
        (b • DeRham.pullback (IsScalarTower.toAlgHom k A B) n ω) := by
  have h : hochschildCommHomologyBaseChange k A B n
      (1 ⊗ₜ formsToHochschildCommHomology k A n ω) = formsToHochschildCommHomology k B n
        (DeRham.pullback (IsScalarTower.toAlgHom k A B) n ω) := by
    refine (ConcreteCategory.bijective_of_isIso
      (hochschildCommHomologyRestrictScalarsIso k B B n).hom).injective ?_
    rw [hochschildCommHomologyRestrictScalarsIso_hom_hochschildCommHomologyBaseChange_one_tmul]
    exact hochschildHomologyMap_formsToHochschildCommHomology _ ω
  rw [map_smul, ← h, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

variable [Algebra.WeaklyEtale A B]

variable (k A B) in
/-- For `B` weakly étale over `A`, the differentials of `B` over `k` are the base change of those of
`A`. This is the base change of Hochschild homology in degree one, where `HH₁` is the module of
differentials. -/
theorem _root_.KaehlerDifferential.mapBaseChange_bijective_of_weaklyEtale :
    Bijective (KaehlerDifferential.mapBaseChange k A B) := by
  have h : ⇑(KaehlerDifferential.mapBaseChange k A B) = hochschildCommHomologyOneEquiv k B ∘
      hochschildCommHomologyBaseChange k A B 1 ∘
        ((hochschildCommHomologyOneEquiv k A).symm.baseChange A B _ _) := by
    funext x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [comp_apply, map_add] at hx hy ⊢; rw [hx, hy]
    | tmul b ω =>
      rw [comp_apply, comp_apply, LinearEquiv.baseChange_tmul,
        hochschildCommHomologyOneEquiv_symm_apply,
        hochschildCommHomologyBaseChange_tmul_formsToHochschildCommHomology,
        KaehlerDifferential.mapBaseChange_tmul, ← LinearEquiv.symm_apply_eq,
        hochschildCommHomologyOneEquiv_symm_apply]
      refine congrArg _ ((LinearEquiv.symm_apply_eq _).2 ?_)
      rw [map_smul, DeRham.oneEquiv_pullback, LinearEquiv.apply_symm_apply,
        KaehlerDifferential.mapSemilinear_toAlgHom_apply]
  rw [h]
  exact (hochschildCommHomologyOneEquiv k B).bijective.comp
    ((hochschildCommHomologyBaseChange_bijective k A B 1).comp (LinearEquiv.bijective _))

/-- If `B` is weakly étale over `A`, for instance étale or a localization, the antisymmetrization
map of `B` is bijective exactly when the base change to `B` of the antisymmetrization map of `A`
is. -/
theorem formsToHochschildCommHomology_bijective_iff_baseChange :
    Bijective (formsToHochschildCommHomology k B n) ↔
      Bijective ((formsToHochschildCommHomology k A n).baseChange B) := by
  have hω := DeRham.isBaseChange_pullbackTowerLinear_of_bijective
    (KaehlerDifferential.mapBaseChange_bijective_of_weaklyEtale k A B) n
  have h : formsToHochschildCommHomology k B n ∘ hω.equiv =
      hochschildCommHomologyBaseChange k A B n ∘
        (formsToHochschildCommHomology k A n).baseChange B := by
    funext x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [comp_apply, map_add] at hx hy ⊢; rw [hx, hy]
    | tmul b ω => simp [IsBaseChange.equiv_tmul]
  rw [← Bijective.of_comp_iff' (hochschildCommHomologyBaseChange_bijective k A B n), ← h,
    Bijective.of_comp_iff _ hω.equiv.bijective]

/-- **Étale transfer**: if the antisymmetrization map of `A` is bijective in degree `n`, so is that
of every weakly étale `A`-algebra `B`, in particular of every étale one. -/
theorem formsToHochschildCommHomology_bijective_of_weaklyEtale
    (h : Bijective (formsToHochschildCommHomology k A n)) :
    Bijective (formsToHochschildCommHomology k B n) :=
  formsToHochschildCommHomology_bijective_iff_baseChange.2
    ((LinearEquiv.ofBijective _ h).baseChange A B _ _).bijective

end Etale

variable (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] [Algebra.Smooth k A] (n : ℕ)

/-- **The Hochschild–Kostant–Rosenberg theorem**: for a smooth algebra `A` over a commutative ring
`k`, the antisymmetrization map `εₙ : Ωⁿ → HHₙ(A, A)` is bijective in every degree. -/
theorem formsToHochschildCommHomology_bijective :
    Bijective (formsToHochschildCommHomology k A n) := by
  -- Every prime has a basic open neighbourhood that is étale over a polynomial algebra. The
  -- reduction follows Mathlib's `TensorProduct.toIntegralClosure_bijective_of_smooth`.
  have (p : PrimeSpectrum A) : ∃ f ∉ p.asIdeal,
      Bijective ((formsToHochschildCommHomology k A n).baseChange (Localization.Away f)) := by
    obtain ⟨f, hfp, m, _, _, _⟩ :=
      Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := p.asIdeal)
    have : Algebra.Etale A (Localization.Away f) := .of_isLocalizationAway f
    exact ⟨f, hfp, formsToHochschildCommHomology_bijective_iff_baseChange.1 <|
      formsToHochschildCommHomology_bijective_of_weaklyEtale (A := MvPolynomial (Fin m) k)
        (formsToHochschildCommHomology_mvPolynomial_bijective k m n)⟩
  choose f hfp hf using this
  refine bijective_of_localized_span (Set.range f) ?_ _ (Set.forall_subtype_range_iff.2 fun p ↦
    (IsLocalization.baseChange_bijective_iff (.powers (f p)) (Localization.Away (f p)) _).1 (hf p))
  by_contra h
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ h
  exact hfp ⟨p, hp.isPrime⟩ (hle (Ideal.subset_span (Set.mem_range_self _)))

/-- **The Hochschild homology of a smooth algebra is its module of differential forms**: the
`A`-linear isomorphism `HHₙ(A, A) ≃ Ωⁿ` inverse to the antisymmetrization map. -/
noncomputable def hochschildCommHomologyEquivForms :
    hochschildCommHomology k A A n ≃ₗ[A] ⋀[A]^n (Ω[A⁄k]) :=
  (LinearEquiv.ofBijective _ (formsToHochschildCommHomology_bijective k A n)).symm

variable {k A n}

/-- The inverse of `hochschildCommHomologyEquivForms` is the antisymmetrization map. -/
@[simp]
theorem hochschildCommHomologyEquivForms_symm_apply (ω : ⋀[A]^n (Ω[A⁄k])) :
    (hochschildCommHomologyEquivForms k A n).symm ω = formsToHochschildCommHomology k A n ω :=
  (rfl)

/-- `hochschildCommHomologyEquivForms` undoes the antisymmetrization map. -/
@[simp]
theorem hochschildCommHomologyEquivForms_formsToHochschildCommHomology (ω : ⋀[A]^n (Ω[A⁄k])) :
    hochschildCommHomologyEquivForms k A n (formsToHochschildCommHomology k A n ω) = ω :=
  (hochschildCommHomologyEquivForms k A n).apply_symm_apply ω

/-- The projection `πₙ : HHₙ(A, A) → Ωⁿ` onto forms is `n!` times the isomorphism
`hochschildCommHomologyEquivForms`. -/
theorem hochschildCommHomologyToForms_eq_factorial_smul
    (x : hochschildCommHomology k A A n) :
    hochschildCommHomologyToForms k A n x =
      n.factorial • hochschildCommHomologyEquivForms k A n x := by
  obtain ⟨ω, rfl⟩ := (hochschildCommHomologyEquivForms k A n).symm.surjective x
  rw [LinearEquiv.apply_symm_apply, hochschildCommHomologyEquivForms_symm_apply,
    hochschildCommHomologyToForms_formsToHochschildCommHomology]

end TauCeti
