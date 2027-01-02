/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.RingTheory.HochschildHomology.HKR.Basic
import Mathlib.RingTheory.LocalProperties.Exactness
import Mathlib.RingTheory.Unramified.LocalStructure
import TauCeti.Algebra.Module.LocalizedModule.BaseChange
import TauCeti.RingTheory.HochschildHomology.HKR.Etale
import TauCeti.RingTheory.HochschildHomology.HKR.MvPolynomial

/-!
# The Hochschild–Kostant–Rosenberg theorem for smooth algebras

Let `k` be a commutative ring and `A` a smooth commutative `k`-algebra. This file proves that the
antisymmetrization map

`εₙ : Ωⁿ → HHₙ(A, A)`, `a₀ da₁ ∧ ⋯ ∧ daₙ ↦ [∑_σ sgn(σ) a₀ ⊗ a_σ(1) ⊗ ⋯ ⊗ a_σ(n)]`,

is an isomorphism of `A`-modules in every degree `n`, with no hypothesis on `k`.

If `B` is weakly étale over `A`, for instance étale, then `εₙ` is bijective for `B` exactly when
`B ⊗[A] εₙ` is bijective, where `εₙ` is that of `A`
(`TauCeti.formsToHochschildCommHomology_bijective_iff_baseChange`). A smooth algebra is, locally on
its spectrum, étale over a polynomial algebra `k[X₁, …, Xₘ]`, for which `εₙ` is bijective
(`TauCeti.formsToHochschildCommHomology_mvPolynomial_bijective`). Hence `εₙ` is bijective after
localizing at the members of a family generating the unit ideal, and therefore it is bijective.

## Main definitions

* `TauCeti.hochschildCommHomologyEquivForms`: the isomorphism `HHₙ(A, A) ≃ₗ[A] Ωⁿ` for a smooth
  algebra.

## Main results

* `TauCeti.formsToHochschildCommHomology_bijective`: `εₙ` is bijective for smooth algebras.
* `TauCeti.hochschildCommHomologyEquivForms_homologyπ_hochschildCommAntisymmetrizedCycle`: the
  isomorphism sends the class of `∑_σ sgn(σ) a₀ ⊗ a_σ(1) ⊗ ⋯ ⊗ a_σ(n)` to `a₀ da₁ ∧ ⋯ ∧ daₙ`.
* `TauCeti.hochschildCommHomologyEquivForms_eq_pullback`: the isomorphism is natural in `A`.

## References

* G. Hochschild, B. Kostant, A. Rosenberg, *Differential forms on regular affine algebras*,
  Trans. Amer. Math. Soc. 102 (1962).
* J.-L. Loday, *Cyclic Homology*, §3.4.
-/

public section

open CategoryTheory Function
open scoped KaehlerDifferential

universe u

namespace TauCeti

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

/-- The isomorphism `HHₙ(A, A) ≃ Ωⁿ` sends the class of `∑_σ sgn(σ) a₀ ⊗ a_σ(1) ⊗ ⋯ ⊗ a_σ(n)` to
`a₀ da₁ ∧ ⋯ ∧ daₙ`. -/
@[simp]
theorem hochschildCommHomologyEquivForms_homologyπ_hochschildCommAntisymmetrizedCycle (a₀ : A)
    (a : Fin n → A) :
    hochschildCommHomologyEquivForms k A n ((hochschildCommChainComplex k A A).homologyπ n
        (hochschildCommAntisymmetrizedCycle k a₀ a)) =
      a₀ • exteriorPower.ιMulti A n fun i ↦ KaehlerDifferential.D k A (a i) := by
  rw [← formsToHochschildCommHomology_smul_ιMulti,
    hochschildCommHomologyEquivForms_formsToHochschildCommHomology]

/-- The antisymmetrization map undoes `hochschildCommHomologyEquivForms`. -/
@[simp]
theorem formsToHochschildCommHomology_hochschildCommHomologyEquivForms
    (x : hochschildCommHomology k A A n) :
    formsToHochschildCommHomology k A n (hochschildCommHomologyEquivForms k A n x) = x :=
  (hochschildCommHomologyEquivForms k A n).symm_apply_apply x

/-- The projection `πₙ : HHₙ(A, A) → Ωⁿ` onto forms is `n!` times the isomorphism
`hochschildCommHomologyEquivForms`. -/
theorem hochschildCommHomologyToForms_eq_factorial_smul
    (x : hochschildCommHomology k A A n) :
    hochschildCommHomologyToForms k A n x =
      n.factorial • hochschildCommHomologyEquivForms k A n x := by
  obtain ⟨ω, rfl⟩ := (hochschildCommHomologyEquivForms k A n).symm.surjective x
  rw [LinearEquiv.apply_symm_apply, hochschildCommHomologyEquivForms_symm_apply,
    hochschildCommHomologyToForms_formsToHochschildCommHomology]

/-- **Naturality of the isomorphism with forms**: if the map induced by `φ : A → B` on Hochschild
homology sends `x` to `y`, then the form of `y` is the pullback along `φ` of the form of `x`. The
map induced by `φ` is defined on Hochschild homology over `k`, so `x` and `y` are read there through
`TauCeti.hochschildCommHomologyRestrictScalarsIso`. -/
theorem hochschildCommHomologyEquivForms_eq_pullback {B : Type u} [CommRing B] [Algebra k B]
    [Algebra.Smooth k B] (φ : A →ₐ[k] B) {x : hochschildCommHomology k A A n}
    {y : hochschildCommHomology k B B n}
    (h : hochschildHomologyMap φ φ.toLinearMap (map_mul φ) (fun a m ↦ map_mul φ m a) n
        ((hochschildCommHomologyRestrictScalarsIso k A A n).hom x) =
      (hochschildCommHomologyRestrictScalarsIso k B B n).hom y) :
    hochschildCommHomologyEquivForms k B n y =
      DeRham.pullback φ n (hochschildCommHomologyEquivForms k A n x) := by
  rw [← LinearEquiv.eq_symm_apply, hochschildCommHomologyEquivForms_symm_apply]
  refine (ConcreteCategory.bijective_of_isIso
    (hochschildCommHomologyRestrictScalarsIso k B B n).hom).injective (h.symm.trans ?_)
  rw [← hochschildHomologyMap_formsToHochschildCommHomology,
    formsToHochschildCommHomology_hochschildCommHomologyEquivForms]

end TauCeti
