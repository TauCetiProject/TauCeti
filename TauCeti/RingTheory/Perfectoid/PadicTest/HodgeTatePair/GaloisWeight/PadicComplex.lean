/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.AlgebraicClosure
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.PadicComplex
public import TauCeti.RingTheory.Perfectoid.PadicTest.HodgeTatePair.GaloisWeight.Basic

/-!
# The weight of the Hodge–Tate map under Galois twists

Let `k` be a ring with a map `j : k →+* PadicAlgCl p`, let `ρ` be the resulting map from `k` to
`B_{O_C} = B_dR⁺/(ker θ)²`, where `O_C = 𝓞_ℂ_[p]`, and let `g` be in the Galois group of `ℚ_p`. Let
`f : E →+* k` be such that `g` fixes the image of `E` in `PadicAlgCl p`, and let `t : k` have the
image `χ(g⁻¹)`, for the cyclotomic character `χ`.

If the Hodge–Tate map `λ_h` sends a Hodge class that comes from `E` to the restriction to pairs of
a class `ζ` on `p`-adic tests, then the pull-back of `ζ` along the twist `S ↦ gS` has the same
restriction to pairs as `t ^ h • ζ`. In this sense `λ_h` has weight `h`.

## Main results

* `TauCeti.PadicTest.HodgeTatePair.restrictToPairs_twist_galoisEquiv_eq_smul`: the statement above,
  from `TauCeti.PadicTest.HodgeTatePair.restrictToPairs_twist_eq_smul`.
* `TauCeti.PadicTest.HodgeTatePair.fontaineThickeningMap_galoisEquiv_comp_comp`: `g` fixes the image
  of `E` in `B_{O_C}`.

## Provenance

Adapted from
<https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5>
(commit `bc0e48a9c6`, Apache 2.0, Copyright 2026 Anthropic, PBC, which descends from
<https://github.com/lsernau/grh-lean>), file `src/Lib/PadicComparison/HodgeTate/GaloisWeight.lean`
(`New.Variety.PadicTest.uniqueLift_comp_eq_uniqueLift_twist`,
`New.Variety.hodgeTateMap_galois_twist`).
-/

public section

noncomputable section

universe t₁ t₂ t₃ t₄

open CategoryTheory Ideal WittVector TauCeti.Abelian TauCeti.Perfectoid TauCeti.PadicComplexInt

namespace TauCeti.PadicTest.HodgeTatePair

variable {p : ℕ} [Fact p.Prime] {k E : Type} [CommRing k] [CommRing E]
  {ρ : k →+* fontaineThickening 𝓞_ℂ_[p] p 2} {j : k →+* PadicAlgCl p}
  (hρ : ∀ x, ρ x = AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP 𝓞_ℂ_[p] p)) 2
    (PadicAlgCl.toBDeRhamPlus p (j x)))
  (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) {f : E →+* k}

include hρ in
/-- If `g` fixes the image of `E` in `PadicAlgCl p`, it fixes its image in `B_{O_C}`. -/
theorem fontaineThickeningMap_galoisEquiv_comp_comp (hf : ∀ e, g (j (f e)) = j (f e)) :
    ((fontaineThickeningMap p 2 (galoisEquiv g).toRingHom).comp ρ).comp f = ρ.comp f :=
  RingHom.ext fun e ↦ by
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, hρ, ← evalₐ_bDeRhamPlusMap,
      ← smul_bDeRhamPlus_eq, PadicAlgCl.smul_toBDeRhamPlus, hf]

include hρ in
/-- An element `t : k` with image `χ(g⁻¹)` in `PadicAlgCl p` has the inverse of `χ(g)` as image in
`𝓞_ℂ_[p][1/p]`. -/
theorem algebraMap_fontaineTheta_padicIntHom_cyclotomicCharacter_mul_fontaineThickeningProj_eq_one
    {t : k}
    (ht : j t = algebraMap ℚ_[p] (PadicAlgCl p)
      (cyclotomicCharacter (PadicAlgCl p) p (g⁻¹).toRingEquiv : ℤ_[p])) :
    algebraMap 𝓞_ℂ_[p] _ (fontaineTheta 𝓞_ℂ_[p] p (TauCeti.WittVector.padicIntHom p _
        (cyclotomicCharacter (PadicAlgCl p) p g.toRingEquiv))) *
      fontaineThickeningProj 𝓞_ℂ_[p] p 2 two_ne_zero (ρ t) = 1 := by
  rw [hρ, fontaineThickeningProj_evalₐ, ht, PadicAlgCl.toBDeRhamPlus_padicInt,
    fontaineThetaBDeRhamPlus_toBDeRhamPlus,
    _root_.PadicComplexInt.fontaineTheta_padicIntHom_eq_integralCoefficientMap (x := (Units.val
      (cyclotomicCharacter (PadicAlgCl p) p (g⁻¹).toRingEquiv))), ← map_mul,
    fontaineTheta_cyclotomicCharacter_mul_integralCoefficientMap_cyclotomicCharacter_inv_eq_one,
    map_one]

variable (N : CommAlgCat.{0} E ⥤ AddCommGrpCat.{0})
  [HasExt.{t₁} (TauCeti.CommAlgCat.HodgePair.{0} E ⥤ AddCommGrpCat.{0})]
  [HasExt.{t₂} (TauCeti.CommAlgCat.HodgePair.{0} k ⥤ AddCommGrpCat.{0})]
  [HasExt.{t₃} (PadicTest p 𝓞_ℂ_[p] ⥤ AddCommGrpCat.{0})]
  [HasExt.{t₄} (HodgeTatePair p 𝓞_ℂ_[p] ⥤ AddCommGrpCat.{0})]

/-- **The weight of the Hodge–Tate map under Galois twists.** Let `g` fix the image of `E` in
`PadicAlgCl p`, and let `t : k` have the image `χ(g⁻¹)`, for the cyclotomic character `χ`. Let `x`
be a Hodge class of a functor `N` on `E`-algebras, and `ζ` a class on `p`-adic tests whose
restriction to pairs is the value of the Hodge–Tate map `λ_h` at the base change of `x` to `k`. Then
the pull-back of `ζ` along the twist by `g` has the same restriction to pairs as `t ^ h • ζ`. -/
theorem restrictToPairs_twist_galoisEquiv_eq_smul {ε : PreTilt 𝓞_ℂ_[p] p}
    (hε : ε.IsPrimitiveRootSystem) (hf : ∀ e, g (j (f e)) = j (f e)) {t : k}
    (ht : j t = algebraMap ℚ_[p] (PadicAlgCl p)
      (cyclotomicCharacter (PadicAlgCl p) p (g⁻¹).toRingEquiv : ℤ_[p]))
    (h q n : ℕ) (x : N.HodgeCohomology.{t₁} q)
    (ζ : ExtWithAction.{t₃}
      (genericAction ((fontaineThickeningProj 𝓞_ℂ_[p] p 2 two_ne_zero).comp ρ))
      (genericAlgFunctor ((fontaineThickeningProj 𝓞_ℂ_[p] p 2 two_ne_zero).comp ρ) ⋙
        CommAlgCat.restrictScalars f ⋙ N) n)
    (hζ : hodgeTateMap.{t₂, t₄} ((fontaineThickeningProj 𝓞_ℂ_[p] p 2 two_ne_zero).comp ρ)
        (pairAlgToSqZero (ker_fontaineTheta_eq_span_xi hε)
          (isUnit_algebraMap_fontaineTheta_frobeniusEquiv_symm_mu hε) ρ)
        (CommAlgCat.restrictScalars f ⋙ N) h q
        (ExtWithAction.toExt _ (N.hodgeCohomologyBaseChange.{t₁, t₂} f q x)) =
      restrictToPairs.{t₃, t₄} (ker_fontaineTheta_eq_span_xi hε)
        (isUnit_algebraMap_fontaineTheta_frobeniusEquiv_symm_mu hε) ρ
        (CommAlgCat.restrictScalars f ⋙ N) n (ExtWithAction.toExt _ ζ)) :
    restrictToPairs.{t₃, t₄} (ker_fontaineTheta_eq_span_xi hε)
        (isUnit_algebraMap_fontaineTheta_frobeniusEquiv_symm_mu hε) ρ
        (CommAlgCat.restrictScalars f ⋙ N) n
        (Functor.extComparison (PadicTest.twistFunctor (galoisEquiv g).toRingHom)
          (PadicTest.twistGenericAddCommGrpIso (galoisEquiv g).toRingHom).hom
          (Functor.whiskerRight (twistGenericAlgFunctorIso
            ((fontaineThickeningProj 𝓞_ℂ_[p] p 2 two_ne_zero).comp ρ) f (galoisEquiv g).toRingHom
            (awayNatCastMap_comp_fontaineThickeningProj_comp _ ρ f
              (fontaineThickeningMap_galoisEquiv_comp_comp hρ g hf))).inv N) n
          (ExtWithAction.toExt _ ζ)) =
      restrictToPairs.{t₃, t₄} (ker_fontaineTheta_eq_span_xi hε)
        (isUnit_algebraMap_fontaineTheta_frobeniusEquiv_symm_mu hε) ρ
        (CommAlgCat.restrictScalars f ⋙ N) n (ExtWithAction.toExt _ (t ^ h • ζ)) :=
  restrictToPairs_twist_eq_smul _ _ (galoisEquiv g).toRingHom
    (map_xi_mul_frobeniusEquiv_symm_mu_sub_mem_ker_fontaineTheta_sq hε g) ρ f
    (fontaineThickeningMap_galoisEquiv_comp_comp hρ g hf)
    (algebraMap_fontaineTheta_padicIntHom_cyclotomicCharacter_mul_fontaineThickeningProj_eq_one
      hρ g ht)
    N h q n x ζ hζ

end TauCeti.PadicTest.HodgeTatePair
