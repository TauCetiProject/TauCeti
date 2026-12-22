/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.RingTheory.Perfectoid.ACris.BDeRhamPlus
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.PadicComplex
public import TauCeti.RingTheory.Perfectoid.Integral.AbsolutelyIntegrallyClosed

/-!
# The Galois action on `B_dR⁺` of `ℂ_p`

For a field `K` inside the algebraic closure of `ℚ_p`, the action of `Gal(PadicAlgCl p / K)` on the
integers of `ℂ_p` induces, by the functoriality of Mathlib's `BDeRhamPlus`, an action on the de
Rham plus ring `B_dR⁺` by ring automorphisms, compatible with Fontaine's map `θ`. For a compatible
system `ε` of `p`-power roots of unity, this action multiplies the de Rham logarithm
`t = log [ε]` by the cyclotomic character: `σ t = χ(σ) t`. The cyclotomic character enters
through the finite levels of `ε`, so the proof compares `t` with the crystalline period of `A_cris`,
where `ℤ_p`-multiples of logarithms are computed `p`-adically.

## Main definitions and results

* `TauCeti.PadicComplexInt.bDeRhamPlusGaloisAction`: the Galois action on `B_dR⁺` by ring
  automorphisms.
* `TauCeti.PadicComplexInt.fontaineThetaBDeRhamPlus_bDeRhamPlusGaloisAction`: `θ` is equivariant.
* `TauCeti.PadicComplexInt.bDeRhamPlusGaloisAction_bDeRhamLogarithm`: `σ t = χ(σ) t`.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), §1.5.
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory*, §4.4.
-/

public noncomputable section

open _root_.WittVector

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

local notation "O" => 𝓞_ℂ_[p]
local notation "G" => (PadicAlgCl p ≃ₐ[K] PadicAlgCl p)

/-- The action of `Gal(PadicAlgCl p / K)` on the de Rham plus ring of `ℂ_p` by ring automorphisms,
induced by its action on the integers of `ℂ_p`: `σ` acts by the map induced by `galoisEquiv σ`,
with inverse the map induced by `(galoisEquiv σ).symm`. -/
def bDeRhamPlusGaloisAction : G →* RingAut (BDeRhamPlus O p) where
  toFun σ := RingEquiv.ofRingHom (bDeRhamPlusMap p (galoisEquiv σ).toRingHom)
    (bDeRhamPlusMap p (galoisEquiv σ).symm.toRingHom)
    (by rw [← bDeRhamPlusMap_comp, RingEquiv.toRingHom_comp_symm_toRingHom, bDeRhamPlusMap_id])
    (by rw [← bDeRhamPlusMap_comp, RingEquiv.symm_toRingHom_comp_toRingHom, bDeRhamPlusMap_id])
  map_one' := RingEquiv.ext fun x ↦ by
    rw [RingEquiv.ofRingHom_apply, galoisEquiv_one, RingEquiv.toRingHom_refl', bDeRhamPlusMap_id,
      RingHom.id_apply, RingAut.one_apply]
  map_mul' σ τ := RingEquiv.ext fun x ↦ by
    rw [RingAut.mul_apply, RingEquiv.ofRingHom_apply, RingEquiv.ofRingHom_apply,
      RingEquiv.ofRingHom_apply, galoisEquiv_mul_toRingHom, bDeRhamPlusMap_comp, RingHom.comp_apply]

/-- The action of `σ` is the map induced by the automorphism `galoisEquiv σ` of the integers. -/
theorem bDeRhamPlusGaloisAction_apply (σ : G) (x : BDeRhamPlus O p) :
    bDeRhamPlusGaloisAction σ x = bDeRhamPlusMap p (galoisEquiv σ).toRingHom x := by
  rfl

/-- On the image of `A_inf = W(O♭)`, the action is the induced action on Witt vectors of the
tilt. -/
@[simp]
theorem bDeRhamPlusGaloisAction_toBDeRhamPlus (σ : G) (w : _root_.WittVector p (PreTilt O p)) :
    bDeRhamPlusGaloisAction σ (toBDeRhamPlus O p w) =
      toBDeRhamPlus O p (_root_.WittVector.map (PreTilt.map p (galoisEquiv σ).toRingHom) w) :=
  bDeRhamPlusMap_toBDeRhamPlus p _ w

/-- Fontaine's map `θ : B_dR⁺ → O[1/p]` is equivariant for the Galois action. -/
@[simp]
theorem fontaineThetaBDeRhamPlus_bDeRhamPlusGaloisAction (σ : G) (x : BDeRhamPlus O p) :
    fontaineThetaBDeRhamPlus O p (bDeRhamPlusGaloisAction σ x) =
      Localization.awayNatCastMap p (galoisEquiv σ).toRingHom (fontaineThetaBDeRhamPlus O p x) :=
  fontaineThetaBDeRhamPlus_bDeRhamPlusMap p _ x

/-- **The Galois action multiplies `t` by the cyclotomic character.** For a compatible system `ε`
of `p`-power roots of unity in `ℂ_p`, the de Rham logarithm `t = log [ε]` satisfies
`σ t = χ(σ) t`, where `χ(σ) ∈ ℤ_p` acts on `B_dR⁺` through `ℤ_p → W(O♭) → B_dR⁺`. -/
theorem bDeRhamPlusGaloisAction_bDeRhamLogarithm {ε : PreTilt O p} (hε : ε.untilt = 1) (σ : G) :
    bDeRhamPlusGaloisAction σ (PreTilt.bDeRhamLogarithm ε hε) =
      toBDeRhamPlus O p (TauCeti.WittVector.padicIntHom p (PreTilt O p)
          (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv).val) *
        PreTilt.bDeRhamLogarithm ε hε := by
  -- A primitive root system supplies the generator `ξ` of `ker θ` used by the comparison.
  obtain ⟨η, hη⟩ := PreTilt.exists_isPrimitiveRootSystem (A := O) (p := p)
  rw [bDeRhamPlusGaloisAction_apply, PreTilt.bDeRhamPlusMap_bDeRhamLogarithm]
  refine PreTilt.bDeRhamLogarithm_eq_mul (ker_fontaineTheta_eq_span_xi hη)
    (PreTilt.isRegular_natCast_xi η
      hη.isPrimitiveRoot_untilt_frobeniusEquiv_symm).toIsWeaklyRegular _ _ _ _ _ fun k ↦ ?_
  rw [← (PreTilt.map p (galoisEquiv σ).toRingHom).map_iterate_frobeniusEquiv_symm p,
    PreTilt.untilt_natural]
  exact galoisEquiv_apply_eq_pow_of_pow_eq_one σ
    (by rw [PreTilt.untilt_iterate_frobeniusEquiv_symm_pow, hε])

end TauCeti.PadicComplexInt
