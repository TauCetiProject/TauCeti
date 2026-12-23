/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.IdealEnvelope.Functoriality
public import TauCeti.RingTheory.Perfectoid.ACris.Constants
public import TauCeti.RingTheory.Perfectoid.ACris.TateModule

/-!
# Rational presentations of the crystalline envelope

Inverting `p` in the completed envelope of Fontaine's kernel identifies it with
`BCrisPlus p ξ` for each generator `ξ`. The comparison fixes Witt vectors and
intertwines Frobenius. The unramified coefficient field maps directly into the
localized ideal envelope, and every presentation recovers the usual coefficient map.

The rational Tate logarithms pulled back from two principal presentations agree.
Thus the denominators for the crystalline localization can be tested in either
presentation, without fixing a basis of the Tate module.

See Fontaine, *Le corps des périodes p-adiques*, §2.3, and Brinon and Conrad,
*CMI summer school notes on p-adic Hodge theory*, §9.1.
-/

public noncomputable section

namespace TauCeti.periodPDEnvelopeOfIdeal.Completion

open TauCeti.Perfectoid
open scoped ACris Isocrystal TensorProduct

variable (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R]
  {ξ η : _root_.WittVector p (PreTilt R p)}

local notation "W" => _root_.WittVector p (PreTilt R p)
local notation "Iθ" => RingHom.ker (_root_.WittVector.fontaineTheta R p)
local notation "D" => periodPDEnvelopeOfIdeal.Completion p Iθ
local notation "B" => Localization.Away (p : D)

/-- The rationalized ideal envelope in the principal presentation given by `ξ`. -/
def rationalPresentation (hξ : Iθ = Ideal.span {ξ}) : B ≃ₐ[W] BCrisPlus p ξ :=
  IsLocalization.algEquivOfAlgEquiv (M := Submonoid.powers (p : D))
    (T := Submonoid.powers (p : ACris p ξ)) _ _ (presentation p hξ)
    (by rw [Submonoid.map_powers, map_natCast])

@[simp]
theorem rationalPresentation_algebraMap (hξ : Iθ = Ideal.span {ξ}) (a : D) :
    rationalPresentation p hξ (algebraMap D B a) =
      algebraMap (ACris p ξ) (BCrisPlus p ξ) (presentation p hξ a) := by
  unfold rationalPresentation
  rw [IsLocalization.algEquivOfAlgEquiv_eq]

/-- The principal presentation intertwines the two rational Frobenius maps. -/
theorem rationalPresentation_wittFrobenius (hξ : Iθ = Ideal.span {ξ}) (x : B) :
    rationalPresentation p hξ (Localization.awayNatCastMap p
      (frobeniusLift p Iθ _root_.WittVector.frobenius
        (_root_.WittVector.isFrobeniusLift_frobenius p (PreTilt R p))) x) =
      Localization.awayNatCastMap p
        (periodPDEnvelopeCompletion.wittFrobenius p (PreTilt R p) ξ)
        (rationalPresentation p hξ x) := by
  have he : (rationalPresentation p hξ).toRingHom =
      Localization.awayNatCastMap p (presentation p hξ).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : D))
    apply RingHom.ext
    intro a
    simp
  exact (RingHom.congr_fun he _).trans
    ((TauCeti.Localization.awayNatCastMap_apply_eq_of_comp_eq p
      (presentation_wittFrobenius p hξ) x).trans
        (congrArg _ (RingHom.congr_fun he x).symm))

variable {S : Type*} [CommRing S] [Fact ¬IsUnit (p : S)]
  [IsAdicComplete (Ideal.span {(p : S)}) S]

local notation "Iθ'" => RingHom.ker (_root_.WittVector.fontaineTheta S p)
local notation "Wmap" f => _root_.WittVector.map (PreTilt.map p f)

/-- Every map of untilts induces the same rational map in any pair of principal
presentations. This includes the action of automorphisms on the plus ring. -/
theorem rationalPresentation_awayNatCastMap_map {ζ : _root_.WittVector p (PreTilt S p)}
    (hξ : Iθ = Ideal.span {ξ}) (hζ : Iθ' = Ideal.span {ζ}) (f : R →+* S)
    (hf : Iθ ≤ (Iθ').comap (Wmap f)) (x : B) :
    rationalPresentation p hζ (Localization.awayNatCastMap p (map p (Wmap f) hf) x) =
      BCrisPlus.map p hξ hζ f (rationalPresentation p hξ x) := by
  have he : (rationalPresentation p hζ).toRingHom.comp
      (Localization.awayNatCastMap p (map p (Wmap f) hf)) =
      (BCrisPlus.map p hξ hζ f).comp (rationalPresentation p hξ).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : D))
    apply RingHom.ext
    intro a
    simp only [RingEquiv.toRingHom_eq_coe, AlgEquiv.toRingEquiv_toRingHom, RingHom.coe_comp,
      RingHom.coe_coe, Function.comp_apply, Localization.awayNatCastMap_algebraMap,
      rationalPresentation_algebraMap, BCrisPlus.map_algebraMap, ACris.map_def]
    exact congrArg (algebraMap (ACris p ζ) (BCrisPlus p ζ))
      (presentation_map p (Wmap f) hf hξ hζ a)
  exact RingHom.congr_fun he x

/-- Changing the principal generator is the identity on the rational ideal envelope. -/
@[simp]
theorem map_id_rationalPresentation (hξ : Iθ = Ideal.span {ξ}) (hη : Iθ = Ideal.span {η})
    (x : B) :
    BCrisPlus.map p hξ hη (RingHom.id R) (rationalPresentation p hξ x) =
      rationalPresentation p hη x := by
  rw [← rationalPresentation_awayNatCastMap_map p hξ hη (RingHom.id R) (by simp)]
  simp [Localization.awayNatCastMap_id]

/-- The rational logarithm of a Tate vector gives the same element of the localized
ideal envelope in every principal presentation. -/
theorem rationalPresentation_symm_rationalTateLogarithm
    (hξ : Iθ = Ideal.span {ξ}) (hη : Iθ = Ideal.span {η})
    (x : ℚ_[p] ⊗[ℤ_[p]] TateModule p (Additive Rˣ)) :
    (rationalPresentation p hξ).symm (rationalTateLogarithm p hξ x) =
      (rationalPresentation p hη).symm (rationalTateLogarithm p hη x) := by
  apply (rationalPresentation p hη).injective
  rw [← map_id_rationalPresentation p hξ hη, AlgEquiv.apply_symm_apply,
    AlgEquiv.apply_symm_apply]
  simp

/-- The multiplicative submonoid generated by nonzero rational Tate periods pulls
back to the same denominators in the rational ideal envelope for all generators. -/
theorem map_symm_rationalPresentation_tatePeriods_eq
    (hξ : Iθ = Ideal.span {ξ}) (hη : Iθ = Ideal.span {η}) :
    (Submonoid.closure (Set.range (rationalTateLogarithm p hξ) \ {0})).map
        (rationalPresentation p hξ).symm =
      (Submonoid.closure (Set.range (rationalTateLogarithm p hη) \ {0})).map
        (rationalPresentation p hη).symm := by
  rw [MonoidHom.map_mclosure, MonoidHom.map_mclosure]
  congr 1
  have himage (ζ : W) (hζ : Iθ = Ideal.span {ζ}) :
      (rationalPresentation p hζ).symm ''
          (Set.range (rationalTateLogarithm p hζ) \ {0}) =
        Set.range ((rationalPresentation p hζ).symm ∘ rationalTateLogarithm p hζ)
          \ {0} := by
    rw [Set.range_comp]
    simpa only [Set.image_singleton, map_zero] using
      Set.image_sdiff (rationalPresentation p hζ).symm.injective
        (Set.range (rationalTateLogarithm p hζ)) {0}
  rw [himage ξ hξ, himage η hη]
  exact congrArg (fun f ↦ Set.range f \ {0})
    (funext (rationalPresentation_symm_rationalTateLogarithm p hξ hη))

section Constants

variable {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
  (ι : _root_.WittVector p k →+* R)

local notation "j" => _root_.WittVector.map (Equiv.symm (PreTilt.wittVectorHomEquiv p k R) ι)

/-- The unramified coefficient map into the rational envelope of Fontaine's kernel.
It depends on the Cohen map `ι` but requires no generator of the kernel. -/
def rationalUnramifiedConstants : K(p, k) →+* B :=
  IsLocalization.Away.lift (p : _root_.WittVector p k)
    (g := (algebraMap W B).comp j) (by
      rw [map_natCast]
      simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := B) (p : D))

@[simp]
theorem rationalUnramifiedConstants_algebraMap (x : _root_.WittVector p k) :
    rationalUnramifiedConstants p ι (algebraMap (_root_.WittVector p k) K(p, k) x) =
      algebraMap W B (j x) :=
  IsLocalization.Away.lift_eq (p : _root_.WittVector p k) _ x

/-- The coefficient map agrees with the one in each principal plus ring. -/
@[simp]
theorem rationalPresentation_rationalUnramifiedConstants (hξ : Iθ = Ideal.span {ξ})
    (x : K(p, k)) :
    rationalPresentation p hξ (rationalUnramifiedConstants p ι x) =
      BCrisPlus.unramifiedConstants p ξ ι x := by
  have he : (rationalPresentation p hξ).toRingHom.comp
      (rationalUnramifiedConstants p ι) = BCrisPlus.unramifiedConstants p ξ ι := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : _root_.WittVector p k))
    apply RingHom.ext
    intro w
    simp [ACris.unramifiedConstants_apply, IsScalarTower.algebraMap_apply W (ACris p ξ)
      (BCrisPlus p ξ)]
  exact RingHom.congr_fun he x

/-- The unramified field embeds if the untilt is p-torsion-free and the Fontaine
kernel is principal. -/
theorem rationalUnramifiedConstants_injective (h : (Iθ).IsPrincipal) (hp : IsRegular (p : R)) :
    Function.Injective (rationalUnramifiedConstants p ι) := by
  obtain ⟨ξ, hξ⟩ := h.principal
  have hzero : _root_.WittVector.fontaineTheta R p ξ = 0 :=
    RingHom.mem_ker.mp (hξ ▸ Ideal.mem_span_singleton_self ξ)
  intro a b hab
  apply BCrisPlus.unramifiedConstants_injective p ι hzero hp
  simpa only [rationalPresentation_rationalUnramifiedConstants] using
    congrArg (rationalPresentation p hξ) hab

/-- Rational coefficients are natural in the untilt. In particular, an automorphism
fixing the Cohen map fixes the unramified field pointwise. -/
@[simp]
theorem awayNatCastMap_map_rationalUnramifiedConstants (f : R →+* S)
    (hf : Iθ ≤ (Iθ').comap (Wmap f)) (x : K(p, k)) :
    Localization.awayNatCastMap p (map p (Wmap f) hf) (rationalUnramifiedConstants p ι x) =
      rationalUnramifiedConstants p (f.comp ι) x := by
  have he : (Localization.awayNatCastMap p (map p (Wmap f) hf)).comp
      (rationalUnramifiedConstants p ι) = rationalUnramifiedConstants p (f.comp ι) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : _root_.WittVector p k))
    apply RingHom.ext
    intro w
    simp only [RingHom.comp_apply, rationalUnramifiedConstants_algebraMap]
    rw [IsScalarTower.algebraMap_apply W D B, Localization.awayNatCastMap_algebraMap,
      map_algebraMap, ← IsScalarTower.algebraMap_apply]
    rw [← PreTilt.map_comp_wittVectorHomEquiv_symm, _root_.WittVector.map_comp, RingHom.comp_apply]
  exact RingHom.congr_fun he x

/-- Frobenius on the rational envelope restricts to Witt Frobenius on coefficients. -/
@[simp]
theorem awayNatCastMap_frobeniusLift_rationalUnramifiedConstants (x : K(p, k)) :
    Localization.awayNatCastMap p (frobeniusLift p Iθ _root_.WittVector.frobenius
      (_root_.WittVector.isFrobeniusLift_frobenius p (PreTilt R p)))
      (rationalUnramifiedConstants p ι x) = rationalUnramifiedConstants p ι (φ(p, k) x) := by
  have he : (Localization.awayNatCastMap p (frobeniusLift p Iθ _root_.WittVector.frobenius
      (_root_.WittVector.isFrobeniusLift_frobenius p (PreTilt R p)))).comp
      (rationalUnramifiedConstants p ι) = (rationalUnramifiedConstants p ι).comp φ(p, k) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : _root_.WittVector p k))
    apply RingHom.ext
    intro w
    simp [IsScalarTower.algebraMap_apply W D B, _root_.WittVector.map_frobenius]
  exact RingHom.congr_fun he x

end Constants

end TauCeti.periodPDEnvelopeOfIdeal.Completion
