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

The comparison localizes `Completion.presentation` for any principal ideal using
`IsLocalization.algEquivOfAlgEquiv`. Its scalar structure follows that of `BCrisPlus`.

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

variable (p : ℕ) [Fact p.Prime]

section Presentation

variable {A : Type*} [CommRing A] [Algebra ℤ_[p] A] {I : Ideal A} {ξ : A}

local notation "D" => periodPDEnvelopeOfIdeal.Completion p I
local notation "P" => periodPDEnvelopeCompletion p A ξ

/-- The rationalized ideal envelope in the principal presentation given by `ξ`. -/
def rationalPresentation (hξ : I = Ideal.span {ξ}) :
    Localization.Away (p : D) ≃ₐ[A] Localization.Away (p : P) :=
  IsLocalization.algEquivOfAlgEquiv (M := Submonoid.powers (p : D))
    (T := Submonoid.powers (p : P)) _ _ (presentation p hξ)
    (by rw [Submonoid.map_powers, map_natCast])

@[simp]
theorem rationalPresentation_algebraMap (hξ : I = Ideal.span {ξ}) (a : D) :
    rationalPresentation p hξ (algebraMap D (Localization.Away (p : D)) a) =
      algebraMap P (Localization.Away (p : P)) (presentation p hξ a) := by
  unfold rationalPresentation
  rw [IsLocalization.algEquivOfAlgEquiv_eq]

@[simp]
theorem rationalPresentation_symm_algebraMap (hξ : I = Ideal.span {ξ}) (a : P) :
    (rationalPresentation p hξ).symm (algebraMap P (Localization.Away (p : P)) a) =
      algebraMap D (Localization.Away (p : D)) ((presentation p hξ).symm a) := by
  apply (rationalPresentation p hξ).injective
  simp

/-- The underlying map is the localization of the integral comparison. -/
theorem rationalPresentation_apply (hξ : I = Ideal.span {ξ}) (x : Localization.Away (p : D)) :
    rationalPresentation p hξ x =
      Localization.awayNatCastMap p (presentation p hξ).toRingHom x := by
  have h : (rationalPresentation p hξ).toRingHom =
      Localization.awayNatCastMap p (presentation p hξ).toRingHom := by
    refine (IsLocalization.algEquivOfAlgEquiv_eq_map
      (M := Submonoid.powers (p : D)) (T := Submonoid.powers (p : P))
      (h := presentation p hξ) (by rw [Submonoid.map_powers, map_natCast])).trans ?_
    exact IsLocalization.map_unique _ _ (Localization.awayNatCastMap_algebraMap p _)
  exact RingHom.congr_fun h x

/-- Rational scalars on the localized ideal envelope extend the integral scalars. -/
instance : Algebra ℚ_[p] (Localization.Away (p : D)) :=
  (IsLocalization.Away.lift (S := ℚ_[p]) (p : ℤ_[p])
    (g := algebraMap ℤ_[p] (Localization.Away (p : D))) (by
      rw [map_natCast]
      simpa only [map_natCast] using
        IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : D)) (p : D))).toAlgebra

instance : IsScalarTower ℤ_[p] ℚ_[p] (Localization.Away (p : D)) :=
  IsScalarTower.of_algebraMap_eq fun a ↦
    (IsLocalization.Away.lift_eq (p : ℤ_[p]) _ a).symm

end Presentation

/-- The principal presentation intertwines the two rational Frobenius maps. -/
theorem rationalPresentation_wittFrobenius {T : Type*} [CommRing T] [CharP T p] [PerfectRing T p]
    [Algebra ℤ_[p] (_root_.WittVector p T)] {I : Ideal (_root_.WittVector p T)}
    {ξ : _root_.WittVector p T} (hξ : I = Ideal.span {ξ})
    (x : Localization.Away (p : periodPDEnvelopeOfIdeal.Completion p I)) :
    rationalPresentation p hξ (Localization.awayNatCastMap p
      (frobeniusLift p I _root_.WittVector.frobenius
        (_root_.WittVector.isFrobeniusLift_frobenius p T)) x) =
      Localization.awayNatCastMap p (periodPDEnvelopeCompletion.wittFrobenius p T ξ)
        (rationalPresentation p hξ x) := by
  rw [rationalPresentation_apply, rationalPresentation_apply]
  exact TauCeti.Localization.awayNatCastMap_apply_eq_of_comp_eq p
    (presentation_wittFrobenius p hξ) x

variable {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R]
  {ξ η : _root_.WittVector p (PreTilt R p)}

local notation "W" => _root_.WittVector p (PreTilt R p)
local notation "Iθ" => RingHom.ker (_root_.WittVector.fontaineTheta R p)
local notation "D" => periodPDEnvelopeOfIdeal.Completion p Iθ
local notation "B" => Localization.Away (p : D)

@[simp]
theorem rationalPresentation_algebraMap_padic (hξ : Iθ = Ideal.span {ξ}) (q : ℚ_[p]) :
    rationalPresentation p hξ (algebraMap ℚ_[p] B q) =
      algebraMap ℚ_[p] (BCrisPlus p ξ) q := by
  have h : (rationalPresentation p hξ).toRingHom.comp (algebraMap ℚ_[p] B) =
      algebraMap ℚ_[p] (BCrisPlus p ξ) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : ℤ_[p]))
    ext z
    simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p]]
    rw [IsScalarTower.algebraMap_apply ℤ_[p] W B,
      IsScalarTower.algebraMap_apply ℤ_[p] W (BCrisPlus p ξ)]
    exact AlgEquiv.commutes _ _
  exact DFunLike.congr_fun h q

variable {S : Type*} [CommRing S] [Fact ¬IsUnit (p : S)]
  [IsAdicComplete (Ideal.span {(p : S)}) S]

local notation "Iθ'" => RingHom.ker (_root_.WittVector.fontaineTheta S p)
local notation "Wmap" f => _root_.WittVector.map (PreTilt.map p f)

/-- Pulling Fontaine's kernel back along the Witt map detects the kernel of the
untilt map after applying Fontaine's homomorphism. -/
theorem _root_.WittVector.comap_ker_fontaineTheta (f : R →+* S) :
    (Iθ').comap (Wmap f) = (RingHom.ker f).comap (_root_.WittVector.fontaineTheta R p) := by
  rw [RingHom.comap_ker, _root_.WittVector.theta_natural_comp, RingHom.comap_ker]

local notation "kerMap" f =>
  le_trans (Ideal.ker_le_comap _) (ge_of_eq (_root_.WittVector.comap_ker_fontaineTheta p f))

/-- Every map of untilts induces the same rational map in any pair of principal
presentations. This includes the action of automorphisms on the plus ring. -/
theorem rationalPresentation_awayNatCastMap_map {ζ : _root_.WittVector p (PreTilt S p)}
    (hξ : Iθ = Ideal.span {ξ}) (hζ : Iθ' = Ideal.span {ζ}) (f : R →+* S) (x : B) :
    rationalPresentation p hζ (Localization.awayNatCastMap p (map p (Wmap f) (kerMap f)) x) =
      BCrisPlus.map p hξ hζ f (rationalPresentation p hξ x) := by
  rw [rationalPresentation_apply, rationalPresentation_apply, BCrisPlus.map_def]
  apply TauCeti.Localization.awayNatCastMap_apply_eq_of_comp_eq
  rw [ACris.map_def]
  exact RingHom.ext (presentation_map p (Wmap f) (kerMap f) hξ hζ)

/-- Changing the principal generator is the identity on the rational ideal envelope. -/
@[simp]
theorem map_id_rationalPresentation (hξ : Iθ = Ideal.span {ξ}) (hη : Iθ = Ideal.span {η})
    (x : B) :
    BCrisPlus.map p hξ hη (RingHom.id R) (rationalPresentation p hξ x) =
      rationalPresentation p hη x := by
  rw [← rationalPresentation_awayNatCastMap_map p hξ hη (RingHom.id R)]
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

@[simp]
theorem rationalPresentation_symm_unramifiedConstants (hξ : Iθ = Ideal.span {ξ}) (x : K(p, k)) :
    (rationalPresentation p hξ).symm (BCrisPlus.unramifiedConstants p ξ ι x) =
      rationalUnramifiedConstants p ι x := by
  apply (rationalPresentation p hξ).injective
  simp

@[simp]
theorem rationalUnramifiedConstants_padicMap (q : ℚ_[p]) :
    rationalUnramifiedConstants p ι (TauCeti.WittVector.FractionRing.padicMap p k q) =
      algebraMap ℚ_[p] B q := by
  have h : (rationalUnramifiedConstants p ι).comp (TauCeti.WittVector.FractionRing.padicMap p k) =
      algebraMap ℚ_[p] B := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : ℤ_[p]))
    ext z
    simp only [RingHom.comp_apply]
    rw [← IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p],
      PadicInt.algebraMap_apply, TauCeti.WittVector.FractionRing.padicMap_coe,
      rationalUnramifiedConstants_algebraMap, TauCeti.WittVector.map_padicConstants,
      IsScalarTower.algebraMap_apply ℤ_[p] W B, TauCeti.WittVector.algebraMap_eq_padicConstants]
  exact DFunLike.congr_fun h q

/-- The unramified field embeds for every p-torsion-free untilt. -/
theorem rationalUnramifiedConstants_injective (hp : IsRegular (p : R)) :
    Function.Injective (rationalUnramifiedConstants p ι) := by
  have : Nontrivial R := not_subsingleton_iff_nontrivial.mp fun h ↦
    (Fact.out : ¬IsUnit (p : R)) (isUnit_of_subsingleton _)
  have : Nontrivial (Localization.Away (p : R)) :=
    (IsLocalization.injective _ (Submonoid.powers_le.mpr hp.mem_nonZeroDivisors)).nontrivial
  let θ := _root_.WittVector.fontaineTheta R p
  let := (θ.comp (algebraMap ℤ_[p] W)).toAlgebra
  let g := map p θ (J := ⊥) (I := Iθ) le_rfl
  let e := presentation p (Ideal.span_singleton_eq_bot.mpr (rfl : (0 : R) = 0)).symm
  let a := (RingHom.id R).augmentPeriodPDEnvelopeCompletion (p := p) (map_zero _) hp
  have : Nontrivial B :=
    (Localization.awayNatCastMap p (a.comp (e.toRingHom.comp g))).domain_nontrivial
  exact (rationalUnramifiedConstants p ι).injective

/-- Rational coefficients are natural in the untilt. In particular, an automorphism
fixing the Cohen map fixes the unramified field pointwise. -/
@[simp]
theorem awayNatCastMap_map_rationalUnramifiedConstants (f : R →+* S)
    (x : K(p, k)) :
    Localization.awayNatCastMap p (map p (Wmap f) (kerMap f)) (rationalUnramifiedConstants p ι x) =
      rationalUnramifiedConstants p (f.comp ι) x := by
  have he : (Localization.awayNatCastMap p (map p (Wmap f) (kerMap f))).comp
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
