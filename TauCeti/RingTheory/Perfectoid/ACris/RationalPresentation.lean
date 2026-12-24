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
  Localization.awayPadicAlgebra p D

instance : IsScalarTower ℤ_[p] ℚ_[p] (Localization.Away (p : D)) :=
  Localization.isScalarTower_awayPadicAlgebra p D

/-- Rational scalars on the principal localization for the comparison over ℚ_[p]. -/
local instance : Algebra ℚ_[p] (Localization.Away (p : P)) :=
  Localization.awayPadicAlgebra p P

local instance : IsScalarTower ℤ_[p] ℚ_[p] (Localization.Away (p : P)) :=
  Localization.isScalarTower_awayPadicAlgebra p P

/-- The principal comparison as an equivalence over the rational p-adic scalars. -/
def rationalPresentationPadic (hξ : I = Ideal.span {ξ}) :
    Localization.Away (p : D) ≃ₐ[ℚ_[p]] Localization.Away (p : P) :=
  ((rationalPresentation p hξ).restrictScalars ℤ_[p]).extendScalarsOfIsLocalization
    ℚ_[p] (Submonoid.powers (p : ℤ_[p]))

@[simp]
theorem rationalPresentationPadic_apply (hξ : I = Ideal.span {ξ}) (x : Localization.Away (p : D)) :
    rationalPresentationPadic p hξ x = rationalPresentation p hξ x := (rfl)

@[simp]
theorem rationalPresentationPadic_symm_apply (hξ : I = Ideal.span {ξ})
    (x : Localization.Away (p : P)) :
    (rationalPresentationPadic p hξ).symm x = (rationalPresentation p hξ).symm x := (rfl)

@[simp]
theorem rationalPresentation_algebraMap_padic (hξ : I = Ideal.span {ξ}) (q : ℚ_[p]) :
    rationalPresentation p hξ (algebraMap ℚ_[p] (Localization.Away (p : D)) q) =
      algebraMap ℚ_[p] (Localization.Away (p : P)) q :=
  (rationalPresentationPadic p hξ).commutes q

@[simp]
theorem rationalPresentation_symm_algebraMap_padic (hξ : I = Ideal.span {ξ}) (q : ℚ_[p]) :
    (rationalPresentation p hξ).symm (algebraMap ℚ_[p] (Localization.Away (p : P)) q) =
      algebraMap ℚ_[p] (Localization.Away (p : D)) q :=
  (rationalPresentationPadic p hξ).symm.commutes q

end Presentation

section Frobenius

variable {T : Type*} [CommRing T] [CharP T p] [PerfectRing T p]
  [Algebra ℤ_[p] (_root_.WittVector p T)] (I : Ideal (_root_.WittVector p T))

local notation "D" => periodPDEnvelopeOfIdeal.Completion p I
local notation "B" => Localization.Away (p : D)

/-- Witt Frobenius on the rationalized completed envelope. -/
def rationalFrobenius : B →+* B :=
  Localization.awayNatCastMap p (frobeniusLift p I _root_.WittVector.frobenius
    (_root_.WittVector.isFrobeniusLift_frobenius p T))

theorem rationalFrobenius_def :
    rationalFrobenius p I = Localization.awayNatCastMap p (frobeniusLift p I
      _root_.WittVector.frobenius (_root_.WittVector.isFrobeniusLift_frobenius p T)) := (rfl)

@[simp]
theorem rationalFrobenius_algebraMap (x : D) :
    rationalFrobenius p I (algebraMap D B x) =
      algebraMap D B (frobeniusLift p I _root_.WittVector.frobenius
        (_root_.WittVector.isFrobeniusLift_frobenius p T) x) :=
  Localization.awayNatCastMap_algebraMap p _ x

@[simp]
theorem rationalFrobenius_algebraMap_wittVector (w : _root_.WittVector p T) :
    rationalFrobenius p I (algebraMap (_root_.WittVector p T) B w) =
      algebraMap (_root_.WittVector p T) B (_root_.WittVector.frobenius w) := by
  rw [IsScalarTower.algebraMap_apply _ D B, rationalFrobenius_algebraMap,
    frobeniusLift_algebraMap, ← IsScalarTower.algebraMap_apply]

@[simp]
theorem rationalFrobenius_algebraMap_padic (q : ℚ_[p]) :
    rationalFrobenius p I (algebraMap ℚ_[p] B q) = algebraMap ℚ_[p] B q := by
  have h (z : ℤ_[p]) : rationalFrobenius p I (algebraMap ℤ_[p] B z) = algebraMap ℤ_[p] B z := by
    rw [IsScalarTower.algebraMap_apply ℤ_[p] (_root_.WittVector p T) B,
      rationalFrobenius_algebraMap_wittVector, TauCeti.WittVector.algebraMap_eq_padicConstants,
      TauCeti.WittVector.frobenius_padicConstants]
  let g : B →ₐ[ℤ_[p]] B := { rationalFrobenius p I with commutes' := h }
  exact (g.extendScalarsOfIsLocalization ℚ_[p] (Submonoid.powers (p : ℤ_[p]))).commutes q

/-- The principal presentation intertwines the two rational Frobenius maps. -/
theorem rationalPresentation_wittFrobenius {I : Ideal (_root_.WittVector p T)}
    {ξ : _root_.WittVector p T} (hξ : I = Ideal.span {ξ})
    (x : Localization.Away (p : periodPDEnvelopeOfIdeal.Completion p I)) :
    rationalPresentation p hξ (rationalFrobenius p I x) =
      Localization.awayNatCastMap p (periodPDEnvelopeCompletion.wittFrobenius p T ξ)
        (rationalPresentation p hξ x) := by
  rw [rationalPresentation_apply, rationalPresentation_apply]
  exact TauCeti.Localization.awayNatCastMap_apply_eq_of_comp_eq p
    (presentation_wittFrobenius p hξ) x

end Frobenius

variable {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R]
  {ξ η : _root_.WittVector p (PreTilt R p)}

local notation "W" => _root_.WittVector p (PreTilt R p)
local notation "Iθ" => RingHom.ker (_root_.WittVector.fontaineTheta R p)
local notation "D" => periodPDEnvelopeOfIdeal.Completion p Iθ
local notation "B" => Localization.Away (p : D)

variable {S : Type*} [CommRing S] [Fact ¬IsUnit (p : S)]
  [IsAdicComplete (Ideal.span {(p : S)}) S]

local notation "Iθ'" => RingHom.ker (_root_.WittVector.fontaineTheta S p)
local notation "Wmap" f => _root_.WittVector.map (PreTilt.map p f)

/-- Pulling Fontaine's kernel back along the Witt map detects the kernel of the
untilt map after applying Fontaine's homomorphism. -/
theorem _root_.WittVector.comap_ker_fontaineTheta (f : R →+* S) :
    (Iθ').comap (Wmap f) = (RingHom.ker f).comap (_root_.WittVector.fontaineTheta R p) := by
  rw [RingHom.comap_ker, _root_.WittVector.theta_natural_comp, RingHom.comap_ker]

local notation "D'" => periodPDEnvelopeOfIdeal.Completion p Iθ'
local notation "B'" => Localization.Away (p : D')

/-- The map on rational envelopes induced by a homomorphism of untilts. -/
def rationalMap (f : R →+* S) : B →+* B' :=
  Localization.awayNatCastMap p (map p (Wmap f)
    ((Ideal.ker_le_comap _).trans_eq (_root_.WittVector.comap_ker_fontaineTheta p f).symm))

/-- Any proof of kernel preservation gives the same localized map. -/
theorem rationalMap_def (f : R →+* S) (hf : Iθ ≤ (Iθ').comap (Wmap f)) :
    rationalMap p f = Localization.awayNatCastMap p (map p (Wmap f) hf) := (rfl)

@[simp]
theorem rationalMap_id : rationalMap p (RingHom.id R) = RingHom.id B := by
  simp [rationalMap, Localization.awayNatCastMap_id]

/-- Rational envelope maps compose functorially. -/
theorem rationalMap_comp {T : Type*} [CommRing T] [Fact ¬IsUnit (p : T)]
    [IsAdicComplete (Ideal.span {(p : T)}) T] (g : S →+* T) (f : R →+* S) :
    rationalMap p (g.comp f) = (rationalMap p g).comp (rationalMap p f) := by
  unfold rationalMap
  rw [← Localization.awayNatCastMap_comp, ← map_comp]
  simp only [PreTilt.map_comp, _root_.WittVector.map_comp]

@[simp]
theorem rationalMap_algebraMap_completion (f : R →+* S) (x : D) :
    rationalMap p f (algebraMap D B x) =
      algebraMap D' B' (map p (Wmap f)
        ((Ideal.ker_le_comap _).trans_eq (_root_.WittVector.comap_ker_fontaineTheta p f).symm) x) :=
  Localization.awayNatCastMap_algebraMap p _ x

@[simp]
theorem rationalMap_algebraMap (f : R →+* S) (w : W) :
    rationalMap p f (algebraMap W B w) =
      algebraMap (_root_.WittVector p (PreTilt S p)) B' ((Wmap f) w) := by
  rw [IsScalarTower.algebraMap_apply W D B, rationalMap_algebraMap_completion,
    map_algebraMap, ← IsScalarTower.algebraMap_apply]

@[simp]
theorem rationalMap_algebraMap_padic (f : R →+* S) (q : ℚ_[p]) :
    rationalMap p f (algebraMap ℚ_[p] B q) = algebraMap ℚ_[p] B' q := by
  have h (z : ℤ_[p]) : rationalMap p f (algebraMap ℤ_[p] B z) = algebraMap ℤ_[p] B' z := by
    rw [IsScalarTower.algebraMap_apply ℤ_[p] W B, rationalMap_algebraMap,
      IsScalarTower.algebraMap_apply ℤ_[p] (_root_.WittVector p (PreTilt S p)) B']
    exact congrArg _ (TauCeti.WittVector.map_padicIntHom p (PreTilt.map p f) z)
  let g : B →ₐ[ℤ_[p]] B' := { rationalMap p f with commutes' := h }
  exact (g.extendScalarsOfIsLocalization ℚ_[p] (Submonoid.powers (p : ℤ_[p]))).commutes q

/-- Maps of untilts intertwine rational Frobenius without choosing kernel generators. -/
theorem rationalMap_rationalFrobenius (f : R →+* S) (x : B) :
    rationalMap p f (rationalFrobenius p Iθ x) =
      rationalFrobenius p Iθ' (rationalMap p f x) := by
  unfold rationalMap rationalFrobenius
  apply TauCeti.Localization.awayNatCastMap_apply_eq_of_comp_eq
  symm
  refine RingHom.ext (frobeniusLift_map p Iθ _ _ _ _ (Wmap f) _ ?_)
  exact RingHom.ext fun w ↦ (_root_.WittVector.map_frobenius _ w).symm

/-- Every map of untilts induces the same rational map in any pair of principal
presentations. This includes the action of automorphisms on the plus ring. -/
theorem rationalPresentation_rationalMap {ζ : _root_.WittVector p (PreTilt S p)}
    (hξ : Iθ = Ideal.span {ξ}) (hζ : Iθ' = Ideal.span {ζ}) (f : R →+* S) (x : B) :
    rationalPresentation p hζ (rationalMap p f x) =
      BCrisPlus.map p hξ hζ f (rationalPresentation p hξ x) := by
  rw [rationalMap, rationalPresentation_apply, rationalPresentation_apply, BCrisPlus.map_def]
  apply TauCeti.Localization.awayNatCastMap_apply_eq_of_comp_eq
  rw [ACris.map_def]
  exact RingHom.ext (presentation_map p (Wmap f) _ hξ hζ)

/-- Changing the principal generator is the identity on the rational ideal envelope. -/
@[simp]
theorem map_id_rationalPresentation (hξ : Iθ = Ideal.span {ξ}) (hη : Iθ = Ideal.span {η})
    (x : B) :
    BCrisPlus.map p hξ hη (RingHom.id R) (rationalPresentation p hξ x) =
      rationalPresentation p hη x := by
  rw [← rationalPresentation_rationalMap p hξ hη (RingHom.id R)]
  simp

/-- The rational logarithm of a Tate vector gives the same element of the localized
ideal envelope in every principal presentation. -/
theorem rationalPresentation_symm_rationalTateLogarithm
    (hξ : Iθ = Ideal.span {ξ}) (hη : Iθ = Ideal.span {η}) :
    (rationalPresentationPadic p hξ).symm.toLinearMap ∘ₗ rationalTateLogarithm p hξ =
      (rationalPresentationPadic p hη).symm.toLinearMap ∘ₗ rationalTateLogarithm p hη := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, rationalPresentationPadic_symm_apply]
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
  apply congrArg (fun f ↦ Set.range f \ {0})
  funext x
  simpa only [Function.comp_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    rationalPresentationPadic_symm_apply] using
    DFunLike.congr_fun (rationalPresentation_symm_rationalTateLogarithm p hξ hη) x

section Constants

variable {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
  (ι : _root_.WittVector p k →+* R)

local notation "j" => _root_.WittVector.map (Equiv.symm (PreTilt.wittVectorHomEquiv p k R) ι)

/-- The unramified coefficient map into the rational envelope of Fontaine's kernel.
It depends on the Cohen map `ι` but requires no generator of the kernel. -/
def rationalUnramifiedConstants : K(p, k) →+* B :=
  Localization.awayUnramifiedConstants p D ι

theorem rationalUnramifiedConstants_def :
    rationalUnramifiedConstants p ι = Localization.awayUnramifiedConstants p D ι :=
  (rfl)

@[simp]
theorem rationalUnramifiedConstants_algebraMap (x : _root_.WittVector p k) :
    rationalUnramifiedConstants p ι (algebraMap (_root_.WittVector p k) K(p, k) x) =
      algebraMap W B (j x) :=
  Localization.awayUnramifiedConstants_algebraMap p D ι x

/-- The coefficient map agrees with the one in each principal plus ring. -/
@[simp]
theorem rationalPresentation_rationalUnramifiedConstants (hξ : Iθ = Ideal.span {ξ})
    (x : K(p, k)) :
    rationalPresentation p hξ (rationalUnramifiedConstants p ι x) =
      BCrisPlus.unramifiedConstants p ξ ι x := by
  rw [BCrisPlus.unramifiedConstants_def]
  refine Localization.map_awayUnramifiedConstants p D ι (ACris p ξ) (RingHom.id R)
    (rationalPresentation p hξ).toRingHom (fun w ↦ ?_) x
  simp

@[simp]
theorem rationalPresentation_symm_unramifiedConstants (hξ : Iθ = Ideal.span {ξ}) (x : K(p, k)) :
    (rationalPresentation p hξ).symm (BCrisPlus.unramifiedConstants p ξ ι x) =
      rationalUnramifiedConstants p ι x := by
  apply (rationalPresentation p hξ).injective
  simp

@[simp]
theorem rationalUnramifiedConstants_padicMap (q : ℚ_[p]) :
    rationalUnramifiedConstants p ι (TauCeti.WittVector.FractionRing.padicMap p k q) =
      algebraMap ℚ_[p] B q :=
  Localization.awayUnramifiedConstants_padicMap p D ι q

/-- The rational envelope is nontrivial because Fontaine's map extends to an
augmentation into the untilt after inverting p. -/
theorem nontrivial_rationalEnvelope (hp : IsRegular (p : R)) : Nontrivial B := by
  let θ := _root_.WittVector.fontaineTheta R p
  -- Equip R with the scalars induced by θ to form the envelope of the zero ideal.
  let := (θ.comp (algebraMap ℤ_[p] W)).toAlgebra
  have : Nontrivial R := not_subsingleton_iff_nontrivial.mp fun h ↦
    (Fact.out : ¬IsUnit (p : R)) (isUnit_of_subsingleton _)
  let g := map p θ (J := ⊥) (I := Iθ) (Ideal.ker_le_comap θ)
  let e := presentation p (Ideal.span_singleton_eq_bot.mpr (rfl : (0 : R) = 0)).symm
  let a := (RingHom.id R).augmentPeriodPDEnvelopeCompletion (p := p) (map_zero _) hp
  exact Localization.nontrivial_away_of_map p (a.comp (e.toRingHom.comp g))
    fun ⟨n, hn⟩ ↦ (hp.pow n).ne_zero hn

/-- The unramified field embeds for every p-torsion-free untilt. -/
theorem rationalUnramifiedConstants_injective (hp : IsRegular (p : R)) :
    Function.Injective (rationalUnramifiedConstants p ι) := by
  have := nontrivial_rationalEnvelope p hp
  exact (rationalUnramifiedConstants p ι).injective

/-- Rational coefficients are natural in the untilt. In particular, an automorphism
fixing the Cohen map fixes the unramified field pointwise. -/
@[simp]
theorem rationalMap_rationalUnramifiedConstants (f : R →+* S)
    (x : K(p, k)) :
    rationalMap p f (rationalUnramifiedConstants p ι x) =
      rationalUnramifiedConstants p (f.comp ι) x :=
  Localization.map_awayUnramifiedConstants p D ι D' f (rationalMap p f)
    (rationalMap_algebraMap p f) x

/-- Frobenius on the rational envelope restricts to Witt Frobenius on coefficients. -/
@[simp]
theorem rationalFrobenius_rationalUnramifiedConstants (x : K(p, k)) :
    rationalFrobenius p Iθ (rationalUnramifiedConstants p ι x) =
      rationalUnramifiedConstants p ι (φ(p, k) x) :=
  Localization.frobenius_awayUnramifiedConstants p D ι (rationalFrobenius p Iθ)
    (rationalFrobenius_algebraMap_wittVector p Iθ) x

end Constants

end TauCeti.periodPDEnvelopeOfIdeal.Completion
