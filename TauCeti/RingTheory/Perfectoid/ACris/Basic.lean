/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.NumberTheory.Padics.FractionField
public import TauCeti.RingTheory.DividedPowers.Padic.IdealEnvelope.Functoriality
public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.CompletedAugmentation
public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.Frobenius
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
public import TauCeti.RingTheory.WittVector.PadicInt

/-!
# Functorial crystalline plus periods

The integral crystalline period ring is the ordinary p-adic completion of the
divided-power envelope of Fontaine's kernel ideal. Its rational plus ring is obtained by
inverting p. A map of untilts induces maps of both carriers. A generator of the kernel
gives principal presentations of the two rings.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), §2.3.
-/

public noncomputable section

namespace TauCeti.Perfectoid

open Ideal (span mem_span_singleton mem_span_singleton_self)

variable (p : ℕ) [Fact p.Prime] {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

local notation "W" A => _root_.WittVector p (PreTilt A p)

namespace ACris

/-- The Witt vectors of the tilt use the canonical p-adic integer scalars in the envelope. -/
scoped instance instAlgebraPadicIntWittVectorPreTilt (A : Type*) [CommRing A]
    [Fact ¬IsUnit (p : A)] : Algebra ℤ_[p] (W A) :=
  (TauCeti.WittVector.padicIntHom p (PreTilt A p)).toAlgebra

end ACris

open scoped ACris

/-- The integral crystalline carrier formed using a generator of the Fontaine kernel. -/
abbrev ACris.Principal {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)] (ξ : W R) :=
  letI : Algebra ℤ_[p] (W R) := (TauCeti.WittVector.padicIntHom p (PreTilt R p)).toAlgebra
  periodPDEnvelopeCompletion p (W R) ξ

/-- The rational crystalline plus carrier, obtained by inverting p in the integral carrier. -/
abbrev BCrisPlus.Principal {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)] (ξ : W R) :=
  Localization.Away (p : ACris.Principal p ξ)

variable [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  [Fact ¬IsUnit (p : S)] [IsAdicComplete (span {(p : S)}) S]
  [Fact ¬IsUnit (p : T)] [IsAdicComplete (span {(p : T)}) T]

local notation "θ" A => _root_.WittVector.fontaineTheta A p
local notation "Wmap" f => _root_.WittVector.map (PreTilt.map p f)
local notation "fontaineKernel" A => (RingHom.ker (θ A))

variable (R) in
/-- The completed divided-power envelope of the kernel of Fontaine's map. -/
abbrev ACris := periodPDEnvelopeOfIdeal.Completion p (fontaineKernel R)

variable (R) in
/-- The rational crystalline plus ring, obtained from `ACris` by inverting p. -/
abbrev BCrisPlus := Localization.Away (p : ACris p R)

namespace ACris

variable {ξ : _root_.WittVector p (PreTilt R p)}

/-- A generator of Fontaine's kernel gives the principal presentation of `ACris`. -/
def presentation (hξ : (fontaineKernel R) = span {ξ}) :
    ACris p R ≃ₐ[W R] ACris.Principal (R := R) p ξ :=
  periodPDEnvelopeOfIdeal.Completion.presentation p hξ

/-- A map of untilts preserves Fontaine's kernel ideals. -/
theorem ker_fontaineTheta_le_comap (f : R →+* S) :
    (fontaineKernel R) ≤ (fontaineKernel S).comap (Wmap f) := by
  intro x hx
  rw [Ideal.mem_comap, RingHom.mem_ker, _root_.WittVector.theta_natural,
    RingHom.mem_ker.mp hx, map_zero]

/-- The crystalline map induced by a ring homomorphism on the untilts. -/
def map (f : R →+* S) : ACris p R →+* ACris p S :=
  periodPDEnvelopeOfIdeal.Completion.map p (Wmap f) (ker_fontaineTheta_le_comap p f)

@[simp]
theorem map_algebraMap (f : R →+* S) (x : W R) :
    map p f (algebraMap (W R) (ACris p R) x) = algebraMap (W S) (ACris p S) ((Wmap f) x) :=
  periodPDEnvelopeOfIdeal.Completion.map_algebraMap p _ _ x

@[simp]
theorem map_id : map p (RingHom.id R) = RingHom.id (ACris p R) := by
  unfold map
  simp only [PreTilt.map_id, _root_.WittVector.map_id, periodPDEnvelopeOfIdeal.Completion.map_id]

/-- The crystalline maps compose. -/
theorem map_comp (g : S →+* T) (f : R →+* S) :
    map p (g.comp f) = (map p g).comp (map p f) := by
  unfold map
  simp only [PreTilt.map_comp, _root_.WittVector.map_comp]
  exact periodPDEnvelopeOfIdeal.Completion.map_comp p (Wmap f) (Wmap g)
    (ker_fontaineTheta_le_comap p f) (ker_fontaineTheta_le_comap p g)

/-- The extension of Witt Frobenius to the completed envelope of the Fontaine kernel. -/
def wittFrobenius : ACris p R →+* ACris p R :=
  periodPDEnvelopeOfIdeal.Completion.frobeniusLift p (fontaineKernel R) _root_.WittVector.frobenius
    (_root_.WittVector.isFrobeniusLift_frobenius p (PreTilt R p))

/-- Witt Frobenius agrees with the principal Frobenius in each presentation. -/
theorem presentation_wittFrobenius (hξ : (fontaineKernel R) = span {ξ}) :
    (presentation p hξ).toRingHom.comp (wittFrobenius (R := R) p) =
      (periodPDEnvelopeCompletion.wittFrobenius p (PreTilt R p) ξ).comp
        (presentation p hξ).toRingHom :=
  periodPDEnvelopeOfIdeal.Completion.presentation_wittFrobenius p hξ

end ACris

namespace BCrisPlus

/-- The rational scalar structure is obtained by localizing the p-adic integer scalars. -/
instance : Algebra ℚ_[p] (BCrisPlus p R) :=
  (IsLocalization.Away.lift (S := ℚ_[p]) (p : ℤ_[p])
    (g := algebraMap ℤ_[p] (BCrisPlus p R))
    (by
      rw [map_natCast]
      simpa only [map_natCast] using
        (IsLocalization.Away.algebraMap_isUnit (S := BCrisPlus p R) (p : ACris p R)))).toAlgebra

instance : IsScalarTower ℤ_[p] ℚ_[p] (BCrisPlus p R) :=
  IsScalarTower.of_algebraMap_eq fun a ↦
    (IsLocalization.Away.lift_eq (p : ℤ_[p]) _ a).symm

variable {ξ : _root_.WittVector p (PreTilt R p)}

/-- A generator of Fontaine's kernel gives the principal presentation after inverting p. -/
def presentation (hξ : (fontaineKernel R) = span {ξ}) :
    BCrisPlus p R ≃ₐ[W R] BCrisPlus.Principal (R := R) p ξ :=
  IsLocalization.algEquivOfAlgEquiv _ _ (ACris.presentation p hξ)
    (M := Submonoid.powers (p : ACris p R))
    (T := Submonoid.powers (p : ACris.Principal (R := R) p ξ))
    (by rw [Submonoid.map_powers, map_natCast])

/-- The crystalline plus map is obtained by inverting p in the integral map. -/
def map (f : R →+* S) : BCrisPlus p R →+* BCrisPlus p S :=
  Localization.awayNatCastMap p (ACris.map p f)

@[simp]
theorem map_algebraMap (f : R →+* S) (x : ACris p R) :
    map p f (algebraMap (ACris p R) (BCrisPlus p R) x) =
      algebraMap (ACris p S) (BCrisPlus p S) (ACris.map p f x) :=
  Localization.awayNatCastMap_algebraMap p _ x

@[simp]
theorem map_id : map p (RingHom.id R) = RingHom.id (BCrisPlus p R) := by
  simp [map, Localization.awayNatCastMap_id]

/-- The rational crystalline plus maps compose. -/
theorem map_comp (g : S →+* T) (f : R →+* S) :
    map p (g.comp f) = (map p g).comp (map p f) := by
  rw [map, ACris.map_comp, Localization.awayNatCastMap_comp, map, map]

/-- Witt Frobenius on the rational plus ring. -/
def wittFrobenius : BCrisPlus p R →+* BCrisPlus p R :=
  Localization.awayNatCastMap p (ACris.wittFrobenius p)

end BCrisPlus

variable {ξ : _root_.WittVector p (PreTilt R p)} {η : _root_.WittVector p (PreTilt S p)}
  {ζ : _root_.WittVector p (PreTilt T p)}

local notation "D" x => periodPDEnvelope p _ x

namespace ACris.Principal

private theorem theta_eq_zero_of_ker_eq (hξ : RingHom.ker (θ R) = span {ξ}) :
    (θ R) ξ = 0 :=
  RingHom.mem_ker.mp (hξ ▸ mem_span_singleton_self ξ)

/-- The Witt-vector map sends the chosen source kernel generator to a multiple of
the target kernel generator. -/
theorem dvd_map_generator (hξ : RingHom.ker (θ R) = span {ξ})
    (hη : RingHom.ker (θ S) = span {η}) (f : R →+* S) :
    η ∣ (Wmap f) ξ := by
  rw [← mem_span_singleton, ← hη, RingHom.mem_ker, _root_.WittVector.theta_natural]
  rw [theta_eq_zero_of_ker_eq p hξ, map_zero]

/-- The crystalline map induced by a ring homomorphism on the untilts. -/
def map (hξ : RingHom.ker (θ R) = span {ξ}) (hη : RingHom.ker (θ S) = span {η})
    (f : R →+* S) : ACris.Principal p ξ →+* ACris.Principal p η :=
  ((Wmap f).mapPeriodPDEnvelope (dvd_map_generator p hξ hη f)).mapPeriodPDEnvelopeCompletion

/-- The crystalline map is the completion of the map on principal envelopes. -/
theorem map_def (hξ : RingHom.ker (θ R) = span {ξ}) (hη : RingHom.ker (θ S) = span {η})
    (f : R →+* S) :
    map p hξ hη f =
      ((Wmap f).mapPeriodPDEnvelope (dvd_map_generator p hξ hη f)).mapPeriodPDEnvelopeCompletion :=
  (rfl)

@[simp]
theorem map_algebraMap (hξ : RingHom.ker (θ R) = span {ξ})
    (hη : RingHom.ker (θ S) = span {η}) (f : R →+* S) (x : W R) :
    map p hξ hη f (algebraMap (W R) (ACris.Principal p ξ) x) =
      algebraMap (W S) (ACris.Principal p η) ((Wmap f) x) := by
  rw [IsScalarTower.algebraMap_apply (W R) (D ξ), map,
    RingHom.mapPeriodPDEnvelopeCompletion_of, RingHom.mapPeriodPDEnvelope_algebraMap,
    ← IsScalarTower.algebraMap_apply]

/-- A map carrying the chosen generator to a multiple of the target generator
acts on its n-th divided power by the n-th power of that multiplier. -/
theorem map_dp_of_eq_mul (hξ : RingHom.ker (θ R) = span {ξ}) (hη : RingHom.ker (θ S) = span {η})
    (f : R →+* S) {a : W S} (ha : (Wmap f) ξ = η * a) (n : ℕ) :
    map p hξ hη f (algebraMap (D ξ) (ACris.Principal p ξ) (periodPDEnvelope.dp p (W R) ξ n)) =
      algebraMap (W S) (ACris.Principal p η) a ^ n *
        algebraMap (D η) (ACris.Principal p η) (periodPDEnvelope.dp p (W S) η n) := by
  rw [map, RingHom.mapPeriodPDEnvelopeCompletion_of,
    RingHom.mapPeriodPDEnvelope_dp_of_eq_mul _ _ ha, map_mul, map_pow,
    ← IsScalarTower.algebraMap_apply]

/-- The induced map is continuous for the p-adic topologies. -/
theorem continuous_map (hξ : RingHom.ker (θ R) = span {ξ})
    (hη : RingHom.ker (θ S) = span {η}) (f : R →+* S) :
    Continuous (map p hξ hη f) :=
  RingHom.continuous_mapPeriodPDEnvelopeCompletion _

@[simp]
theorem map_id (hξ : RingHom.ker (θ R) = span {ξ}) :
    map p hξ hξ (RingHom.id R) = RingHom.id (ACris.Principal p ξ) := by
  unfold map
  rw [← RingHom.mapPeriodPDEnvelopeCompletion_id]
  congr 1
  convert RingHom.mapPeriodPDEnvelope_id (p := p) (ξ := ξ) using 2
  simp only [PreTilt.map_id, _root_.WittVector.map_id]

/-- The crystalline maps respect composition, including when the generators change. -/
theorem map_comp (hξ : RingHom.ker (θ R) = span {ξ}) (hη : RingHom.ker (θ S) = span {η})
    (hζ : RingHom.ker (θ T) = span {ζ}) (g : S →+* T) (f : R →+* S) :
    map p hξ hζ (g.comp f) = (map p hη hζ g).comp (map p hξ hη f) := by
  unfold map
  rw [← RingHom.mapPeriodPDEnvelopeCompletion_comp]
  congr 1
  convert RingHom.mapPeriodPDEnvelope_comp (Wmap f) (Wmap g)
    (dvd_map_generator p hξ hη f) (dvd_map_generator p hη hζ g) using 2
  simp only [PreTilt.map_comp, _root_.WittVector.map_comp]

/-- The extension of Fontaine's map to the integral crystalline carrier. -/
def theta (hξ : RingHom.ker (θ R) = span {ξ}) (hp : IsRegular (p : R)) :
    ACris.Principal p ξ →+* R :=
  (θ R).augmentPeriodPDEnvelopeCompletion (theta_eq_zero_of_ker_eq p hξ) hp

/-- The crystalline augmentation is the completed augmentation of the envelope along Fontaine's
map, for any proof that `θ` kills `ξ`. -/
theorem theta_eq_augmentPeriodPDEnvelopeCompletion (hξ : RingHom.ker (θ R) = span {ξ})
    (hp : IsRegular (p : R)) (hξ0 : (θ R) ξ = 0) :
    theta p hξ hp = (θ R).augmentPeriodPDEnvelopeCompletion hξ0 hp := by
  rw [theta]

@[simp]
theorem theta_algebraMap (hξ : RingHom.ker (θ R) = span {ξ}) (hp : IsRegular (p : R))
    (x : W R) : theta p hξ hp (algebraMap (W R) (ACris.Principal p ξ) x) = (θ R) x := by
  rw [IsScalarTower.algebraMap_apply (W R) (D ξ), theta,
    RingHom.augmentPeriodPDEnvelopeCompletion_of, RingHom.augmentPeriodPDEnvelope_algebraMap]

/-- The crystalline augmentation is natural in the untilt. -/
theorem theta_map (hξ : RingHom.ker (θ R) = span {ξ}) (hη : RingHom.ker (θ S) = span {η})
    (hp : IsRegular (p : R)) (hq : IsRegular (p : S)) (f : R →+* S) (x : ACris.Principal p ξ) :
    theta p hη hq (map p hξ hη f x) = f (theta p hξ hp x) := by
  have hξ0 := theta_eq_zero_of_ker_eq p hξ
  have hη0 := theta_eq_zero_of_ker_eq p hη
  let g := (Wmap f).mapPeriodPDEnvelope (p := p) (dvd_map_generator p hξ hη f)
  have hD : ((θ S).augmentPeriodPDEnvelope hη0 hq).comp g =
      f.comp ((θ R).augmentPeriodPDEnvelope hξ0 hp) := by
    apply periodPDEnvelope.ringHom_ext' p (W R) ξ
    · intro w
      simp [g, _root_.WittVector.theta_natural]
    intro n
    by_cases hn : n = 0
    · simp [hn, periodPDEnvelope.dp_zero]
    obtain ⟨a, ha⟩ := dvd_map_generator p hξ hη f
    simp [g, RingHom.mapPeriodPDEnvelope_dp_of_eq_mul _ _ ha,
      RingHom.augmentPeriodPDEnvelope_dp _ _ _ hn]
  have h : (theta p hη hq).comp (map p hξ hη f) = f.comp (theta p hξ hp) := by
    apply AdicCompletion.ringHom_ext (J := span {(p : S)}) (Submodule.fg_span_singleton _)
    · simp
    · simp
    ext y
    simpa only [RingHom.comp_apply, map, RingHom.mapPeriodPDEnvelopeCompletion_of,
      theta, RingHom.augmentPeriodPDEnvelopeCompletion_of]
      using DFunLike.congr_fun hD y
  exact DFunLike.congr_fun h x

/-- Crystalline maps fix the canonical p-adic integer scalars. -/
@[simp]
theorem map_algebraMap_padicInt (hξ : RingHom.ker (θ R) = span {ξ})
    (hη : RingHom.ker (θ S) = span {η}) (f : R →+* S) (a : ℤ_[p]) :
    map p hξ hη f (algebraMap ℤ_[p] (ACris.Principal p ξ) a) =
      algebraMap ℤ_[p] (ACris.Principal p η) a := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] (W R) (A := ACris.Principal p ξ), map_algebraMap,
    IsScalarTower.algebraMap_apply ℤ_[p] (W S) (A := ACris.Principal p η)]
  exact congrArg _ (TauCeti.WittVector.map_padicIntHom p (PreTilt.map p f) a)

/-- The integral map intertwines the completed Witt Frobenius. -/
theorem map_wittFrobenius (hξ : RingHom.ker (θ R) = span {ξ})
    (hη : RingHom.ker (θ S) = span {η}) (f : R →+* S) (x : ACris.Principal p ξ) :
    map p hξ hη f (periodPDEnvelopeCompletion.wittFrobenius p (PreTilt R p) ξ x) =
      periodPDEnvelopeCompletion.wittFrobenius p (PreTilt S p) η (map p hξ hη f x) := by
  have h : (map p hξ hη f).comp (periodPDEnvelopeCompletion.wittFrobenius p (PreTilt R p) ξ) =
      (periodPDEnvelopeCompletion.wittFrobenius p (PreTilt S p) η).comp (map p hξ hη f) := by
    unfold map
    rw [RingHom.mapPeriodPDEnvelopeCompletion_unique _ _
        (periodPDEnvelopeCompletion.wittFrobenius_of p (PreTilt R p) ξ),
      RingHom.mapPeriodPDEnvelopeCompletion_unique _ _
        (periodPDEnvelopeCompletion.wittFrobenius_of p (PreTilt S p) η),
      ← RingHom.mapPeriodPDEnvelopeCompletion_comp, ← RingHom.mapPeriodPDEnvelopeCompletion_comp]
    congr 1
    apply RingHom.ext
    intro y
    exact (periodPDEnvelope.wittFrobenius_map p (PreTilt R p) ξ (PreTilt.map p f) η
      (dvd_map_generator p hξ hη f) y).symm
  exact DFunLike.congr_fun h x

end ACris.Principal

namespace BCrisPlus.Principal

/-- The canonical rational scalar structure comes from localizing the p-adic integer scalars. -/
instance : Algebra ℚ_[p] (BCrisPlus.Principal p ξ) :=
  (IsLocalization.Away.lift (S := ℚ_[p]) (p : ℤ_[p])
    (g := algebraMap ℤ_[p] (BCrisPlus.Principal p ξ))
    (by
      rw [map_natCast]
      simpa only [map_natCast] using
        (IsLocalization.Away.algebraMap_isUnit (S := BCrisPlus.Principal p ξ)
          (p : ACris.Principal p ξ)))).toAlgebra

instance : IsScalarTower ℤ_[p] ℚ_[p] (BCrisPlus.Principal p ξ) :=
  IsScalarTower.of_algebraMap_eq fun a ↦
    (IsLocalization.Away.lift_eq (p : ℤ_[p]) _ a).symm

/-- The crystalline plus map obtained by localizing the integral map at p. -/
def map (hξ : RingHom.ker (θ R) = span {ξ}) (hη : RingHom.ker (θ S) = span {η})
    (f : R →+* S) : BCrisPlus.Principal p ξ →+* BCrisPlus.Principal p η :=
  Localization.awayNatCastMap p (ACris.Principal.map p hξ hη f)

/-- The rational map is the localization of the integral crystalline map. -/
theorem map_def (hξ : RingHom.ker (θ R) = span {ξ}) (hη : RingHom.ker (θ S) = span {η})
    (f : R →+* S) :
    map p hξ hη f = Localization.awayNatCastMap p (ACris.Principal.map p hξ hη f) :=
  (rfl)

@[simp]
theorem map_algebraMap (hξ : RingHom.ker (θ R) = span {ξ})
    (hη : RingHom.ker (θ S) = span {η}) (f : R →+* S) (x : ACris.Principal p ξ) :
    map p hξ hη f (algebraMap (ACris.Principal p ξ) (BCrisPlus.Principal p ξ) x) =
      algebraMap (ACris.Principal p η) (BCrisPlus.Principal p η)
        (ACris.Principal.map p hξ hη f x) :=
  Localization.awayNatCastMap_algebraMap p _ x

@[simp]
theorem map_id (hξ : RingHom.ker (θ R) = span {ξ}) :
    map p hξ hξ (RingHom.id R) = RingHom.id (BCrisPlus.Principal p ξ) := by
  simp [map, Localization.awayNatCastMap_id]

/-- The rational crystalline plus maps respect composition. -/
theorem map_comp (hξ : RingHom.ker (θ R) = span {ξ}) (hη : RingHom.ker (θ S) = span {η})
    (hζ : RingHom.ker (θ T) = span {ζ}) (g : S →+* T) (f : R →+* S) :
    map p hξ hζ (g.comp f) = (map p hη hζ g).comp (map p hξ hη f) := by
  unfold map
  rw [ACris.Principal.map_comp p hξ hη hζ, Localization.awayNatCastMap_comp]

variable {p} in
/-- The rational crystalline plus map intertwines the localized Witt Frobenius. -/
theorem map_wittFrobenius (hξ : RingHom.ker (θ R) = span {ξ})
    (hη : RingHom.ker (θ S) = span {η}) (f : R →+* S) (a : BCrisPlus.Principal p ξ) :
    map p hξ hη f
        (Localization.awayNatCastMap p (periodPDEnvelopeCompletion.wittFrobenius p (PreTilt R p) ξ)
          a) =
      Localization.awayNatCastMap p (periodPDEnvelopeCompletion.wittFrobenius p (PreTilt S p) η)
        (map p hξ hη f a) := by
  unfold map
  apply Localization.awayNatCastMap_apply_eq_of_comp_eq
  exact RingHom.ext (ACris.Principal.map_wittFrobenius p hξ hη f)

/-- The rational crystalline plus map fixes the canonical rational scalars. -/
@[simp]
theorem map_algebraMap_padic (hξ : RingHom.ker (θ R) = span {ξ})
    (hη : RingHom.ker (θ S) = span {η}) (f : R →+* S) (a : ℚ_[p]) :
    map p hξ hη f (algebraMap ℚ_[p] (BCrisPlus.Principal p ξ) a) =
      algebraMap ℚ_[p] (BCrisPlus.Principal p η) a := by
  have h : (map p hξ hη f).comp (algebraMap ℚ_[p] (BCrisPlus.Principal p ξ)) =
      algebraMap ℚ_[p] (BCrisPlus.Principal p η) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : ℤ_[p]))
    ext z
    simpa only [RingHom.comp_apply, ACris.Principal.map_algebraMap_padicInt,
      ← IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p],
      ← IsScalarTower.algebraMap_apply ℤ_[p] (ACris.Principal p ξ) (A := BCrisPlus.Principal p ξ),
      ← IsScalarTower.algebraMap_apply ℤ_[p] (ACris.Principal p η) (A := BCrisPlus.Principal p η)]
      using map_algebraMap p hξ hη f (algebraMap ℤ_[p] (ACris.Principal p ξ) z)
  exact DFunLike.congr_fun h a

end BCrisPlus.Principal

end TauCeti.Perfectoid
