/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.NumberTheory.Padics.FractionField
public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.CompletedAugmentation
public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.Frobenius
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
public import TauCeti.RingTheory.WittVector.PadicInt

/-!
# Functorial crystalline plus periods

The integral crystalline period ring is the ordinary p-adic completion of the
principal divided-power envelope of a generator of Fontaine's kernel. Its rational
plus ring is obtained by inverting p. A map of valuation rings induces maps of
these carriers through the functoriality of Fontaine's map. In particular, the
identity on the valuation ring gives the change-of-generator isomorphism.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), §2.3.
-/

public noncomputable section

namespace TauCeti.Perfectoid

open Ideal (span mem_span_singleton subset_span)

variable (p : ℕ) [Fact p.Prime] {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

local notation "W" A => _root_.WittVector p (PreTilt A p)

/-- The Witt vectors of the tilt use the canonical p-adic integer scalars in the envelope. -/
local instance instAlgebraPadicIntWittVectorPreTilt (A : Type*) [CommRing A]
    [Fact ¬IsUnit (p : A)] : Algebra ℤ_[p] (W A) :=
  (TauCeti.WittVector.padicIntHom p (PreTilt A p)).toAlgebra

/-- The integral crystalline carrier formed using a generator of the Fontaine kernel. -/
abbrev ACris {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)] (ξ : W R) :=
  letI : Algebra ℤ_[p] (W R) := (TauCeti.WittVector.padicIntHom p (PreTilt R p)).toAlgebra
  periodPDEnvelopeCompletion p (W R) ξ

/-- The rational crystalline plus carrier, obtained by inverting p in the integral carrier. -/
abbrev BCrisPlus {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)] (ξ : W R) :=
  Localization.Away (p : ACris p ξ)

variable [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  [Fact ¬IsUnit (p : S)] [IsAdicComplete (span {(p : S)}) S]
  [Fact ¬IsUnit (p : T)] [IsAdicComplete (span {(p : T)}) T]

variable {ξ : _root_.WittVector p (PreTilt R p)} {η : _root_.WittVector p (PreTilt S p)}
  {ζ : _root_.WittVector p (PreTilt T p)}

local notation "θ" A => _root_.WittVector.fontaineTheta A p
local notation "Wmap" f => _root_.WittVector.map (PreTilt.map p f)
local notation "D" x => periodPDEnvelope p _ x

namespace ACris

private theorem dvd_wittMap (hξ : RingHom.ker (θ R) = span {ξ})
    (hη : RingHom.ker (θ S) = span {η}) (f : R →+* S) :
    η ∣ (Wmap f) ξ := by
  rw [← mem_span_singleton, ← hη, RingHom.mem_ker, _root_.WittVector.theta_natural]
  have h : ξ ∈ RingHom.ker (θ R) := hξ ▸ subset_span (Set.mem_singleton ξ)
  rw [RingHom.mem_ker.mp h, map_zero]

/-- The crystalline map induced by a ring homomorphism on the untilts. -/
def map (hξ : RingHom.ker (θ R) = span {ξ}) (hη : RingHom.ker (θ S) = span {η})
    (f : R →+* S) : ACris p ξ →+* ACris p η :=
  ((Wmap f).mapPeriodPDEnvelope (dvd_wittMap p hξ hη f)).mapPeriodPDEnvelopeCompletion

@[simp]
theorem map_algebraMap (hξ : RingHom.ker (θ R) = span {ξ})
    (hη : RingHom.ker (θ S) = span {η}) (f : R →+* S) (x : W R) :
    map p hξ hη f (algebraMap (W R) (ACris p ξ) x) =
      algebraMap (W S) (ACris p η) ((Wmap f) x) := by
  rw [IsScalarTower.algebraMap_apply (W R) (D ξ), map,
    RingHom.mapPeriodPDEnvelopeCompletion_of, RingHom.mapPeriodPDEnvelope_algebraMap,
    ← IsScalarTower.algebraMap_apply]

/-- A map carrying the chosen generator to a multiple of the target generator
acts on its n-th divided power by the n-th power of that multiplier. -/
theorem map_dp (hξ : RingHom.ker (θ R) = span {ξ}) (hη : RingHom.ker (θ S) = span {η})
    (f : R →+* S) {a : W S} (ha : (Wmap f) ξ = η * a) (n : ℕ) :
    map p hξ hη f (algebraMap (D ξ) (ACris p ξ) (periodPDEnvelope.dp p (W R) ξ n)) =
      algebraMap (W S) (ACris p η) a ^ n *
        algebraMap (D η) (ACris p η) (periodPDEnvelope.dp p (W S) η n) := by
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
    map p hξ hξ (RingHom.id R) = RingHom.id (ACris p ξ) := by
  unfold map
  rw [← RingHom.mapPeriodPDEnvelopeCompletion_id]
  congr 1
  apply periodPDEnvelope.ringHom_ext p (W R) ξ
    (periodPDEnvelope.isSMulRegular_factorial p (W R) ξ)
  intro x
  simp

/-- The crystalline maps respect composition, including when the generators change. -/
theorem map_comp (hξ : RingHom.ker (θ R) = span {ξ}) (hη : RingHom.ker (θ S) = span {η})
    (hζ : RingHom.ker (θ T) = span {ζ}) (g : S →+* T) (f : R →+* S) :
    map p hξ hζ (g.comp f) = (map p hη hζ g).comp (map p hξ hη f) := by
  unfold map
  rw [← RingHom.mapPeriodPDEnvelopeCompletion_comp]
  congr 1
  apply periodPDEnvelope.ringHom_ext p (W R) ξ
    (periodPDEnvelope.isSMulRegular_factorial p (W T) ζ)
  intro x
  simp only [RingHom.comp_apply, RingHom.mapPeriodPDEnvelope_algebraMap]
  congr 1
  ext n
  simp [PreTilt.map_comp]

/-- The extension of Fontaine's map to the integral crystalline carrier. -/
def theta (hξ : RingHom.ker (θ R) = span {ξ}) (hp : IsRegular (p : R)) :
    ACris p ξ →+* R :=
  (θ R).augmentPeriodPDEnvelopeCompletion
    (RingHom.mem_ker.mp (hξ ▸ subset_span (Set.mem_singleton ξ))) hp

@[simp]
theorem theta_algebraMap (hξ : RingHom.ker (θ R) = span {ξ}) (hp : IsRegular (p : R))
    (x : W R) : theta p hξ hp (algebraMap (W R) (ACris p ξ) x) = (θ R) x := by
  rw [IsScalarTower.algebraMap_apply (W R) (D ξ), theta,
    RingHom.augmentPeriodPDEnvelopeCompletion_of, RingHom.augmentPeriodPDEnvelope_algebraMap]

/-- The crystalline augmentation is natural in the untilt. -/
@[simp]
theorem theta_map (hξ : RingHom.ker (θ R) = span {ξ}) (hη : RingHom.ker (θ S) = span {η})
    (hp : IsRegular (p : R)) (hq : IsRegular (p : S)) (f : R →+* S) (x : ACris p ξ) :
    theta p hη hq (map p hξ hη f x) = f (theta p hξ hp x) := by
  have hξ0 : (θ R) ξ = 0 := RingHom.mem_ker.mp (hξ ▸ subset_span (Set.mem_singleton ξ))
  have hη0 : (θ S) η = 0 := RingHom.mem_ker.mp (hη ▸ subset_span (Set.mem_singleton η))
  let g := (Wmap f).mapPeriodPDEnvelope (p := p) (dvd_wittMap p hξ hη f)
  have hD : ((θ S).augmentPeriodPDEnvelope hη0 hq).comp g =
      f.comp ((θ R).augmentPeriodPDEnvelope hξ0 hp) := by
    apply periodPDEnvelope.ringHom_ext' p (W R) ξ
    · intro w
      simp [g, _root_.WittVector.theta_natural]
    intro n
    by_cases hn : n = 0
    · simp [hn, periodPDEnvelope.dp_zero]
    obtain ⟨a, ha⟩ := dvd_wittMap p hξ hη f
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
    map p hξ hη f (algebraMap ℤ_[p] (ACris p ξ) a) =
      algebraMap ℤ_[p] (ACris p η) a := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] (W R) (A := ACris p ξ), map_algebraMap,
    IsScalarTower.algebraMap_apply ℤ_[p] (W S) (A := ACris p η)]
  exact congrArg _ (TauCeti.WittVector.map_padicIntHom p (PreTilt.map p f) a)

/-- The integral map intertwines the completed Witt Frobenius. -/
theorem map_wittFrobenius (hξ : RingHom.ker (θ R) = span {ξ})
    (hη : RingHom.ker (θ S) = span {η}) (f : R →+* S) (x : ACris p ξ) :
    map p hξ hη f (periodPDEnvelopeCompletion.wittFrobenius p (PreTilt R p) ξ x) =
      periodPDEnvelopeCompletion.wittFrobenius p (PreTilt S p) η (map p hξ hη f x) := by
  have h : (map p hξ hη f).comp (periodPDEnvelopeCompletion.wittFrobenius p (PreTilt R p) ξ) =
      (periodPDEnvelopeCompletion.wittFrobenius p (PreTilt S p) η).comp (map p hξ hη f) := by
    apply AdicCompletion.ringHom_ext (J := span {(p : ACris p η)})
      (Submodule.fg_span_singleton _)
    · simp
    · simp
    apply RingHom.ext
    intro y
    simp only [RingHom.comp_apply, map, periodPDEnvelopeCompletion.wittFrobenius_of,
      RingHom.mapPeriodPDEnvelopeCompletion_of]
    exact congrArg (algebraMap (D η) (ACris p η))
      (periodPDEnvelope.wittFrobenius_map p (PreTilt R p) ξ (PreTilt.map p f) η
        (dvd_wittMap p hξ hη f) y).symm
  exact DFunLike.congr_fun h x

end ACris

namespace BCrisPlus

/-- The canonical rational scalar structure comes from localizing the p-adic integer scalars. -/
instance : Algebra ℚ_[p] (BCrisPlus p ξ) :=
  (IsLocalization.Away.lift (S := ℚ_[p]) (p : ℤ_[p])
    (g := algebraMap ℤ_[p] (BCrisPlus p ξ))
    (by
      rw [map_natCast]
      simpa only [map_natCast] using
        (IsLocalization.Away.algebraMap_isUnit (S := BCrisPlus p ξ) (p : ACris p ξ)))).toAlgebra

instance : IsScalarTower ℤ_[p] ℚ_[p] (BCrisPlus p ξ) :=
  IsScalarTower.of_algebraMap_eq fun a ↦
    (IsLocalization.Away.lift_eq (p : ℤ_[p]) _ a).symm

/-- The crystalline plus map obtained by localizing the integral map at p. -/
def map (hξ : RingHom.ker (θ R) = span {ξ}) (hη : RingHom.ker (θ S) = span {η})
    (f : R →+* S) : BCrisPlus p ξ →+* BCrisPlus p η :=
  Localization.awayNatCastMap p (ACris.map p hξ hη f)

@[simp]
theorem map_algebraMap (hξ : RingHom.ker (θ R) = span {ξ})
    (hη : RingHom.ker (θ S) = span {η}) (f : R →+* S) (x : ACris p ξ) :
    map p hξ hη f (algebraMap (ACris p ξ) (BCrisPlus p ξ) x) =
      algebraMap (ACris p η) (BCrisPlus p η) (ACris.map p hξ hη f x) :=
  Localization.awayNatCastMap_algebraMap p _ x

@[simp]
theorem map_id (hξ : RingHom.ker (θ R) = span {ξ}) :
    map p hξ hξ (RingHom.id R) = RingHom.id (BCrisPlus p ξ) := by
  simp [map, Localization.awayNatCastMap_id]

/-- The rational crystalline plus maps respect composition. -/
theorem map_comp (hξ : RingHom.ker (θ R) = span {ξ}) (hη : RingHom.ker (θ S) = span {η})
    (hζ : RingHom.ker (θ T) = span {ζ}) (g : S →+* T) (f : R →+* S) :
    map p hξ hζ (g.comp f) = (map p hη hζ g).comp (map p hξ hη f) := by
  unfold map
  rw [ACris.map_comp p hξ hη hζ, Localization.awayNatCastMap_comp]

/-- The rational crystalline plus map fixes the canonical rational scalars. -/
@[simp]
theorem map_algebraMap_padic (hξ : RingHom.ker (θ R) = span {ξ})
    (hη : RingHom.ker (θ S) = span {η}) (f : R →+* S) (a : ℚ_[p]) :
    map p hξ hη f (algebraMap ℚ_[p] (BCrisPlus p ξ) a) =
      algebraMap ℚ_[p] (BCrisPlus p η) a := by
  have h : (map p hξ hη f).comp (algebraMap ℚ_[p] (BCrisPlus p ξ)) =
      algebraMap ℚ_[p] (BCrisPlus p η) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : ℤ_[p]))
    ext z
    simp only [RingHom.comp_apply]
    rw [← IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (A := BCrisPlus p ξ),
      ← IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (A := BCrisPlus p η),
      IsScalarTower.algebraMap_apply ℤ_[p] (ACris p ξ) (A := BCrisPlus p ξ),
      map_algebraMap, ACris.map_algebraMap_padicInt,
      ← IsScalarTower.algebraMap_apply ℤ_[p] (ACris p η) (A := BCrisPlus p η)]
  exact DFunLike.congr_fun h a

end BCrisPlus

end TauCeti.Perfectoid
