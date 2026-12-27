/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.IdealEnvelope.Functoriality
public import TauCeti.RingTheory.Perfectoid.ACris.Galois
public import TauCeti.RingTheory.Perfectoid.ACris.Constants

/-!
# Galois action on the completed envelope of Fontaine's kernel

Naturality of Fontaine's map makes the completed divided-power envelope of its kernel
functorial in the untilt. This gives an action by p-adic integer algebra endomorphisms
before choosing any generator. It respects divided powers, commutes with Witt Frobenius
and agrees with `TauCeti.Perfectoid.ACris.galoisAction` in every principal presentation.

The action fixes the unramified constants attached to any fixed Cohen inclusion.
This supplies the integral scalar compatibility needed before inverting p and the
nonzero rational Tate periods.

The construction uses `TauCeti.periodPDEnvelopeOfIdeal.Completion.map` and the same
transport of actions as the principal presentations. See Brinon and Conrad,
*CMI summer school notes on p-adic Hodge theory*, §9.1.
-/

public noncomputable section

open scoped TauCeti.Perfectoid.ACris
open WittVector

variable (p : ℕ) [Fact p.Prime]
  {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
  [Fact ¬IsUnit (p : S)] [IsAdicComplete (Ideal.span {(p : S)}) S]
  [Fact ¬IsUnit (p : T)] [IsAdicComplete (Ideal.span {(p : T)}) T]

local notation:max "kerθ" A:max => RingHom.ker (fontaineTheta A p)
local notation:max "W" A:max => WittVector p (PreTilt A p)
local notation:max "Wmap" f:max => WittVector.map (PreTilt.map p f)

namespace TauCeti.Perfectoid.ACris.Ideal

open periodPDEnvelopeOfIdeal (Completion)
open periodPDEnvelopeOfIdeal.Completion

local notation:max "D" A:max => Completion p (kerθ A)
local notation:max "F" A:max => frobeniusLift p (kerθ A) _root_.WittVector.frobenius
  (_root_.WittVector.isFrobeniusLift_frobenius p (PreTilt A p))

/-- The map on completed Fontaine envelopes induced by a homomorphism of untilts. -/
def mapUntilt (f : R →+* S) : D R →+* D S :=
  Completion.map p (Wmap f) (ker_fontaineTheta_le_comap (p := p) f)

theorem mapUntilt_def (f : R →+* S) :
    mapUntilt p f = Completion.map p (Wmap f) (ker_fontaineTheta_le_comap (p := p) f) := (rfl)

/-- The map induced by an untilt homomorphism is continuous for the adic topologies. -/
@[fun_prop]
theorem continuous_mapUntilt (f : R →+* S) : Continuous (mapUntilt p f) :=
  Completion.continuous_map p (Wmap f) (ker_fontaineTheta_le_comap (p := p) f)

@[simp]
theorem mapUntilt_algebraMap (f : R →+* S) (x : W R) :
    mapUntilt p f (algebraMap (W R) (D R) x) = algebraMap (W S) (D S) (Wmap f x) := by
  rw [mapUntilt, Completion.map_algebraMap]

/-- The map on completed Fontaine envelopes preserves the divided powers. -/
theorem isDPMorphism_mapUntilt (f : R →+* S) :
    DividedPowers.IsDPMorphism
      (Completion.dividedPowers p (kerθ R)) (Completion.dividedPowers p (kerθ S))
      (mapUntilt p f) := by
  unfold mapUntilt
  exact Completion.isDPMorphism_map p _ _

@[simp]
theorem mapUntilt_id : mapUntilt p (RingHom.id R) = RingHom.id (D R) := by
  unfold mapUntilt
  simp only [PreTilt.map_id, _root_.WittVector.map_id, Completion.map_id]

/-- Maps of untilts compose on completed Fontaine envelopes. -/
theorem mapUntilt_comp (g : S →+* T) (f : R →+* S) :
    mapUntilt p (g.comp f) = (mapUntilt p g).comp (mapUntilt p f) := by
  unfold mapUntilt
  rw [← Completion.map_comp]
  simp only [PreTilt.map_comp, _root_.WittVector.map_comp]

@[simp]
theorem mapUntilt_algebraMap_padicInt (f : R →+* S) (a : ℤ_[p]) :
    mapUntilt p f (algebraMap ℤ_[p] (D R) a) = algebraMap ℤ_[p] (D S) a := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] (W R) (D R), mapUntilt_algebraMap,
    IsScalarTower.algebraMap_apply ℤ_[p] (W S) (D S),
    TauCeti.WittVector.algebraMap_eq_padicConstants,
    TauCeti.WittVector.algebraMap_eq_padicConstants, TauCeti.WittVector.map_padicConstants]

/-- The completed Witt Frobenius is natural in the untilt. -/
theorem mapUntilt_wittFrobenius (f : R →+* S) (x : D R) :
    mapUntilt p f (F R x) = F S (mapUntilt p f x) := by
  unfold mapUntilt
  exact (frobeniusLift_map p _ _ _ _ _ _ _ (RingHom.ext fun w ↦
    (_root_.WittVector.map_frobenius (PreTilt.map p f) w).symm) x).symm

variable {ξ : _root_.WittVector p (PreTilt R p)} {η : _root_.WittVector p (PreTilt S p)}

/-- In any pair of principal presentations one recovers the principal crystalline map. -/
theorem presentation_mapUntilt (hξ : kerθ R = Ideal.span {ξ}) (hη : kerθ S = Ideal.span {η})
    (f : R →+* S) (x : D R) :
    presentation p hη (mapUntilt p f x) =
      Perfectoid.ACris.map p hξ hη f (presentation p hξ x) := by
  rw [mapUntilt, Perfectoid.ACris.map_def]
  exact presentation_map p (Wmap f) _ hξ hη x

variable {G H : Type*} [Monoid G] [Monoid H] [MulSemiringAction G R] [MulSemiringAction H S]

local notation "ρ" => _root_.MulSemiringAction.toRingHom G R

variable (R) in
/-- The induced action on the completed envelope of Fontaine's kernel. -/
def galoisAction : G →* (D R →ₐ[ℤ_[p]] D R) :=
  TauCeti.MulSemiringAction.mapAlgEnd G (mapUntilt p) (mapUntilt_id p) (mapUntilt_comp p)
    (fun g ↦ mapUntilt_algebraMap_padicInt p (ρ g))

theorem galoisAction_apply (g : G) (x : D R) :
    galoisAction p R g x = mapUntilt p (ρ g) x :=
  TauCeti.MulSemiringAction.mapAlgEnd_apply_apply ..

/-- Each element acts continuously on the completed Fontaine envelope. -/
@[fun_prop]
theorem continuous_galoisAction (g : G) : Continuous (galoisAction p R g) := by
  rw [funext (galoisAction_apply p g)]
  exact continuous_mapUntilt p (ρ g)

@[simp]
theorem galoisAction_algebraMap (g : G) (w : W R) :
    galoisAction p R g (algebraMap (W R) (D R) w) =
      algebraMap (W R) (D R) (Wmap (ρ g) w) := by
  rw [galoisAction_apply, mapUntilt_algebraMap]

/-- Galois acts by divided-power morphisms. -/
theorem isDPMorphism_galoisAction (g : G) :
    DividedPowers.IsDPMorphism
      (Completion.dividedPowers p (kerθ R)) (Completion.dividedPowers p (kerθ R))
      (galoisAction p R g).toRingHom := by
  have he : (galoisAction p R g).toRingHom = mapUntilt p (ρ g) :=
    RingHom.ext (galoisAction_apply p g)
  rw [he]
  exact isDPMorphism_mapUntilt p (ρ g)

/-- The induced action commutes with Witt Frobenius. -/
theorem galoisAction_wittFrobenius (g : G) (x : D R) :
    galoisAction p R g (F R x) = F R (galoisAction p R g x) := by
  rw [galoisAction_apply, galoisAction_apply, mapUntilt_wittFrobenius]

/-- Principal presentations intertwine the actions even when the generator moves. -/
@[simp]
theorem presentation_galoisAction (hξ : kerθ R = Ideal.span {ξ}) (g : G) (x : D R) :
    presentation p hξ (galoisAction p R g x) =
      Perfectoid.ACris.galoisAction hξ g (presentation p hξ x) := by
  rw [galoisAction_apply, presentation_mapUntilt p hξ hξ, Perfectoid.ACris.galoisAction_apply]

/-- Equivariance passes to the completed envelopes, including for restriction of actions. -/
theorem mapUntilt_galoisAction (f : R →+* S) (g : G) (k : H)
    (hf : ∀ x, f (g • x) = k • f x) (x : D R) :
    mapUntilt p f (galoisAction p R g x) = galoisAction p S k (mapUntilt p f x) := by
  have h : f.comp (ρ g) = (_root_.MulSemiringAction.toRingHom H S k).comp f := RingHom.ext hf
  rw [galoisAction_apply, galoisAction_apply, ← RingHom.comp_apply, ← mapUntilt_comp, h,
    mapUntilt_comp, RingHom.comp_apply]

section Constants

variable {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]
  (ι : _root_.WittVector p k →+* R)

/-- The lift of a Cohen inclusion to the completed envelope of the full Fontaine kernel,
via the tilt adjunction as in `TauCeti.Perfectoid.ACris.unramifiedConstants`. -/
def unramifiedConstants : _root_.WittVector p k →+* D R :=
  (algebraMap (W R) (D R)).comp
    (_root_.WittVector.map ((PreTilt.wittVectorHomEquiv p k R).symm ι))

theorem unramifiedConstants_apply (x : _root_.WittVector p k) :
    unramifiedConstants p ι x = algebraMap (W R) (D R)
      (_root_.WittVector.map ((PreTilt.wittVectorHomEquiv p k R).symm ι) x) := (rfl)

/-- The integral coefficient map extends the canonical p-adic integer scalars. -/
@[simp]
theorem unramifiedConstants_padicConstants (z : ℤ_[p]) :
    unramifiedConstants p ι (TauCeti.WittVector.padicConstants p k z) =
      algebraMap ℤ_[p] (D R) z := by
  rw [unramifiedConstants_apply, TauCeti.WittVector.map_padicConstants,
    IsScalarTower.algebraMap_apply ℤ_[p] (W R) (D R),
    TauCeti.WittVector.algebraMap_eq_padicConstants]

/-- Every principal presentation identifies the coefficient maps. -/
@[simp]
theorem presentation_unramifiedConstants (hξ : kerθ R = Ideal.span {ξ})
    (x : _root_.WittVector p k) :
    presentation p hξ (unramifiedConstants p ι x) =
      Perfectoid.ACris.unramifiedConstants p ξ ι x := by
  rw [unramifiedConstants_apply, AlgEquiv.commutes, Perfectoid.ACris.unramifiedConstants_apply]

/-- Unramified constants are natural in the untilt. -/
@[simp]
theorem mapUntilt_unramifiedConstants (f : R →+* S) (x : _root_.WittVector p k) :
    mapUntilt p f (unramifiedConstants p ι x) = unramifiedConstants p (f.comp ι) x := by
  simp only [unramifiedConstants_apply, mapUntilt_algebraMap,
    ← PreTilt.map_comp_wittVectorHomEquiv_symm, _root_.WittVector.map_comp, RingHom.comp_apply]

/-- An action fixing the Cohen inclusion fixes its crystalline lift. -/
theorem galoisAction_unramifiedConstants (g : G) (hg : ∀ x, g • ι x = ι x)
    (x : _root_.WittVector p k) :
    galoisAction p R g (unramifiedConstants p ι x) = unramifiedConstants p ι x := by
  have h : (ρ g).comp ι = ι := RingHom.ext hg
  rw [galoisAction_apply, mapUntilt_unramifiedConstants, h]

/-- Frobenius on the unramified constants is the coefficient Frobenius. -/
@[simp]
theorem wittFrobenius_unramifiedConstants (x : _root_.WittVector p k) :
    F R (unramifiedConstants p ι x) = unramifiedConstants p ι (_root_.WittVector.frobenius x) := by
  simp only [unramifiedConstants_apply, frobeniusLift_algebraMap, _root_.WittVector.map_frobenius]

end Constants

end TauCeti.Perfectoid.ACris.Ideal
