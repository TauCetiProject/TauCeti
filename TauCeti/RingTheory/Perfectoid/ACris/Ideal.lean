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
and agrees with `TauCeti.Perfectoid.ACris.Principal.galoisAction` in every principal presentation.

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
  {R S : Type*} [CommRing R] [CommRing S]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
  [Fact ¬IsUnit (p : S)] [IsAdicComplete (Ideal.span {(p : S)}) S]

local notation:max "kerθ" A:max => RingHom.ker (fontaineTheta A p)
local notation:max "W" A:max => WittVector p (PreTilt A p)
local notation:max "Wmap" f:max => WittVector.map (PreTilt.map p f)

namespace TauCeti.Perfectoid.ACris

open periodPDEnvelopeOfIdeal (Completion)

variable {ξ : _root_.WittVector p (PreTilt R p)}

variable {G H : Type*} [Monoid G] [Monoid H] [MulSemiringAction G R] [MulSemiringAction H S]

local notation "ρ" => _root_.MulSemiringAction.toRingHom G R

variable (R) in
/-- The induced action on the completed envelope of Fontaine's kernel. -/
def galoisAction : G →* (ACris p R →ₐ[ℤ_[p]] ACris p R) :=
  TauCeti.MulSemiringAction.mapAlgEnd G (map p) (map_id p) (map_comp p)
    (fun g ↦ map_algebraMap_padicInt p (ρ g))

theorem galoisAction_apply (g : G) (x : ACris p R) :
    galoisAction p R g x = map p (ρ g) x :=
  TauCeti.MulSemiringAction.mapAlgEnd_apply_apply ..

@[fun_prop]
theorem continuous_galoisAction (g : G) : Continuous (galoisAction p R g) := by
  rw [funext (galoisAction_apply p g)]
  exact continuous_map p _

/-- Fontaine's augmentation is equivariant for the induced action. -/
@[simp]
theorem theta_galoisAction (hp : IsRegular (p : R)) (g : G) (x : ACris p R) :
    theta p hp (galoisAction p R g x) = g • theta p hp x := by
  rw [galoisAction_apply, theta_map p hp hp]
  rfl

@[simp]
theorem galoisAction_algebraMap (g : G) (w : W R) :
    galoisAction p R g (algebraMap (W R) (ACris p R) w) =
      algebraMap (W R) (ACris p R) (Wmap (ρ g) w) := by
  rw [galoisAction_apply, map_algebraMap]

/-- Galois acts by divided-power morphisms. -/
theorem isDPMorphism_galoisAction (g : G) :
    DividedPowers.IsDPMorphism
      (Completion.dividedPowers p (kerθ R)) (Completion.dividedPowers p (kerθ R))
      (galoisAction p R g).toRingHom := by
  have he : (galoisAction p R g).toRingHom = map p (ρ g) :=
    RingHom.ext (galoisAction_apply p g)
  rw [he]
  exact isDPMorphism_map p (ρ g)

/-- The induced action commutes with Witt Frobenius. -/
theorem galoisAction_wittFrobenius (g : G) (x : ACris p R) :
    galoisAction p R g (wittFrobenius p x) = wittFrobenius p (galoisAction p R g x) := by
  rw [galoisAction_apply, galoisAction_apply, map_wittFrobenius]

/-- Principal presentations intertwine the actions even when the generator moves. -/
@[simp]
theorem presentation_galoisAction (hξ : kerθ R = Ideal.span {ξ}) (g : G) (x : ACris p R) :
    presentation p hξ (galoisAction p R g x) =
      Principal.galoisAction hξ g (presentation p hξ x) := by
  rw [galoisAction_apply, presentation_map p hξ hξ, Principal.galoisAction_apply]

/-- Equivariance passes to the completed envelopes, including for restriction of actions. -/
theorem map_galoisAction (f : R →+* S) (g : G) (k : H)
    (hf : ∀ x, f (g • x) = k • f x) (x : ACris p R) :
    map p f (galoisAction p R g x) = galoisAction p S k (map p f x) := by
  have h : f.comp (ρ g) = (_root_.MulSemiringAction.toRingHom H S k).comp f := RingHom.ext hf
  rw [galoisAction_apply, galoisAction_apply, ← RingHom.comp_apply, ← map_comp, h,
    map_comp, RingHom.comp_apply]

section Constants

variable {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]
  (ι : _root_.WittVector p k →+* R)

/-- The lift of a Cohen inclusion to the completed envelope of the full Fontaine kernel,
via the tilt adjunction as in `TauCeti.Perfectoid.ACris.Principal.unramifiedConstants`. -/
def unramifiedConstants : _root_.WittVector p k →+* ACris p R :=
  (algebraMap (W R) (ACris p R)).comp
    (_root_.WittVector.map ((PreTilt.wittVectorHomEquiv p k R).symm ι))

theorem unramifiedConstants_apply (x : _root_.WittVector p k) :
    unramifiedConstants p ι x = algebraMap (W R) (ACris p R)
      (_root_.WittVector.map ((PreTilt.wittVectorHomEquiv p k R).symm ι) x) := (rfl)

/-- Fontaine's augmentation recovers the original Cohen inclusion. -/
@[simp]
theorem theta_unramifiedConstants (hp : IsRegular (p : R)) (x : _root_.WittVector p k) :
    theta p hp (unramifiedConstants p ι x) = ι x := by
  rw [unramifiedConstants_apply, theta_algebraMap, ← RingHom.comp_apply,
    ← PreTilt.wittVectorHomEquiv_apply, Equiv.apply_symm_apply]

/-- The integral coefficient map extends the canonical p-adic integer scalars. -/
@[simp]
theorem unramifiedConstants_padicConstants (z : ℤ_[p]) :
    unramifiedConstants p ι (TauCeti.WittVector.padicConstants p k z) =
      algebraMap ℤ_[p] (ACris p R) z := by
  rw [unramifiedConstants_apply, TauCeti.WittVector.map_padicConstants,
    IsScalarTower.algebraMap_apply ℤ_[p] (W R) (ACris p R),
    TauCeti.WittVector.algebraMap_eq_padicConstants]

/-- Every principal presentation identifies the coefficient maps. -/
@[simp]
theorem presentation_unramifiedConstants (hξ : kerθ R = Ideal.span {ξ})
    (x : _root_.WittVector p k) :
    presentation p hξ (unramifiedConstants p ι x) =
      Principal.unramifiedConstants p ξ ι x := by
  rw [unramifiedConstants_apply, AlgEquiv.commutes, Principal.unramifiedConstants_apply]

/-- Unramified constants are natural in the untilt. -/
@[simp]
theorem map_unramifiedConstants (f : R →+* S) (x : _root_.WittVector p k) :
    map p f (unramifiedConstants p ι x) = unramifiedConstants p (f.comp ι) x := by
  simp only [unramifiedConstants_apply, map_algebraMap,
    ← PreTilt.map_comp_wittVectorHomEquiv_symm, _root_.WittVector.map_comp, RingHom.comp_apply]

/-- An action fixing the Cohen inclusion fixes its crystalline lift. -/
theorem galoisAction_unramifiedConstants (g : G) (hg : ∀ x, g • ι x = ι x)
    (x : _root_.WittVector p k) :
    galoisAction p R g (unramifiedConstants p ι x) = unramifiedConstants p ι x := by
  have h : (ρ g).comp ι = ι := RingHom.ext hg
  rw [galoisAction_apply, map_unramifiedConstants, h]

/-- Frobenius on the unramified constants is the coefficient Frobenius. -/
@[simp]
theorem wittFrobenius_unramifiedConstants (x : _root_.WittVector p k) :
    wittFrobenius p (unramifiedConstants p ι x) =
      unramifiedConstants p ι (_root_.WittVector.frobenius x) := by
  simp only [unramifiedConstants_apply, wittFrobenius_algebraMap, _root_.WittVector.map_frobenius]

end Constants

end TauCeti.Perfectoid.ACris
