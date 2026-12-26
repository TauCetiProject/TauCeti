/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Ring.Action.End
public import TauCeti.RingTheory.Perfectoid.ACris.Constants
public import TauCeti.RingTheory.Perfectoid.ACris.Ideal
public import TauCeti.RingTheory.RootsOfUnity.PadicTateTwist
public import TauCeti.RingTheory.Perfectoid.ACris.TateModule
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Logarithm.Galois

/-!
# Galois actions on crystalline plus rings

The canonical action on `ACris` preserves divided powers and fixes the unramified constants
when the action fixes the Cohen inclusion. Each principal presentation intertwines the actions.

A monoid acting by ring endomorphisms on a p-adically complete untilt acts on its
integral and rational crystalline plus rings and their principal presentations. In
particular one can use the action on the valuation ring of a completed algebraic
closure, without an embedding of the base field into the completed algebraic
closure of the p-adics.

The actions commute with Witt Frobenius and are natural for equivariant maps of
untilts, including the identity with different choices of Fontaine kernel generator.
Both rational actions are packaged as monoid homomorphisms to ring endomorphisms
and as `ℚ_p`-linear actions. On the canonical carrier these are `BCrisPlus.galoisRingEnd`,
`BCrisPlus.mulSemiringAction` and `BCrisPlus.smulCommClass_padic`.
The generator need not be fixed. Fontaine's augmentation is equivariant on the
integral ring.

For a group acting on a domain, the integral and rational actions on the principal
presentations scale the image of the Tate logarithm by the cyclotomic character, as proved in
`ACris.Principal.galoisAction_tateLogarithm` and
`BCrisPlus.Principal.galoisAction_rationalTateLogarithm`.
This applies to the integers of a completed algebraic closure.
In particular, `TauCeti.PadicComplexInt.galoisAction_bCrisPlusPeriod` gives the
action on the period `t = log[ε]` of a primitive system of roots of unity over ℂₚ.

## References

* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory*, §9.1.
-/

public noncomputable section

namespace TauCeti.Perfectoid

open scoped ACris

variable {p : ℕ} [Fact p.Prime]
  {O R : Type*} [CommRing O] [CommRing R]
  [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
  {ξ : _root_.WittVector p (PreTilt O p)} {η : _root_.WittVector p (PreTilt R p)}
  (hξ : RingHom.ker (_root_.WittVector.fontaineTheta O p) = Ideal.span {ξ})
  {G H : Type*} [Monoid G] [Monoid H] [MulSemiringAction G O] [MulSemiringAction H R]

local notation "ρ" => _root_.MulSemiringAction.toRingHom G O

namespace ACris.Principal

/-- The action on the completed envelope by p-adic integer algebra endomorphisms. -/
def galoisAction : G →* (ACris.Principal p ξ →ₐ[ℤ_[p]] ACris.Principal p ξ) :=
  TauCeti.MulSemiringAction.mapAlgEnd G (map p hξ hξ) (map_id p hξ) (map_comp p hξ hξ hξ)
    (fun g ↦ map_algebraMap_padicInt p hξ hξ (ρ g))

/-- The integral action is induced by the endomorphism of the untilt. -/
theorem galoisAction_apply (g : G) (a : ACris.Principal p ξ) :
    galoisAction hξ g a = map p hξ hξ (ρ g) a :=
  TauCeti.MulSemiringAction.mapAlgEnd_apply_apply ..

@[simp]
theorem galoisAction_algebraMap (g : G)
    (w : _root_.WittVector p (PreTilt O p)) :
    galoisAction hξ g (algebraMap (_root_.WittVector p (PreTilt O p)) (ACris.Principal p ξ) w) =
      algebraMap (_root_.WittVector p (PreTilt O p)) (ACris.Principal p ξ)
        (_root_.WittVector.map (PreTilt.map p (ρ g)) w) := by
  rw [galoisAction_apply, map_algebraMap]

/-- Fontaine's augmentation is equivariant for the action on the completed envelope. -/
@[simp]
theorem theta_galoisAction (hp : IsRegular (p : O)) (g : G) (a : ACris.Principal p ξ) :
    theta p (RingHom.mem_ker.mp (hξ ▸ Ideal.mem_span_singleton_self ξ)) hp (galoisAction hξ g a) =
      g • (theta p (RingHom.mem_ker.mp (hξ ▸ Ideal.mem_span_singleton_self ξ)) hp a) := by
  rw [galoisAction_apply, theta_map p hξ hξ hp hp, _root_.MulSemiringAction.toRingHom_apply]

/-- The integral Galois action commutes with the completed Witt Frobenius. -/
theorem galoisAction_wittFrobenius (g : G) (a : ACris.Principal p ξ) :
    galoisAction hξ g (periodPDEnvelopeCompletion.wittFrobenius p (PreTilt O p) ξ a) =
      periodPDEnvelopeCompletion.wittFrobenius p (PreTilt O p) ξ (galoisAction hξ g a) := by
  rw [galoisAction_apply, galoisAction_apply, map_wittFrobenius]

/-- Each endomorphism acts continuously on the p-adic completion. -/
theorem continuous_galoisAction (g : G) :
    Continuous (galoisAction hξ g) := by
  rw [funext (galoisAction_apply hξ g)]
  exact continuous_map p hξ hξ _

/-- Equivariance of a map of untilts passes to the integral crystalline rings.
The acting monoids may differ, as in restriction to a subgroup. -/
theorem map_galoisAction
    (hη : RingHom.ker (_root_.WittVector.fontaineTheta R p) = Ideal.span {η})
    (f : O →+* R) (g : G) (k : H) (hf : ∀ x, f (g • x) = k • f x) (a : ACris.Principal p ξ) :
    map p hξ hη f (galoisAction hξ g a) = galoisAction hη k (map p hξ hη f a) := by
  have h : f.comp (ρ g) = (_root_.MulSemiringAction.toRingHom H R k).comp f := RingHom.ext hf
  have e := congrArg (map p hξ hη) h
  rw [map_comp p hξ hξ hη, map_comp p hξ hη hη] at e
  rw [galoisAction_apply, galoisAction_apply]
  exact DFunLike.congr_fun e a

end ACris.Principal

namespace BCrisPlus.Principal

/-- The Galois action on `BCrisPlus.Principal p ξ` by p-adic algebra endomorphisms. -/
def galoisAction : G →* (BCrisPlus.Principal p ξ →ₐ[ℚ_[p]] BCrisPlus.Principal p ξ) :=
  TauCeti.MulSemiringAction.mapAlgEnd G (map p hξ hξ) (map_id p hξ) (map_comp p hξ hξ hξ)
    (fun g ↦ map_algebraMap_padic p hξ hξ (ρ g))

/-- The rational plus action is the map induced by the endomorphism of the untilt. -/
theorem galoisAction_apply (g : G) (a : BCrisPlus.Principal p ξ) :
    galoisAction hξ g a = map p hξ hξ (ρ g) a :=
  TauCeti.MulSemiringAction.mapAlgEnd_apply_apply ..

@[simp]
theorem galoisAction_algebraMap (g : G) (a : ACris.Principal p ξ) :
    galoisAction hξ g (algebraMap (ACris.Principal p ξ) (BCrisPlus.Principal p ξ) a) =
      algebraMap (ACris.Principal p ξ) (BCrisPlus.Principal p ξ)
        (ACris.Principal.galoisAction hξ g a) := by
  rw [galoisAction_apply, ACris.Principal.galoisAction_apply, map_algebraMap]

/-- Equivariance of a map of untilts passes to the rational crystalline plus rings.
The acting monoids may differ, as in restriction to a subgroup. -/
theorem map_galoisAction
    (hη : RingHom.ker (_root_.WittVector.fontaineTheta R p) = Ideal.span {η})
    (f : O →+* R) (g : G) (k : H) (hf : ∀ x, f (g • x) = k • f x) (a : BCrisPlus.Principal p ξ) :
    map p hξ hη f (galoisAction hξ g a) = galoisAction hη k (map p hξ hη f a) := by
  rw [galoisAction_apply, galoisAction_apply]
  simp only [map_def]
  apply Localization.awayNatCastMap_apply_eq_of_comp_eq
  refine RingHom.ext fun x ↦ ?_
  simpa only [ACris.Principal.galoisAction_apply, RingHom.comp_apply] using
    ACris.Principal.map_galoisAction hξ hη f g k hf x

/-- The rational action commutes with the localization of Witt Frobenius. -/
theorem galoisAction_wittFrobenius (g : G) (a : BCrisPlus.Principal p ξ) :
    galoisAction hξ g
        (Localization.awayNatCastMap p (periodPDEnvelopeCompletion.wittFrobenius p (PreTilt O p) ξ)
          a) =
      Localization.awayNatCastMap p (periodPDEnvelopeCompletion.wittFrobenius p (PreTilt O p) ξ)
        (galoisAction hξ g a) := by
  rw [galoisAction_apply, galoisAction_apply, map_wittFrobenius]

/-- The Galois action on the rational crystalline plus ring, as a monoid homomorphism to its ring
endomorphisms. -/
def galoisRingEnd : G →* (BCrisPlus.Principal p ξ →+* BCrisPlus.Principal p ξ) where
  toFun g := (galoisAction hξ g : BCrisPlus.Principal p ξ →+* BCrisPlus.Principal p ξ)
  map_one' := RingHom.ext fun _ ↦ by simp
  map_mul' _ _ := RingHom.ext fun _ ↦ by simp

/-- `galoisRingEnd` evaluates to `galoisAction`. -/
@[simp]
theorem galoisRingEnd_apply (g : G) (x : BCrisPlus.Principal p ξ) :
    galoisRingEnd hξ g x = galoisAction hξ g x :=
  (rfl)

/-- The Galois action on the rational crystalline plus ring by ring endomorphisms. -/
@[instance_reducible]
def mulSemiringAction : MulSemiringAction G (BCrisPlus.Principal p ξ) :=
  MulSemiringAction.compHom (BCrisPlus.Principal p ξ) (galoisRingEnd (G := G) hξ)

/-- The action `mulSemiringAction` is `galoisAction`. -/
theorem smul_def (g : G) (x : BCrisPlus.Principal p ξ) :
    letI := mulSemiringAction (G := G) hξ
    g • x = galoisAction hξ g x :=
  (rfl)

/-- The action `mulSemiringAction` is `ℚ_p`-linear. -/
theorem smulCommClass_padic :
    letI := mulSemiringAction (G := G) hξ
    SMulCommClass G ℚ_[p] (BCrisPlus.Principal p ξ) :=
  letI := mulSemiringAction (G := G) hξ
  ⟨fun g c x ↦ by rw [smul_def, smul_def, map_smul]⟩

end BCrisPlus.Principal

end TauCeti.Perfectoid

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
  rw [galoisAction_apply, theta_map p hp hp, _root_.MulSemiringAction.toRingHom_apply]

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

/-- An action fixing the Cohen inclusion fixes its crystalline lift. -/
theorem galoisAction_unramifiedConstants (g : G) (hg : ∀ x, g • ι x = ι x)
    (x : _root_.WittVector p k) :
    galoisAction p R g (unramifiedConstants p ι x) = unramifiedConstants p ι x := by
  have h : (ρ g).comp ι = ι := RingHom.ext hg
  rw [galoisAction_apply, map_unramifiedConstants, h]

end Constants

end TauCeti.Perfectoid.ACris

namespace TauCeti.Perfectoid.BCrisPlus

variable {ξ : _root_.WittVector p (PreTilt R p)}

variable {G H : Type*} [Monoid G] [Monoid H] [MulSemiringAction G R] [MulSemiringAction H S]

local notation "ρ" => _root_.MulSemiringAction.toRingHom G R

variable (R) in
/-- The induced action on the rational crystalline plus ring. -/
def galoisAction : G →* (BCrisPlus p R →ₐ[ℚ_[p]] BCrisPlus p R) :=
  TauCeti.MulSemiringAction.mapAlgEnd G (map p) (map_id p) (map_comp p)
    (fun g ↦ map_algebraMap_padic p (ρ g))

theorem galoisAction_apply (g : G) (x : BCrisPlus p R) :
    galoisAction p R g x = map p (ρ g) x :=
  TauCeti.MulSemiringAction.mapAlgEnd_apply_apply ..

@[simp]
theorem galoisAction_algebraMap (g : G) (x : ACris p R) :
    galoisAction p R g (algebraMap (ACris p R) (BCrisPlus p R) x) =
      algebraMap (ACris p R) (BCrisPlus p R) (ACris.galoisAction p R g x) := by
  rw [galoisAction_apply, map_algebraMap, ACris.galoisAction_apply]

/-- The induced action commutes with Witt Frobenius. -/
theorem galoisAction_wittFrobenius (g : G) (x : BCrisPlus p R) :
    galoisAction p R g (wittFrobenius p x) = wittFrobenius p (galoisAction p R g x) := by
  rw [galoisAction_apply, galoisAction_apply, map_wittFrobenius]

/-- Principal presentations intertwine the actions even when the generator moves. -/
@[simp]
theorem presentation_galoisAction (hξ : kerθ R = Ideal.span {ξ}) (g : G) (x : BCrisPlus p R) :
    presentation p hξ (galoisAction p R g x) =
      Principal.galoisAction hξ g (presentation p hξ x) := by
  rw [galoisAction_apply, presentation_map p hξ hξ, Principal.galoisAction_apply]

/-- Equivariance passes to rational plus rings, including for restriction of actions. -/
theorem map_galoisAction (f : R →+* S) (g : G) (k : H)
    (hf : ∀ x, f (g • x) = k • f x) (x : BCrisPlus p R) :
    map p f (galoisAction p R g x) = galoisAction p S k (map p f x) := by
  have h : f.comp (ρ g) = (_root_.MulSemiringAction.toRingHom H S k).comp f := RingHom.ext hf
  rw [galoisAction_apply, galoisAction_apply, ← RingHom.comp_apply, ← map_comp, h,
    map_comp, RingHom.comp_apply]

open scoped Isocrystal in
/-- An action fixing the Cohen inclusion fixes the rational unramified constants. -/
theorem galoisAction_unramifiedConstants {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
    (ι : _root_.WittVector p k →+* R) (g : G) (hg : ∀ x, g • ι x = ι x) (x : K(p, k)) :
    galoisAction p R g (unramifiedConstants p ι x) = unramifiedConstants p ι x := by
  have h : (ρ g).comp ι = ι := RingHom.ext hg
  rw [galoisAction_apply, map_unramifiedConstants, h]

variable (R)

/-- The canonical rational crystalline action as ring endomorphisms. -/
def galoisRingEnd : G →* (BCrisPlus p R →+* BCrisPlus p R) where
  toFun g := (galoisAction p R g).toRingHom
  map_one' := RingHom.ext fun _ ↦ by simp
  map_mul' _ _ := RingHom.ext fun _ ↦ by simp

@[simp]
theorem galoisRingEnd_apply (g : G) (x : BCrisPlus p R) :
    galoisRingEnd p R g x = galoisAction p R g x :=
  (rfl)

/-- The induced action by ring endomorphisms on the canonical rational crystalline ring. -/
@[instance_reducible]
def mulSemiringAction : MulSemiringAction G (BCrisPlus p R) :=
  MulSemiringAction.compHom (BCrisPlus p R) (galoisRingEnd (G := G) p R)

theorem smul_def (g : G) (x : BCrisPlus p R) :
    letI := mulSemiringAction (G := G) p R
    g • x = galoisAction p R g x :=
  (rfl)

/-- The canonical rational crystalline action commutes with p-adic scalars. -/
theorem smulCommClass_padic :
    letI := mulSemiringAction (G := G) p R
    SMulCommClass G ℚ_[p] (BCrisPlus p R) :=
  letI := mulSemiringAction (G := G) p R
  ⟨fun g c x ↦ by rw [smul_def, smul_def, map_smul]⟩

end TauCeti.Perfectoid.BCrisPlus

namespace TauCeti.Perfectoid

open scoped ACris TensorProduct

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [IsDomain O]
  [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]
  {ξ : _root_.WittVector p (PreTilt O p)}
  (hξ : RingHom.ker (_root_.WittVector.fontaineTheta O p) = Ideal.span {ξ})
  {G : Type*} [Group G] [MulSemiringAction G O]

local notation "σ" => _root_.MulSemiringAction.toRingEquiv G O

namespace ACris.Principal

/-- The integral Tate logarithm transforms by the cyclotomic character on every
compatible system of roots of unity. -/
@[simp]
theorem galoisAction_tateLogarithm (g : G)
    (x : TateModule p (Additive Oˣ)) :
    galoisAction hξ g (tateLogarithm p hξ x) =
      (cyclotomicCharacter O p (σ g)).val • tateLogarithm p hξ x := by
  rw [galoisAction_apply, MulSemiringAction.toRingHom_eq_toRingEquiv, map_tateLogarithm,
    RingHom.toMonoidHom_eq_coe, (σ g).tateModuleMap_eq_smul, map_smul]

end ACris.Principal

namespace BCrisPlus.Principal

/-- The plus action scales the rational Tate logarithm by the cyclotomic character. -/
@[simp]
theorem galoisAction_rationalTateLogarithm (g : G)
    (x : ℚ_[p] ⊗[ℤ_[p]] TateModule p (Additive Oˣ)) :
    galoisAction hξ g (rationalTateLogarithm p hξ x) =
      (cyclotomicCharacter O p (σ g)).val •
        rationalTateLogarithm p hξ x := by
  rw [galoisAction_apply, MulSemiringAction.toRingHom_eq_toRingEquiv, map_rationalTateLogarithm,
    RingHom.toMonoidHom_eq_coe, (σ g).tateModuleMapLinearMap_eq_smul,
    LinearMap.baseChange_smul, LinearMap.baseChange_id,
    LinearMap.smul_apply, LinearMap.id_apply, LinearMap.map_smul_of_tower]

end BCrisPlus.Principal

end TauCeti.Perfectoid

namespace TauCeti.PadicComplexInt

open Perfectoid
open scoped TauCeti.Perfectoid.ACris

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)] {ε : PreTilt 𝓞_ℂ_[p] p}
  (hε : ε.IsPrimitiveRootSystem)

/-- `σ ∈ Gal(PadicAlgCl p / K)` multiplies the period `t = log[ε]` of `B⁺_cris` by the cyclotomic
character `χ(σ)`. -/
theorem galoisAction_bCrisPlusPeriod (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    BCrisPlus.Principal.galoisAction (ker_fontaineTheta_eq_span_xi hε) σ (bCrisPlusPeriod p ε) =
      algebraMap ℤ_[p] (BCrisPlus.Principal p (xi p ε))
        (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv).val * bCrisPlusPeriod p ε := by
  rw [bCrisPlusPeriod_def, BCrisPlus.Principal.galoisAction_algebraMap,
    ACris.Principal.galoisAction_apply, toRingHom_eq_galoisEquiv, ACris.Principal.map_def,
    map_cyclotomicLogarithm_galoisEquiv hε σ, map_mul,
    ← IsScalarTower.algebraMap_apply]

end TauCeti.PadicComplexInt
