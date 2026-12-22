/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.Perfectoid.ACris.Basic
public import TauCeti.RingTheory.Perfectoid.PreTilt.Lift
public import TauCeti.RingTheory.WittVector.FractionRing.Padic
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# Unramified constants in crystalline plus periods

Given a Cohen inclusion `ι : W(k) → O`, the adjunction `PreTilt.wittVectorHomEquiv`
gives a map from the perfect residue field to the tilt of `O`. Applying Witt vectors
and passing to the completed divided-power envelope lifts `ι` through Fontaine's map.
Inverting `p` gives the coefficient map from `K₀ = Frac W(k)` to `B_cris⁺`.

Naturality includes changes of kernel generator. In particular, automorphisms of
`O` fixing the Cohen inclusion fix these coefficients, so the coefficients act
on crystalline invariants. Frobenius acts on the coefficients by Witt Frobenius.

## References

* Brinon and Conrad, *CMI summer school notes on p-adic Hodge theory*, §9.1.
-/

public noncomputable section

namespace TauCeti.Perfectoid

open Ideal (span)
open scoped ACris Isocrystal

variable (p : ℕ) [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  [Fact ¬IsUnit (p : S)] [IsAdicComplete (span {(p : S)}) S]

local notation "F" => periodPDEnvelopeCompletion.wittFrobenius p (PreTilt R p)

namespace ACris

variable {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]
  (ξ : _root_.WittVector p (PreTilt R p)) (ι : _root_.WittVector p k →+* R)

/-- Integral unramified constants in the principal presentation of the crystalline ring. -/
def unramifiedConstants : _root_.WittVector p k →+* ACris p ξ :=
  (algebraMap (_root_.WittVector p (PreTilt R p)) (ACris p ξ)).comp
    (_root_.WittVector.map ((PreTilt.wittVectorHomEquiv p k R).symm ι))

theorem unramifiedConstants_apply (x : _root_.WittVector p k) :
    unramifiedConstants p ξ ι x = algebraMap (_root_.WittVector p (PreTilt R p)) (ACris p ξ)
      (_root_.WittVector.map ((PreTilt.wittVectorHomEquiv p k R).symm ι) x) :=
  (rfl)

/-- Witt Frobenius on the completed envelope restricts to the coefficient Frobenius. -/
@[simp]
theorem wittFrobenius_unramifiedConstants (x : _root_.WittVector p k) :
    F ξ (unramifiedConstants p ξ ι x) =
      unramifiedConstants p ξ ι (_root_.WittVector.frobenius x) := by
  simp only [unramifiedConstants_apply, periodPDEnvelopeCompletion.wittFrobenius_algebraMap,
    _root_.WittVector.map_frobenius]

/-- The integral coefficient map extends the canonical p-adic integer scalars. -/
@[simp]
theorem unramifiedConstants_padicConstants (z : ℤ_[p]) :
    unramifiedConstants p ξ ι (TauCeti.WittVector.padicConstants p k z) =
      algebraMap ℤ_[p] (ACris p ξ) z := by
  rw [unramifiedConstants_apply, TauCeti.WittVector.map_padicConstants,
    IsScalarTower.algebraMap_apply ℤ_[p] (_root_.WittVector p (PreTilt R p))]
  -- Both constructions use the inverse of the Witt equivalence over the prime field.
  apply congrArg (algebraMap (_root_.WittVector p (PreTilt R p)) (ACris p ξ))
  apply _root_.WittVector.ext
  intro n
  rw [TauCeti.WittVector.padicConstants_apply, _root_.WittVector.map_coeff]
  exact (TauCeti.WittVector.coeff_padicIntHom p (PreTilt R p) z n).symm

variable {ξ} {η : _root_.WittVector p (PreTilt S p)}
  (hξ : RingHom.ker (_root_.WittVector.fontaineTheta R p) = span {ξ})
  (hη : RingHom.ker (_root_.WittVector.fontaineTheta S p) = span {η})

/-- Fontaine's map recovers the given coefficient homomorphism. -/
@[simp]
theorem theta_unramifiedConstants (hp : IsRegular (p : R)) (x : _root_.WittVector p k) :
    theta p hξ hp (unramifiedConstants p ξ ι x) = ι x := by
  rw [unramifiedConstants_apply, theta_algebraMap, ← RingHom.comp_apply,
    ← PreTilt.wittVectorHomEquiv_apply, Equiv.apply_symm_apply]

/-- Transport of integral constants along a homomorphism of untilts. -/
@[simp]
theorem map_unramifiedConstants (f : R →+* S) (x : _root_.WittVector p k) :
    map p hξ hη f (unramifiedConstants p ξ ι x) = unramifiedConstants p η (f.comp ι) x := by
  have h : (PreTilt.map p f).comp ((PreTilt.wittVectorHomEquiv p k R).symm ι) =
      (PreTilt.wittVectorHomEquiv p k S).symm (f.comp ι) := by
    rw [Equiv.eq_symm_apply, PreTilt.wittVectorHomEquiv_apply,
      _root_.WittVector.map_comp, ← RingHom.comp_assoc, _root_.WittVector.theta_natural_comp,
      RingHom.comp_assoc, ← PreTilt.wittVectorHomEquiv_apply, Equiv.apply_symm_apply]
  rw [unramifiedConstants_apply, map_algebraMap, unramifiedConstants_apply, ← h,
    _root_.WittVector.map_comp, RingHom.comp_apply]

end ACris

namespace BCrisPlus

variable {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
  (ξ : _root_.WittVector p (PreTilt R p)) (ι : _root_.WittVector p k →+* R)

local instance : IsLocalization.Away (p : _root_.WittVector p k) K(p, k) :=
  (_root_.WittVector.irreducible p).isLocalizationAway_fractionRing

/-- The unramified coefficient map into rational crystalline plus periods. -/
def unramifiedConstants : K(p, k) →+* BCrisPlus p ξ :=
  IsLocalization.Away.lift (p : _root_.WittVector p k)
    (g := (algebraMap (ACris p ξ) (BCrisPlus p ξ)).comp (ACris.unramifiedConstants p ξ ι))
    (by
      rw [RingHom.comp_apply, map_natCast]
      exact IsLocalization.Away.algebraMap_isUnit _)

@[simp]
theorem unramifiedConstants_algebraMap (x : _root_.WittVector p k) :
    unramifiedConstants p ξ ι (algebraMap (_root_.WittVector p k) K(p, k) x) =
      algebraMap (ACris p ξ) (BCrisPlus p ξ) (ACris.unramifiedConstants p ξ ι x) :=
  IsLocalization.Away.lift_eq (p : _root_.WittVector p k) _ x

/-- The coefficient map respects the canonical rational p-adic scalars. -/
@[simp]
theorem unramifiedConstants_padicMap (q : ℚ_[p]) :
    unramifiedConstants p ξ ι (TauCeti.WittVector.FractionRing.padicMap p k q) =
      algebraMap ℚ_[p] (BCrisPlus p ξ) q := by
  have h : (unramifiedConstants p ξ ι).comp (TauCeti.WittVector.FractionRing.padicMap p k) =
      algebraMap ℚ_[p] (BCrisPlus p ξ) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : ℤ_[p]))
    apply RingHom.ext
    intro z
    simp only [RingHom.comp_apply]
    rw [PadicInt.algebraMap_apply,
      TauCeti.WittVector.FractionRing.padicMap_coe, unramifiedConstants_algebraMap,
      ACris.unramifiedConstants_padicConstants, ← PadicInt.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p],
      ← IsScalarTower.algebraMap_apply ℤ_[p] (ACris p ξ)]
  exact DFunLike.congr_fun h q

/-- Localized Frobenius acts on the unramified field by its canonical automorphism. -/
@[simp]
theorem awayNatCastMap_wittFrobenius_unramifiedConstants (x : K(p, k)) :
    Localization.awayNatCastMap p (F ξ) (unramifiedConstants p ξ ι x) =
      unramifiedConstants p ξ ι (φ(p, k) x) := by
  have h : (Localization.awayNatCastMap p (F ξ)).comp (unramifiedConstants p ξ ι) =
      (unramifiedConstants p ξ ι).comp φ(p, k) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : _root_.WittVector p k))
    apply RingHom.ext
    intro w
    simp only [RingHom.comp_apply, _root_.WittVector.FractionRing.frobenius_algebraMap,
      unramifiedConstants_algebraMap, Localization.awayNatCastMap_algebraMap,
      ACris.wittFrobenius_unramifiedConstants]
  exact DFunLike.congr_fun h x

variable {ξ} {η : _root_.WittVector p (PreTilt S p)}
  (hξ : RingHom.ker (_root_.WittVector.fontaineTheta R p) = span {ξ})
  (hη : RingHom.ker (_root_.WittVector.fontaineTheta S p) = span {η})

/-- Transport of rational constants along a homomorphism of untilts. -/
@[simp]
theorem map_unramifiedConstants (f : R →+* S) (x : K(p, k)) :
    map p hξ hη f (unramifiedConstants p ξ ι x) = unramifiedConstants p η (f.comp ι) x := by
  have h : (map p hξ hη f).comp (unramifiedConstants p ξ ι) =
      unramifiedConstants p η (f.comp ι) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : _root_.WittVector p k))
    apply RingHom.ext
    intro w
    simp only [RingHom.comp_apply, unramifiedConstants_algebraMap, map_algebraMap,
      ACris.map_unramifiedConstants]
  exact DFunLike.congr_fun h x

include hξ in
/-- For p-torsion-free untilts, the unramified coefficient map is an embedding. -/
theorem unramifiedConstants_injective (hp : IsRegular (p : R)) :
    Function.Injective (unramifiedConstants p ξ ι) := by
  have : Nontrivial R := not_subsingleton_iff_nontrivial.mp fun h ↦
    (Fact.out : ¬IsUnit (p : R)) (isUnit_of_subsingleton _)
  have : Nontrivial (Localization.Away (p : R)) :=
    (IsLocalization.injective _ (Submonoid.powers_le.mpr hp.mem_nonZeroDivisors)).nontrivial
  have : Nontrivial (BCrisPlus p ξ) :=
    (Localization.awayNatCastMap p (ACris.theta p hξ hp)).domain_nontrivial
  exact (unramifiedConstants p ξ ι).injective

end BCrisPlus

end TauCeti.Perfectoid
