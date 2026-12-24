/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.Perfectoid.ACris.Basic
public import TauCeti.RingTheory.Perfectoid.PreTilt.Lift
public import TauCeti.RingTheory.WittVector.FractionRing.Padic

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
    IsScalarTower.algebraMap_apply ℤ_[p] (_root_.WittVector p (PreTilt R p)),
    TauCeti.WittVector.algebraMap_eq_padicConstants]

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
  rw [unramifiedConstants_apply, map_algebraMap, unramifiedConstants_apply,
    ← PreTilt.map_comp_wittVectorHomEquiv_symm, _root_.WittVector.map_comp, RingHom.comp_apply]

end ACris

section Localization

variable {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
  (X : Type*) [CommSemiring X] [Algebra (_root_.WittVector p (PreTilt R p)) X]
  (ι : _root_.WittVector p k →+* R)

local notation "W" => _root_.WittVector p (PreTilt R p)
local notation "j" => _root_.WittVector.map (Equiv.symm (PreTilt.wittVectorHomEquiv p k R) ι)

/-- Extend Cohen coefficients to any Witt algebra of the tilt after inverting p. -/
def _root_.Localization.awayUnramifiedConstants : K(p, k) →+* Localization.Away (p : X) :=
  IsLocalization.Away.lift (p : _root_.WittVector p k)
    (g := (algebraMap W (Localization.Away (p : X))).comp j) (by
      rw [map_natCast]
      simpa only [map_natCast] using
        IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : X)) (p : X))

@[simp]
theorem _root_.Localization.awayUnramifiedConstants_algebraMap (x : _root_.WittVector p k) :
    Localization.awayUnramifiedConstants p X ι (algebraMap (_root_.WittVector p k) K(p, k) x) =
      algebraMap W (Localization.Away (p : X)) (j x) :=
  IsLocalization.Away.lift_eq (p : _root_.WittVector p k) _ x

local notation "B" => Localization.Away (p : X)

/-- The localized coefficient map preserves rational p-adic scalars. -/
@[simp]
theorem _root_.Localization.awayUnramifiedConstants_padicMap
    [Algebra ℤ_[p] X] [IsScalarTower ℤ_[p] W X]
    [Algebra ℚ_[p] B] [IsScalarTower ℤ_[p] ℚ_[p] B] (q : ℚ_[p]) :
    Localization.awayUnramifiedConstants p X ι (TauCeti.WittVector.FractionRing.padicMap p k q) =
      algebraMap ℚ_[p] B q := by
  have h : (Localization.awayUnramifiedConstants p X ι).comp
      (TauCeti.WittVector.FractionRing.padicMap p k) =
      algebraMap ℚ_[p] B := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : ℤ_[p]))
    ext z
    simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p]]
    simp only [PadicInt.algebraMap_apply, TauCeti.WittVector.FractionRing.padicMap_coe,
      Localization.awayUnramifiedConstants_algebraMap, TauCeti.WittVector.map_padicConstants,
      IsScalarTower.algebraMap_apply ℤ_[p] W B, TauCeti.WittVector.algebraMap_eq_padicConstants]
  exact DFunLike.congr_fun h q

/-- Maps inducing the tilt map on Witt vectors transport the localized coefficients. -/
theorem _root_.Localization.map_awayUnramifiedConstants
    (Y : Type*) [CommSemiring Y] [Algebra (_root_.WittVector p (PreTilt S p)) Y]
    (f : R →+* S) (g : B →+* Localization.Away (p : Y))
    (hg : ∀ w, g (algebraMap W B w) = algebraMap (_root_.WittVector p (PreTilt S p))
      (Localization.Away (p : Y)) (_root_.WittVector.map (PreTilt.map p f) w)) (x : K(p, k)) :
    g (Localization.awayUnramifiedConstants p X ι x) =
      Localization.awayUnramifiedConstants p Y (f.comp ι) x := by
  have h : g.comp (Localization.awayUnramifiedConstants p X ι) =
      Localization.awayUnramifiedConstants p Y (f.comp ι) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : _root_.WittVector p k))
    apply RingHom.ext
    intro w
    simp only [RingHom.comp_apply, Localization.awayUnramifiedConstants_algebraMap, hg,
      ← PreTilt.map_comp_wittVectorHomEquiv_symm, _root_.WittVector.map_comp]
  exact RingHom.congr_fun h x

/-- A lift of Witt Frobenius acts on the localized coefficients by Frobenius. -/
theorem _root_.Localization.frobenius_awayUnramifiedConstants (g : B →+* B)
    (hg : ∀ w, g (algebraMap W B w) = algebraMap W B (_root_.WittVector.frobenius w))
    (x : K(p, k)) :
    g (Localization.awayUnramifiedConstants p X ι x) =
      Localization.awayUnramifiedConstants p X ι (φ(p, k) x) := by
  have h : g.comp (Localization.awayUnramifiedConstants p X ι) =
      (Localization.awayUnramifiedConstants p X ι).comp φ(p, k) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : _root_.WittVector p k))
    apply RingHom.ext
    intro w
    simp only [RingHom.comp_apply, _root_.WittVector.FractionRing.frobenius_algebraMap,
      Localization.awayUnramifiedConstants_algebraMap, hg, _root_.WittVector.map_frobenius]
  exact RingHom.congr_fun h x

end Localization

namespace BCrisPlus

variable {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
  (ξ : _root_.WittVector p (PreTilt R p)) (ι : _root_.WittVector p k →+* R)

/-- The unramified coefficient map into rational crystalline plus periods. -/
def unramifiedConstants : K(p, k) →+* BCrisPlus p ξ :=
  Localization.awayUnramifiedConstants p (ACris p ξ) ι

theorem unramifiedConstants_def :
    unramifiedConstants p ξ ι = Localization.awayUnramifiedConstants p (ACris p ξ) ι :=
  (rfl)

@[simp]
theorem unramifiedConstants_algebraMap (x : _root_.WittVector p k) :
    unramifiedConstants p ξ ι (algebraMap (_root_.WittVector p k) K(p, k) x) =
      algebraMap (ACris p ξ) (BCrisPlus p ξ) (ACris.unramifiedConstants p ξ ι x) := by
  rw [ACris.unramifiedConstants_apply, ← IsScalarTower.algebraMap_apply]
  exact Localization.awayUnramifiedConstants_algebraMap p (ACris p ξ) ι x

/-- The coefficient map respects the canonical rational p-adic scalars. -/
@[simp]
theorem unramifiedConstants_padicMap (q : ℚ_[p]) :
    unramifiedConstants p ξ ι (TauCeti.WittVector.FractionRing.padicMap p k q) =
      algebraMap ℚ_[p] (BCrisPlus p ξ) q :=
  Localization.awayUnramifiedConstants_padicMap p (ACris p ξ) ι q

/-- Localized Frobenius acts on the unramified field by its canonical automorphism. -/
@[simp]
theorem awayNatCastMap_wittFrobenius_unramifiedConstants (x : K(p, k)) :
    Localization.awayNatCastMap p (F ξ) (unramifiedConstants p ξ ι x) =
      unramifiedConstants p ξ ι (φ(p, k) x) := by
  refine Localization.frobenius_awayUnramifiedConstants p (ACris p ξ) ι
    (Localization.awayNatCastMap p (F ξ)) (fun w ↦ ?_) x
  simp [IsScalarTower.algebraMap_apply _ (ACris p ξ) (BCrisPlus p ξ)]

variable {ξ} {η : _root_.WittVector p (PreTilt S p)}
  (hξ : RingHom.ker (_root_.WittVector.fontaineTheta R p) = span {ξ})
  (hη : RingHom.ker (_root_.WittVector.fontaineTheta S p) = span {η})

/-- Transport of rational constants along a homomorphism of untilts. -/
@[simp]
theorem map_unramifiedConstants (f : R →+* S) (x : K(p, k)) :
    map p hξ hη f (unramifiedConstants p ξ ι x) = unramifiedConstants p η (f.comp ι) x := by
  refine Localization.map_awayUnramifiedConstants p (ACris p ξ) ι (ACris p η) f
    (map p hξ hη f) (fun w ↦ ?_) x
  rw [IsScalarTower.algebraMap_apply _ (ACris p ξ), map_algebraMap, ACris.map_algebraMap,
    ← IsScalarTower.algebraMap_apply]

/-- For p-torsion-free untilts, the unramified coefficient map is an embedding
for any element of Fontaine's kernel. -/
theorem unramifiedConstants_injective (hξ : _root_.WittVector.fontaineTheta R p ξ = 0)
    (hp : IsRegular (p : R)) :
    Function.Injective (unramifiedConstants p ξ ι) := by
  let θ := (_root_.WittVector.fontaineTheta R p).augmentPeriodPDEnvelopeCompletion hξ hp
  have : Nontrivial R := not_subsingleton_iff_nontrivial.mp fun h ↦
    (Fact.out : ¬IsUnit (p : R)) (isUnit_of_subsingleton _)
  have : Nontrivial (BCrisPlus p ξ) :=
    Localization.nontrivial_away_of_map p θ fun ⟨n, hn⟩ ↦ (hp.pow n).ne_zero hn
  exact (unramifiedConstants p ξ ι).injective

end BCrisPlus

end TauCeti.Perfectoid
