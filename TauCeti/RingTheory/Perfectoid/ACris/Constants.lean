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
The canonical lift to `ACris` agrees with the lift in every principal presentation.
Inverting `p` gives coefficient maps from `K₀ = Frac W(k)` to `BCrisPlus p R` and to
each `BCrisPlus.Principal p ξ`. The theorem `BCrisPlus.presentation_unramifiedConstants`
identifies these maps whenever `ξ` generates Fontaine's kernel.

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

namespace ACris.Principal

variable {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]
  (ξ : _root_.WittVector p (PreTilt R p)) (ι : _root_.WittVector p k →+* R)

/-- Integral unramified constants in `ACris.Principal p ξ` for arbitrary `ξ`.
This presents `ACris p R` when `ξ` generates the kernel of Fontaine’s map. -/
def unramifiedConstants : _root_.WittVector p k →+* ACris.Principal p ξ :=
  (algebraMap (_root_.WittVector p (PreTilt R p)) (ACris.Principal p ξ)).comp
    (_root_.WittVector.map ((PreTilt.wittVectorHomEquiv p k R).symm ι))

theorem unramifiedConstants_apply (x : _root_.WittVector p k) :
    unramifiedConstants p ξ ι x =
      algebraMap (_root_.WittVector p (PreTilt R p)) (ACris.Principal p ξ)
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
      algebraMap ℤ_[p] (ACris.Principal p ξ) z := by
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

end ACris.Principal

namespace ACris

local notation:max "kerθ" A:max => RingHom.ker (_root_.WittVector.fontaineTheta A p)
local notation:max "W" A:max => _root_.WittVector p (PreTilt A p)

variable {ξ : _root_.WittVector p (PreTilt R p)}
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

/-- Frobenius on the unramified constants is the coefficient Frobenius. -/
@[simp]
theorem wittFrobenius_unramifiedConstants (x : _root_.WittVector p k) :
    wittFrobenius p (unramifiedConstants p ι x) =
      unramifiedConstants p ι (_root_.WittVector.frobenius x) := by
  simp only [unramifiedConstants_apply, wittFrobenius_algebraMap, _root_.WittVector.map_frobenius]

end ACris

section Coefficients

variable {k : Type*} [Field k] [CharP k p]
  {A B : Type*} [CommRing A] [CommRing B]

local notation "Wk" => _root_.WittVector p k
local notation "L" X => Localization.Away (p : X)

private def liftConstants (f : Wk →+* A) : K(p, k) →+* L A :=
  IsLocalization.map (M := Submonoid.powers (p : Wk)) (T := Submonoid.powers (p : A))
    (L A) f (Submonoid.powers_le.mpr (by simp))

private theorem liftConstants_padicMap [Algebra ℤ_[p] A] [Algebra ℚ_[p] (L A)]
    [IsScalarTower ℤ_[p] ℚ_[p] (L A)] (f : Wk →+* A)
    (hf : ∀ z, f (TauCeti.WittVector.padicConstants p k z) = algebraMap ℤ_[p] A z)
    (q : ℚ_[p]) :
    liftConstants p f (TauCeti.WittVector.FractionRing.padicMap p k q) =
      algebraMap ℚ_[p] (L A) q := by
  refine RingHom.congr_fun
    (f := (liftConstants p f).comp (TauCeti.WittVector.FractionRing.padicMap p k))
    (g := algebraMap ℚ_[p] (L A)) ?_ q
  apply IsLocalization.ringHom_ext (Submonoid.powers (p : ℤ_[p]))
  apply RingHom.ext
  intro z
  simp only [RingHom.comp_apply, PadicInt.algebraMap_apply,
    TauCeti.WittVector.FractionRing.padicMap_coe, liftConstants, IsLocalization.map_eq, hf]
  rw [← PadicInt.algebraMap_apply, ← IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p],
    ← IsScalarTower.algebraMap_apply ℤ_[p] A]

private theorem map_liftConstants (h : A →+* B) (f : Wk →+* A) (g : Wk →+* B)
    (hf : ∀ w, h (f w) = g w) (x : K(p, k)) :
    Localization.awayNatCastMap p h (liftConstants p f x) = liftConstants p g x := by
  refine (RingHom.congr_fun (g := (Localization.awayNatCastMap p h).comp
    (liftConstants p f)) ?_ x).symm
  apply IsLocalization.map_unique
  intro w
  simp only [RingHom.comp_apply, liftConstants, IsLocalization.map_eq,
    Localization.awayNatCastMap_algebraMap, hf]

private theorem frobenius_liftConstants [PerfectRing k p] (h : A →+* A) (f : Wk →+* A)
    (hf : ∀ w, h (f w) = f (_root_.WittVector.frobenius w)) (x : K(p, k)) :
    Localization.awayNatCastMap p h (liftConstants p f x) = liftConstants p f (φ(p, k) x) := by
  rw [map_liftConstants p h f (f.comp _root_.WittVector.frobenius) hf]
  refine RingHom.congr_fun (g := (liftConstants p f).comp φ(p, k)) ?_ x
  apply IsLocalization.map_unique
  intro w
  simp only [RingHom.comp_apply, _root_.WittVector.FractionRing.frobenius_algebraMap,
    liftConstants, IsLocalization.map_eq]

omit [IsAdicComplete (span {(p : R)}) R] in
private theorem liftConstants_injective (f : Wk →+* A) (θ : A →+* R) (hp : IsRegular (p : R)) :
    Function.Injective (liftConstants p f) := by
  have : Nontrivial R := not_subsingleton_iff_nontrivial.mp fun h ↦
    (Fact.out : ¬IsUnit (p : R)) (isUnit_of_subsingleton _)
  have : Nontrivial (L R) :=
    (IsLocalization.injective _ (Submonoid.powers_le.mpr hp.mem_nonZeroDivisors)).nontrivial
  have : Nontrivial (L A) := (Localization.awayNatCastMap p θ).domain_nontrivial
  exact (liftConstants p f).injective

end Coefficients

namespace BCrisPlus.Principal

variable {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
  (ξ : _root_.WittVector p (PreTilt R p)) (ι : _root_.WittVector p k →+* R)

/-- Unramified constants in `BCrisPlus.Principal p ξ` for arbitrary `ξ`.
This presents `BCrisPlus p R` when `ξ` generates the kernel of Fontaine’s map. -/
def unramifiedConstants : K(p, k) →+* BCrisPlus.Principal p ξ :=
  liftConstants p (ACris.Principal.unramifiedConstants p ξ ι)

@[simp]
theorem unramifiedConstants_algebraMap (x : _root_.WittVector p k) :
    unramifiedConstants p ξ ι (algebraMap (_root_.WittVector p k) K(p, k) x) =
      algebraMap (ACris.Principal p ξ) (BCrisPlus.Principal p ξ)
        (ACris.Principal.unramifiedConstants p ξ ι x) := by
  simp only [unramifiedConstants, liftConstants, IsLocalization.map_eq]

/-- The coefficient map respects the canonical rational p-adic scalars. -/
@[simp]
theorem unramifiedConstants_padicMap (q : ℚ_[p]) :
    unramifiedConstants p ξ ι (TauCeti.WittVector.FractionRing.padicMap p k q) =
      algebraMap ℚ_[p] (BCrisPlus.Principal p ξ) q :=
  liftConstants_padicMap p _ (ACris.Principal.unramifiedConstants_padicConstants p ξ ι) q

/-- Localized Frobenius acts on the unramified field by its canonical automorphism. -/
@[simp]
theorem awayNatCastMap_wittFrobenius_unramifiedConstants (x : K(p, k)) :
    Localization.awayNatCastMap p (F ξ) (unramifiedConstants p ξ ι x) =
      unramifiedConstants p ξ ι (φ(p, k) x) :=
  frobenius_liftConstants p (F ξ) _ (ACris.Principal.wittFrobenius_unramifiedConstants p ξ ι) x

variable {ξ} {η : _root_.WittVector p (PreTilt S p)}
  (hξ : RingHom.ker (_root_.WittVector.fontaineTheta R p) = span {ξ})
  (hη : RingHom.ker (_root_.WittVector.fontaineTheta S p) = span {η})

/-- Transport of rational constants along a homomorphism of untilts. -/
@[simp]
theorem map_unramifiedConstants (f : R →+* S) (x : K(p, k)) :
    map p hξ hη f (unramifiedConstants p ξ ι x) = unramifiedConstants p η (f.comp ι) x := by
  rw [map_def]
  exact map_liftConstants p (ACris.Principal.map p hξ hη f) _ _
    (ACris.Principal.map_unramifiedConstants p ι hξ hη f) x

/-- For p-torsion-free untilts, the unramified coefficient map is an embedding
for any element of Fontaine's kernel. -/
theorem unramifiedConstants_injective (hξ : _root_.WittVector.fontaineTheta R p ξ = 0)
    (hp : IsRegular (p : R)) :
    Function.Injective (unramifiedConstants p ξ ι) :=
  liftConstants_injective p _
    ((_root_.WittVector.fontaineTheta R p).augmentPeriodPDEnvelopeCompletion hξ hp) hp

end BCrisPlus.Principal

namespace BCrisPlus

variable {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
  (ι : _root_.WittVector p k →+* R)

/-- The map from the unramified coefficient field to the canonical crystalline plus ring
obtained by inverting p in the integral coefficient map. -/
def unramifiedConstants : K(p, k) →+* BCrisPlus p R :=
  liftConstants p (ACris.unramifiedConstants p ι)

@[simp]
theorem unramifiedConstants_algebraMap (x : _root_.WittVector p k) :
    unramifiedConstants p ι (algebraMap (_root_.WittVector p k) K(p, k) x) =
      algebraMap (ACris p R) (BCrisPlus p R)
        (ACris.unramifiedConstants p ι x) := by
  simp only [unramifiedConstants, liftConstants, IsLocalization.map_eq]

/-- The coefficient map respects the canonical rational p-adic scalars. -/
@[simp]
theorem unramifiedConstants_padicMap (q : ℚ_[p]) :
    unramifiedConstants p ι (TauCeti.WittVector.FractionRing.padicMap p k q) =
      algebraMap ℚ_[p] (BCrisPlus p R) q :=
  liftConstants_padicMap p _ (ACris.unramifiedConstants_padicConstants p ι) q

/-- Localized Frobenius acts on the unramified field by its canonical automorphism. -/
@[simp]
theorem wittFrobenius_unramifiedConstants (x : K(p, k)) :
    wittFrobenius p (unramifiedConstants p ι x) =
      unramifiedConstants p ι (φ(p, k) x) := by
  rw [wittFrobenius_def]
  exact frobenius_liftConstants p (ACris.wittFrobenius p) _
    (ACris.wittFrobenius_unramifiedConstants p ι) x

/-- Rational coefficients are natural in the untilt. -/
@[simp]
theorem map_unramifiedConstants (f : R →+* S) (x : K(p, k)) :
    map p f (unramifiedConstants p ι x) = unramifiedConstants p (f.comp ι) x := by
  rw [map_def]
  exact map_liftConstants p (ACris.map p f) _ _ (ACris.map_unramifiedConstants p ι f) x

/-- Every principal presentation preserves the unramified coefficient field. -/
@[simp]
theorem presentation_unramifiedConstants {ξ : _root_.WittVector p (PreTilt R p)}
    (hξ : RingHom.ker (_root_.WittVector.fontaineTheta R p) = span {ξ}) (x : K(p, k)) :
    presentation p hξ (unramifiedConstants p ι x) = Principal.unramifiedConstants p ξ ι x := by
  rw [presentation_apply]
  exact map_liftConstants p (ACris.presentation p hξ).toRingHom _ _
    (ACris.presentation_unramifiedConstants p ι hξ) x

/-- Over a p-torsion-free untilt the canonical unramified coefficient map is an embedding. -/
theorem unramifiedConstants_injective (hp : IsRegular (p : R)) :
    Function.Injective (unramifiedConstants p ι) :=
  liftConstants_injective p _ (ACris.theta p hp) hp

end BCrisPlus

end TauCeti.Perfectoid
