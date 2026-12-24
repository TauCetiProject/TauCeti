/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Ring.Action.End
public import TauCeti.NumberTheory.Padics.Complex.Basic
public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.NumberTheory.Padics.Complex.MaximalIdeal
public import TauCeti.RingTheory.Perfectoid.ACris.TateModule

/-!
# Galois actions on crystalline plus rings

A monoid acting by ring endomorphisms on a p-adically complete untilt acts on its
principal presentations of the integral and rational crystalline plus rings. In
particular one can use the action on the valuation ring of a completed algebraic
closure, without an embedding of the base field into the completed algebraic
closure of the p-adics.

The actions commute with Witt Frobenius and are natural for equivariant maps of
untilts, including the identity with different choices of Fontaine kernel generator.
The rational action is also packaged as a monoid homomorphism to ring endomorphisms
(`TauCeti.Perfectoid.BCrisPlus.galoisRingEnd`) and as a `MulSemiringAction`
(`TauCeti.Perfectoid.BCrisPlus.mulSemiringAction`).
The generator need not be fixed. Fontaine's augmentation is equivariant on the
integral ring.

For the action of a Galois group over a base field inside the algebraic closure of the p-adics on
the integers of the completed algebraic closure, both actions are multiplication by the cyclotomic
character on the whole image of the Tate logarithm, independently of the kernel generator.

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

namespace ACris

/-- The action on the completed envelope by p-adic integer algebra endomorphisms. -/
def galoisAction : G →* (ACris p ξ →ₐ[ℤ_[p]] ACris p ξ) :=
  TauCeti.MulSemiringAction.mapAlgEnd G (map p hξ hξ) (map_id p hξ) (map_comp p hξ hξ hξ)
    (fun g ↦ map_algebraMap_padicInt p hξ hξ (ρ g))

/-- The integral action is induced by the endomorphism of the untilt. -/
theorem galoisAction_apply (g : G) (a : ACris p ξ) :
    galoisAction hξ g a = map p hξ hξ (ρ g) a :=
  TauCeti.MulSemiringAction.mapAlgEnd_apply_apply ..

@[simp]
theorem galoisAction_algebraMap (g : G)
    (w : _root_.WittVector p (PreTilt O p)) :
    galoisAction hξ g (algebraMap (_root_.WittVector p (PreTilt O p)) (ACris p ξ) w) =
      algebraMap (_root_.WittVector p (PreTilt O p)) (ACris p ξ)
        (_root_.WittVector.map (PreTilt.map p (ρ g)) w) := by
  rw [galoisAction_apply, map_algebraMap]

/-- Fontaine's augmentation is equivariant for the action on the completed envelope. -/
@[simp]
theorem theta_galoisAction (hp : IsRegular (p : O)) (g : G) (a : ACris p ξ) :
    theta p hξ hp (galoisAction hξ g a) =
      g • (theta p hξ hp a) := by
  rw [galoisAction_apply, theta_map p hξ hξ hp hp, _root_.MulSemiringAction.toRingHom_apply]

/-- The integral Galois action commutes with the completed Witt Frobenius. -/
theorem galoisAction_wittFrobenius (g : G) (a : ACris p ξ) :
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
    (f : O →+* R) (g : G) (k : H) (hf : ∀ x, f (g • x) = k • f x) (a : ACris p ξ) :
    map p hξ hη f (galoisAction hξ g a) = galoisAction hη k (map p hξ hη f a) := by
  have h : f.comp (ρ g) = (_root_.MulSemiringAction.toRingHom H R k).comp f := RingHom.ext hf
  have e := congrArg (map p hξ hη) h
  rw [map_comp p hξ hξ hη, map_comp p hξ hη hη] at e
  rw [galoisAction_apply, galoisAction_apply]
  exact DFunLike.congr_fun e a

end ACris

namespace BCrisPlus

/-- The Galois action on the rational crystalline plus ring, by p-adic algebra endomorphisms. -/
def galoisAction : G →* (BCrisPlus p ξ →ₐ[ℚ_[p]] BCrisPlus p ξ) :=
  TauCeti.MulSemiringAction.mapAlgEnd G (map p hξ hξ) (map_id p hξ) (map_comp p hξ hξ hξ)
    (fun g ↦ map_algebraMap_padic p hξ hξ (ρ g))

/-- The rational plus action is the map induced by the endomorphism of the untilt. -/
theorem galoisAction_apply (g : G) (a : BCrisPlus p ξ) :
    galoisAction hξ g a = map p hξ hξ (ρ g) a :=
  TauCeti.MulSemiringAction.mapAlgEnd_apply_apply ..

@[simp]
theorem galoisAction_algebraMap (g : G) (a : ACris p ξ) :
    galoisAction hξ g (algebraMap (ACris p ξ) (BCrisPlus p ξ) a) =
      algebraMap (ACris p ξ) (BCrisPlus p ξ) (ACris.galoisAction hξ g a) := by
  rw [galoisAction_apply, ACris.galoisAction_apply, map_algebraMap]

/-- Equivariance of a map of untilts passes to the rational crystalline plus rings.
The acting monoids may differ, as in restriction to a subgroup. -/
theorem map_galoisAction
    (hη : RingHom.ker (_root_.WittVector.fontaineTheta R p) = Ideal.span {η})
    (f : O →+* R) (g : G) (k : H) (hf : ∀ x, f (g • x) = k • f x) (a : BCrisPlus p ξ) :
    map p hξ hη f (galoisAction hξ g a) = galoisAction hη k (map p hξ hη f a) := by
  rw [galoisAction_apply, galoisAction_apply]
  simp only [map_def]
  apply Localization.awayNatCastMap_apply_eq_of_comp_eq
  refine RingHom.ext fun x ↦ ?_
  simpa only [ACris.galoisAction_apply, RingHom.comp_apply] using
    ACris.map_galoisAction hξ hη f g k hf x

/-- The rational action commutes with the localization of Witt Frobenius. -/
theorem galoisAction_wittFrobenius (g : G) (a : BCrisPlus p ξ) :
    galoisAction hξ g
        (Localization.awayNatCastMap p (periodPDEnvelopeCompletion.wittFrobenius p (PreTilt O p) ξ)
          a) =
      Localization.awayNatCastMap p (periodPDEnvelopeCompletion.wittFrobenius p (PreTilt O p) ξ)
        (galoisAction hξ g a) := by
  rw [galoisAction_apply, galoisAction_apply, map_wittFrobenius]

/-- The Galois action on the rational crystalline plus ring, as a monoid homomorphism to its ring
endomorphisms. -/
def galoisRingEnd : G →* (BCrisPlus p ξ →+* BCrisPlus p ξ) where
  toFun g := (galoisAction hξ g : BCrisPlus p ξ →+* BCrisPlus p ξ)
  map_one' := RingHom.ext fun _ ↦ by simp
  map_mul' _ _ := RingHom.ext fun _ ↦ by simp

/-- The Galois action on the rational crystalline plus ring by ring endomorphisms. -/
@[instance_reducible]
def mulSemiringAction : MulSemiringAction G (BCrisPlus p ξ) :=
  MulSemiringAction.compHom (BCrisPlus p ξ) (galoisRingEnd (G := G) hξ)

/-- The action `mulSemiringAction` is `galoisAction`. -/
theorem smul_def (g : G) (x : BCrisPlus p ξ) :
    letI := mulSemiringAction (G := G) hξ
    g • x = galoisAction hξ g x :=
  (rfl)

end BCrisPlus

end TauCeti.Perfectoid

namespace TauCeti.Perfectoid

open scoped ACris TensorProduct

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]
  {ξ : _root_.WittVector p (PreTilt 𝓞_ℂ_[p] p)}
  (hξ : RingHom.ker (_root_.WittVector.fontaineTheta 𝓞_ℂ_[p] p) = Ideal.span {ξ})

namespace ACris

/-- The integral Tate logarithm transforms by the cyclotomic character on every
compatible system of roots of unity. -/
@[simp]
theorem galoisAction_tateLogarithm (g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
    (x : TateModule p (Additive 𝓞_ℂ_[p]ˣ)) :
    galoisAction hξ g (tateLogarithm p hξ x) =
      (cyclotomicCharacter (PadicAlgCl p) p g.toRingEquiv).val • tateLogarithm p hξ x := by
  rw [galoisAction_apply, PadicComplexInt.toRingHom_eq_galoisEquiv, map_tateLogarithm,
    ← TateModule.mapLinearMap_apply, g.tateModuleMapLinearMap_galoisEquiv, LinearMap.smul_apply,
    LinearMap.id_apply, map_smul]

end ACris

namespace BCrisPlus

/-- The plus action scales the rational Tate logarithm by the cyclotomic character. -/
@[simp]
theorem galoisAction_rationalTateLogarithm (g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
    (x : ℚ_[p] ⊗[ℤ_[p]] TateModule p (Additive 𝓞_ℂ_[p]ˣ)) :
    galoisAction hξ g (rationalTateLogarithm p hξ x) =
      (cyclotomicCharacter (PadicAlgCl p) p g.toRingEquiv).val •
        rationalTateLogarithm p hξ x := by
  rw [galoisAction_apply, PadicComplexInt.toRingHom_eq_galoisEquiv, map_rationalTateLogarithm,
    g.tateModuleMapLinearMap_galoisEquiv, LinearMap.baseChange_smul, LinearMap.baseChange_id,
    LinearMap.smul_apply, LinearMap.id_apply, LinearMap.map_smul_of_tower]

end BCrisPlus

end TauCeti.Perfectoid
