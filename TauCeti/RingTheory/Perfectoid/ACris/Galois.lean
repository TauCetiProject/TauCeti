/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.NumberTheory.Padics.Complex.Basic
public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.NumberTheory.Padics.Complex.MaximalIdeal
public import TauCeti.RingTheory.Perfectoid.ACris.Basic

/-!
# Galois actions on the crystalline plus rings of the completed algebraic closure

For a base field inside the algebraic closure of the p-adics, the action on the
integers of the completed algebraic closure induces an action on the integral and
rational crystalline plus rings. The actions are by algebra maps over the p-adic
integers and the p-adic field, respectively. The integral action is compatible with
Fontaine's augmentation and Witt Frobenius.
-/

public noncomputable section

namespace TauCeti.Perfectoid

open scoped ACris

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]
  {ξ : _root_.WittVector p (PreTilt 𝓞_ℂ_[p] p)}

local notation "G" => (PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
local notation "O" => (𝓞_ℂ_[p])

variable (hξ : RingHom.ker (_root_.WittVector.fontaineTheta (𝓞_ℂ_[p]) p) = Ideal.span {ξ})

namespace ACris

/-- The Galois action on the completed envelope of the integers of the completed algebraic
closure, by p-adic integer algebra endomorphisms. -/
def galoisAction : G →* (ACris p ξ →ₐ[ℤ_[p]] ACris p ξ) where
  toFun g :=
    { map p hξ hξ (PadicComplexInt.galoisEquiv g).toRingHom with
      commutes' := map_algebraMap_padicInt p hξ hξ _ }
  map_one' := by
    apply AlgHom.ext
    intro x
    have h : (PadicComplexInt.galoisEquiv (1 : G)).toRingHom = RingHom.id O := by
      rw [PadicComplexInt.galoisEquiv_one, RingEquiv.toRingHom_refl']
    simp only [AlgHom.coe_mk, AlgHom.one_apply, h, map_id, RingHom.id_apply]
  map_mul' g h := by
    apply AlgHom.ext
    intro x
    have hcomp : map p hξ hξ (PadicComplexInt.galoisEquiv (g * h)).toRingHom =
        (map p hξ hξ (PadicComplexInt.galoisEquiv g).toRingHom).comp
          (map p hξ hξ (PadicComplexInt.galoisEquiv h).toRingHom) := by
      rw [PadicComplexInt.galoisEquiv_mul_toRingHom, map_comp]
    exact DFunLike.congr_fun hcomp x

/-- The integral action is induced by the Galois automorphism of the untilt. -/
theorem galoisAction_apply (g : G) (a : ACris p ξ) :
    galoisAction hξ g a = map p hξ hξ (PadicComplexInt.galoisEquiv g).toRingHom a := by
  rfl

@[simp]
theorem galoisAction_algebraMap (g : G)
    (w : _root_.WittVector p (PreTilt O p)) :
    galoisAction hξ g (algebraMap (_root_.WittVector p (PreTilt O p)) (ACris p ξ) w) =
      algebraMap (_root_.WittVector p (PreTilt O p)) (ACris p ξ)
        (_root_.WittVector.map (PreTilt.map p (PadicComplexInt.galoisEquiv g).toRingHom) w) :=
  map_algebraMap p hξ hξ _ w

/-- Fontaine's augmentation is equivariant for the action on the completed envelope. -/
@[simp]
theorem theta_galoisAction (hp : IsRegular (p : O)) (g : G) (a : ACris p ξ) :
    theta p hξ hp (galoisAction hξ g a) =
      PadicComplexInt.galoisEquiv g (theta p hξ hp a) :=
  theta_map p hξ hξ hp hp _ a

/-- The integral Galois action commutes with the completed Witt Frobenius. -/
theorem galoisAction_wittFrobenius (g : G) (a : ACris p ξ) :
    galoisAction hξ g (periodPDEnvelopeCompletion.wittFrobenius p (PreTilt O p) ξ a) =
      periodPDEnvelopeCompletion.wittFrobenius p (PreTilt O p) ξ (galoisAction hξ g a) :=
  map_wittFrobenius p hξ hξ _ a

/-- Each Galois automorphism acts continuously on the p-adic completion. -/
theorem continuous_galoisAction (g : G) :
    Continuous (galoisAction hξ g) :=
  continuous_map p hξ hξ _

end ACris

namespace BCrisPlus

/-- The Galois action on the rational crystalline plus ring, by p-adic algebra endomorphisms. -/
def galoisAction :
    G →* (BCrisPlus p ξ →ₐ[ℚ_[p]] BCrisPlus p ξ) where
  toFun g :=
    { map p hξ hξ (PadicComplexInt.galoisEquiv g).toRingHom with
      commutes' := map_algebraMap_padic p hξ hξ _ }
  map_one' := by
    apply AlgHom.ext
    intro x
    have h : (PadicComplexInt.galoisEquiv (1 : G)).toRingHom = RingHom.id O := by
      rw [PadicComplexInt.galoisEquiv_one, RingEquiv.toRingHom_refl']
    simp only [AlgHom.coe_mk, AlgHom.one_apply, h, map_id, RingHom.id_apply]
  map_mul' g h := by
    apply AlgHom.ext
    intro x
    have hcomp : map p hξ hξ (PadicComplexInt.galoisEquiv (g * h)).toRingHom =
        (map p hξ hξ (PadicComplexInt.galoisEquiv g).toRingHom).comp
          (map p hξ hξ (PadicComplexInt.galoisEquiv h).toRingHom) := by
      rw [PadicComplexInt.galoisEquiv_mul_toRingHom, map_comp]
    exact DFunLike.congr_fun hcomp x

/-- The rational plus action is the map induced by the Galois automorphism of the untilt. -/
theorem galoisAction_apply (g : G) (a : BCrisPlus p ξ) :
    galoisAction hξ g a = map p hξ hξ (PadicComplexInt.galoisEquiv g).toRingHom a := by
  rfl

@[simp]
theorem galoisAction_algebraMap (g : G) (a : ACris p ξ) :
    galoisAction hξ g (algebraMap (ACris p ξ) (BCrisPlus p ξ) a) =
      algebraMap (ACris p ξ) (BCrisPlus p ξ) (ACris.galoisAction hξ g a) :=
  map_algebraMap p hξ hξ _ a

end BCrisPlus

end TauCeti.Perfectoid
