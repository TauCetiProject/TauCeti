/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.NumberTheory.Padics.Complex.Basic
public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.NumberTheory.Padics.Complex.MaximalIdeal
public import TauCeti.RingTheory.Perfectoid.ACris.TateModule
import TauCeti.RingTheory.RootsOfUnity.PadicTateTwist

/-!
# Galois actions on the crystalline plus rings of the completed algebraic closure

For a base field inside the algebraic closure of the p-adics, the action on the
integers of the completed algebraic closure induces an action on the integral and
rational crystalline plus rings. The actions are by algebra maps over the p-adic
integers and the p-adic field, respectively. The integral action is compatible with
Fontaine's augmentation and Witt Frobenius. On the whole image of the Tate logarithm both actions
are multiplication by the cyclotomic character, independently of the kernel generator.
-/

public noncomputable section

namespace TauCeti.Perfectoid

open scoped ACris TensorProduct

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]
  {ξ : _root_.WittVector p (PreTilt 𝓞_ℂ_[p] p)}

local notation "G" => (PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
local notation "O" => (𝓞_ℂ_[p])

variable (hξ : RingHom.ker (_root_.WittVector.fontaineTheta (𝓞_ℂ_[p]) p) = Ideal.span {ξ})

/-- A scalar-preserving map of endomorphisms that respects identity and composition
transports the Galois action on the untilt to the crystalline carrier. -/
private def galoisActionOfMap {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (f : (O →+* O) → (B →+* B))
    (hid : f (RingHom.id O) = RingHom.id B)
    (hcomp : ∀ g h, f (g.comp h) = (f g).comp (f h))
    (hscalar : ∀ g a, f g (algebraMap A B a) = algebraMap A B a) :
    G →* (B →ₐ[A] B) where
  toFun g := { f (PadicComplexInt.galoisEquiv g).toRingHom with commutes' := hscalar _ }
  map_one' := AlgHom.ext fun x ↦ by
    simp only [AlgHom.coe_mk, AlgHom.one_apply, PadicComplexInt.galoisEquiv_one,
      RingEquiv.toRingHom_refl', hid, RingHom.id_apply]
  map_mul' g h := AlgHom.ext fun x ↦ by
    simp only [AlgHom.coe_mk, AlgHom.mul_apply, PadicComplexInt.galoisEquiv_mul_toRingHom,
      hcomp, RingHom.comp_apply]

namespace ACris

/-- The Galois action on the completed envelope of the integers of the completed algebraic
closure, by p-adic integer algebra endomorphisms. -/
def galoisAction : G →* (ACris p ξ →ₐ[ℤ_[p]] ACris p ξ) :=
  galoisActionOfMap (map p hξ hξ) (map_id p hξ) (map_comp p hξ hξ hξ)
    (map_algebraMap_padicInt p hξ hξ)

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

/-- The integral Tate logarithm transforms by the cyclotomic character on every
compatible system of roots of unity. -/
@[simp]
theorem galoisAction_tateLogarithm (g : G) (x : TateModule p (Additive Oˣ)) :
    galoisAction hξ g (tateLogarithm p hξ x) =
      (cyclotomicCharacter (PadicAlgCl p) p g.toRingEquiv).val • tateLogarithm p hξ x := by
  rw [galoisAction_apply, map_tateLogarithm, ← map_smul]
  congr 1
  apply PadicTateTwist.ext_coe_tateModuleProj
  intro n
  simp only [TateModule.proj_map, TateModule.levelMap_apply, MonoidHom.coe_toAdditive,
    Function.comp_apply, toMul_ofMul, Units.coe_map, RingHom.coe_toMonoidHom,
    RingEquiv.toRingHom_eq_coe, PadicTateTwist.coe_tateModuleProj_smul]
  apply PadicComplexInt.galoisEquiv_apply_eq_pow_of_pow_eq_one
  rw [← PadicTateTwist.coe_proj, ← Units.val_pow_eq_pow_val,
    (PadicTateTwist.proj n x).toMul.property, Units.val_one]

end ACris

namespace BCrisPlus

/-- The Galois action on the rational crystalline plus ring, by p-adic algebra endomorphisms. -/
def galoisAction : G →* (BCrisPlus p ξ →ₐ[ℚ_[p]] BCrisPlus p ξ) :=
  galoisActionOfMap (map p hξ hξ) (map_id p hξ) (map_comp p hξ hξ hξ)
    (map_algebraMap_padic p hξ hξ)

/-- The rational plus action is the map induced by the Galois automorphism of the untilt. -/
theorem galoisAction_apply (g : G) (a : BCrisPlus p ξ) :
    galoisAction hξ g a = map p hξ hξ (PadicComplexInt.galoisEquiv g).toRingHom a := by
  rfl

@[simp]
theorem galoisAction_algebraMap (g : G) (a : ACris p ξ) :
    galoisAction hξ g (algebraMap (ACris p ξ) (BCrisPlus p ξ) a) =
      algebraMap (ACris p ξ) (BCrisPlus p ξ) (ACris.galoisAction hξ g a) :=
  map_algebraMap p hξ hξ _ a

/-- The plus action scales the rational Tate logarithm by the cyclotomic character. -/
@[simp]
theorem galoisAction_rationalTateLogarithm (g : G)
    (x : ℚ_[p] ⊗[ℤ_[p]] TateModule p (Additive Oˣ)) :
    galoisAction hξ g (rationalTateLogarithm p hξ x) =
      (cyclotomicCharacter (PadicAlgCl p) p g.toRingEquiv).val •
        rationalTateLogarithm p hξ x := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    rw [rationalTateLogarithm_tmul, map_smul, galoisAction_algebraMap,
      ACris.galoisAction_tateLogarithm, smul_comm]
    simp [Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

end BCrisPlus

end TauCeti.Perfectoid
