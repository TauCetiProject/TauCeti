/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.BaseChange
public import TauCeti.RingTheory.Derivation.FormallyEtale
public import TauCeti.RingTheory.Derivation.Localization
public import TauCeti.RingTheory.Derivation.PCurvature.BaseChange
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# The `p`-curvature along étale pullback, localization and change of base ring

`TauCeti.ModuleConnection.pCurvature_baseChange` computes the `p`-curvature of a pulled back
connection along a derivation of `B` compatible with one of `A`. This file applies it to the
extensions of a derivation `D` of `A` to a formally étale `A`-algebra, to a localization, and to
`S ⊗[R] A`. If `B` is faithfully flat over `A`, the `p`-curvature of the pulled back
connection vanishes along the extended derivation exactly when the original one vanishes along `D`.

## Main results

* `TauCeti.ModuleConnection.pCurvature_baseChange_eq_zero_iff`: faithfully flat descent of the
  vanishing of the `p`-curvature along compatible derivations.
* `TauCeti.ModuleConnection.pCurvature_baseChange_extendOfFormallyEtale`,
  `TauCeti.ModuleConnection.pCurvature_baseChange_extendOfIsLocalization`,
  `TauCeti.ModuleConnection.pCurvature_baseChange_tensorProduct`: the three cases.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, §5.
  <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
-/

public section

open TensorProduct
open scoped KaehlerDifferential

namespace TauCeti.ModuleConnection

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  (c : ModuleConnection (KaehlerDifferential.D R A) M) (p : ℕ) [ExpChar A p]

/-- If `B` is faithfully flat over `A`, the `p`-curvature of the pullback to `B` vanishes along
`D_B` if and only if the `p`-curvature vanishes along a compatible derivation `D_A` of `A`. -/
theorem pCurvature_baseChange_eq_zero_iff {S B : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Algebra R S] [Algebra R B] [Algebra A B] [IsScalarTower R S B] [IsScalarTower R A B]
    [Module.FaithfullyFlat A B] [ExpChar B p] (D_A : Derivation R A A) (D_B : Derivation S B B)
    (hD : ∀ a : A, D_B (algebraMap A B a) = algebraMap A B (D_A a)) :
    (c.baseChange (KaehlerDifferential.D S B)
      ((KaehlerDifferential.map R S A B).liftBaseChange B)
      (fun a ↦ by simp)).pCurvature p D_B = 0 ↔ c.pCurvature p D_A = 0 := by
  rw [pCurvature_baseChange c p D_A D_B hD]
  refine ⟨fun h ↦ LinearMap.ext fun m ↦ ?_, fun h ↦ by rw [h, LinearMap.baseChange_zero]⟩
  exact Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := B) M
    (by simpa using LinearMap.congr_fun h ((1 : B) ⊗ₜ[A] m))

section Tower

variable (B : Type*) [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B] [ExpChar B p]

/-- Pullback along a formally étale `A → B` commutes with the `p`-curvature, along the unique
extension of a derivation of `A` to `B`. -/
theorem pCurvature_baseChange_extendOfFormallyEtale [Algebra.FormallyEtale A B]
    (D : Derivation R A A) :
    (c.baseChange (KaehlerDifferential.D R B)
      ((KaehlerDifferential.map R R A B).liftBaseChange B) (fun a ↦ by simp)).pCurvature p
        (((Algebra.linearMap A B).compDer D).extendOfFormallyEtale B) =
      (c.pCurvature p D).baseChange B :=
  pCurvature_baseChange c p D _ fun a ↦ by simp

/-- Localization commutes with the `p`-curvature, along the extension of a derivation of `A` to
the localization. -/
theorem pCurvature_baseChange_extendOfIsLocalization (S : Submonoid A) [IsLocalization S B]
    (D : Derivation R A A) :
    (c.baseChange (KaehlerDifferential.D R B)
      ((KaehlerDifferential.map R R A B).liftBaseChange B) (fun a ↦ by simp)).pCurvature p
        (((Algebra.linearMap A B).compDer D).extendOfIsLocalization S) =
      (c.pCurvature p D).baseChange B :=
  pCurvature_baseChange c p D _ fun a ↦ by simp

end Tower

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Change of the base ring along `R → S` commutes with the `p`-curvature, along the scalar
extension of a derivation of `A` to `S ⊗[R] A`. -/
theorem pCurvature_baseChange_tensorProduct (S : Type*) [CommRing S] [Algebra R S]
    [ExpChar (S ⊗[R] A) p] (D : Derivation R A A) :
    (c.baseChange (KaehlerDifferential.D S (S ⊗[R] A))
      ((KaehlerDifferential.map R S A (S ⊗[R] A)).liftBaseChange (S ⊗[R] A))
      (fun a ↦ by simp)).pCurvature p (D.baseChange S) =
      (c.pCurvature p D).baseChange (S ⊗[R] A) :=
  pCurvature_baseChange c p D _ fun a ↦ by
    simp [Algebra.TensorProduct.right_algebraMap_apply]

end TauCeti.ModuleConnection
