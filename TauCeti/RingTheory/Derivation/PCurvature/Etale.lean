/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.FormallyEtale
public import TauCeti.RingTheory.Derivation.PCurvature.BaseChange

/-!
# The `p`-curvature along étale pullback and localization

`TauCeti.ModuleConnection.pCurvature_baseChange` computes the `p`-curvature of a pulled back
connection along a derivation of `B` compatible with one of `A`. This file applies it to the
extensions of a derivation `D` of `A` to a formally étale `A`-algebra and to a localization.

## Main results

* `TauCeti.ModuleConnection.pCurvature_baseChange_extendOfFormallyEtale`: the formally étale case.
* `TauCeti.ModuleConnection.pCurvature_baseChange_extendOfIsLocalization`: the localization case.
* `TauCeti.ModuleConnection.pCurvature_baseChange_extendOfFormallyEtale_eq_zero_iff_of_injective`,
  `TauCeti.ModuleConnection.pCurvature_baseChange_extendOfFormallyEtale_eq_zero_iff`: descent of
  vanishing of `p`-curvature along formally étale maps.
* `TauCeti.ModuleConnection.pCurvature_baseChange_extendOfIsLocalization_eq_zero_iff_of_injective`:
  descent of vanishing of `p`-curvature along localizations.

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
  (B : Type*) [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B] [ExpChar B p]

/-- Pullback along a formally étale `A → B` commutes with the `p`-curvature, along the unique
extension of a derivation of `A` to `B`. -/
@[simp]
theorem pCurvature_baseChange_extendOfFormallyEtale [Algebra.FormallyEtale A B]
    (D : Derivation R A A) :
    (c.baseChange (KaehlerDifferential.D R B)
      ((KaehlerDifferential.map R R A B).liftBaseChange B) (fun a ↦ by simp)).pCurvature p
        (((Algebra.linearMap A B).compDer D).extendOfFormallyEtale B) =
      (c.pCurvature p D).baseChange B :=
  pCurvature_baseChange c p D _ fun a ↦ by simp

/-- Localization commutes with the `p`-curvature, along the extension of a derivation of `A` to
the localization. -/
@[simp]
theorem pCurvature_baseChange_extendOfIsLocalization (S : Submonoid A) [IsLocalization S B]
    (D : Derivation R A A) :
    (c.baseChange (KaehlerDifferential.D R B)
      ((KaehlerDifferential.map R R A B).liftBaseChange B) (fun a ↦ by simp)).pCurvature p
        (((Algebra.linearMap A B).compDer D).extendOfIsLocalization S) =
      (c.pCurvature p D).baseChange B :=
  pCurvature_baseChange c p D _ fun a ↦ by simp

/-- If `m ↦ 1 ⊗ₜ m` is injective on `M`, vanishing of the `p`-curvature along a formally étale
pullback `A → B` is equivalent to vanishing of the `p`-curvature on `M`. -/
theorem pCurvature_baseChange_extendOfFormallyEtale_eq_zero_iff_of_injective
    [Algebra.FormallyEtale A B] (D : Derivation R A A)
    (hinj : Function.Injective (TensorProduct.mk A B M 1)) :
    (c.baseChange (KaehlerDifferential.D R B)
      ((KaehlerDifferential.map R R A B).liftBaseChange B) (fun a ↦ by simp)).pCurvature p
        (((Algebra.linearMap A B).compDer D).extendOfFormallyEtale B) = 0 ↔
      c.pCurvature p D = 0 :=
  pCurvature_baseChange_eq_zero_iff_of_injective c p D _ (fun a ↦ by simp) hinj

/-- Along a faithfully flat formally étale algebra `A → B`, vanishing of the `p`-curvature of the
pullback is equivalent to vanishing of the `p`-curvature on `M`. -/
theorem pCurvature_baseChange_extendOfFormallyEtale_eq_zero_iff
    [Algebra.FormallyEtale A B] [Module.FaithfullyFlat A B] (D : Derivation R A A) :
    (c.baseChange (KaehlerDifferential.D R B)
      ((KaehlerDifferential.map R R A B).liftBaseChange B) (fun a ↦ by simp)).pCurvature p
        (((Algebra.linearMap A B).compDer D).extendOfFormallyEtale B) = 0 ↔
      c.pCurvature p D = 0 :=
  pCurvature_baseChange_eq_zero_iff c p D _ fun a ↦ by simp

/-- If `m ↦ 1 ⊗ₜ m` is injective on `M`, vanishing of the `p`-curvature after localization at `S`
is equivalent to vanishing of the `p`-curvature on `M`. -/
theorem pCurvature_baseChange_extendOfIsLocalization_eq_zero_iff_of_injective
    (S : Submonoid A) [IsLocalization S B] (D : Derivation R A A)
    (hinj : Function.Injective (TensorProduct.mk A B M 1)) :
    (c.baseChange (KaehlerDifferential.D R B)
      ((KaehlerDifferential.map R R A B).liftBaseChange B) (fun a ↦ by simp)).pCurvature p
        (((Algebra.linearMap A B).compDer D).extendOfIsLocalization S) = 0 ↔
      c.pCurvature p D = 0 :=
  pCurvature_baseChange_eq_zero_iff_of_injective c p D _ (fun a ↦ by simp) hinj

end TauCeti.ModuleConnection
