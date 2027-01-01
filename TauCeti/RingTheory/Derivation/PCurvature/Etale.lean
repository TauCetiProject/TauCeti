/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Flat

import TauCeti.RingTheory.Connection.BaseChange.Curvature
import TauCeti.RingTheory.Derivation.PCurvature.Semilinear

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

/-- All `p`-curvatures vanish before a faithfully flat formally étale pullback if and only
if they vanish after pullback, for a flat connection with finitely presented differentials. -/
theorem forall_pCurvature_baseChange_eq_zero_iff_of_formallyEtale (hc : c.IsFlat)
    [Algebra.FormallyEtale A B] [Module.FaithfullyFlat A B]
    [Module.FinitePresentation A Ω[A⁄R]] :
    (∀ D : Derivation R B B, (c.baseChange (KaehlerDifferential.D R B)
      ((KaehlerDifferential.map R R A B).liftBaseChange B)
        (fun a ↦ by simp)).pCurvature p D = 0) ↔
    ∀ D : Derivation R A A, c.pCurvature p D = 0 := by
  refine ⟨fun h D ↦ (pCurvature_baseChange_eq_zero_iff c p D
    (((Algebra.linearMap A B).compDer D).extendOfFormallyEtale B)
      (fun a ↦ by simp)).mp (h _), ?_⟩
  intro h
  have hs : Submodule.span B (Set.range fun D : Derivation R A A ↦
      ((Algebra.linearMap A B).compDer D).extendOfFormallyEtale B) = ⊤ :=
    Derivation.span_range_extendOfFormallyEtale_eq_top
  refine (hc.baseChange_of_formallyEtale (B := B)).pCurvature_eq_zero_of_span_derivation_eq_top
    p hs ?_
  rintro _ ⟨D, rfl⟩
  rw [pCurvature_baseChange_extendOfFormallyEtale, h, LinearMap.baseChange_zero]

end TauCeti.ModuleConnection
