/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.PCurvature.BaseChange
public import TauCeti.RingTheory.Derivation.Localization
import Mathlib.RingTheory.LocalProperties.Submodule

/-!
# Vanishing of the `p`-curvature is a local property

The `p`-curvature `ψ(D)` of a connection commutes with localization, so it vanishes if and only if
it vanishes after localization at every maximal ideal, or on a cover of `Spec A` by basic open
sets, along the extensions of `D`. The connection need not be flat.

## Main results

* `TauCeti.ModuleConnection.pCurvature_eq_zero_iff_forall_isMaximal`: the criterion at the maximal
  ideals.
* `TauCeti.ModuleConnection.pCurvature_eq_zero_iff_forall_away`: the criterion on a cover by basic
  open sets.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Section 5.
  <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
-/

public section

open TensorProduct

namespace TauCeti.ModuleConnection

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  (c : ModuleConnection (KaehlerDifferential.D R A) M) (p : ℕ) [ExpChar A p]

/-- The `p`-curvature along `D` vanishes if and only if it vanishes at every maximal ideal, along
the extension of `D` to the local ring. -/
theorem pCurvature_eq_zero_iff_forall_isMaximal
    [∀ (P : Ideal A) [P.IsMaximal], ExpChar (Localization.AtPrime P) p] (D : Derivation R A A) :
    c.pCurvature p D = 0 ↔ ∀ (P : Ideal A) [P.IsMaximal],
      (c.baseChange (KaehlerDifferential.D R (Localization.AtPrime P))
        ((KaehlerDifferential.map R R A (Localization.AtPrime P)).liftBaseChange _)
        (fun a ↦ by simp)).pCurvature p
          (((Algebra.linearMap A _).compDer D).extendOfIsLocalization P.primeCompl) = 0 := by
  have h (P : Ideal A) [P.IsMaximal] := pCurvature_baseChange c p D
    (((Algebra.linearMap A (Localization.AtPrime P)).compDer D).extendOfIsLocalization
      P.primeCompl) fun a ↦ by simp
  simp only [h]
  refine ⟨fun h0 P _ ↦ by rw [h0, LinearMap.baseChange_zero], fun h0 ↦ LinearMap.ext fun m ↦ ?_⟩
  exact Module.eq_of_localization_maximal _
    (fun P _ ↦ TensorProduct.mk A (Localization.AtPrime P) M 1) _ _ fun P _ ↦ by
      simpa using LinearMap.congr_fun (h0 P) (1 ⊗ₜ m)

/-- If the elements of `s` generate the unit ideal of `A`, the `p`-curvature along `D` vanishes if
and only if it vanishes over `A[1 / f]` for all `f ∈ s`, along the extension of `D`. -/
theorem pCurvature_eq_zero_iff_forall_away {s : Set A} (hs : Ideal.span s = ⊤)
    [∀ f : s, ExpChar (Localization.Away (f : A)) p] (D : Derivation R A A) :
    c.pCurvature p D = 0 ↔ ∀ f : s,
      (c.baseChange (KaehlerDifferential.D R (Localization.Away (f : A)))
        ((KaehlerDifferential.map R R A (Localization.Away (f : A))).liftBaseChange _)
        (fun a ↦ by simp)).pCurvature p
          (((Algebra.linearMap A _).compDer D).extendOfIsLocalization (.powers (f : A))) = 0 := by
  have h (f : s) := pCurvature_baseChange c p D
    (((Algebra.linearMap A (Localization.Away (f : A))).compDer D).extendOfIsLocalization
      (.powers (f : A))) fun a ↦ by simp
  simp only [h]
  refine ⟨fun h0 f ↦ by rw [h0, LinearMap.baseChange_zero], fun h0 ↦ LinearMap.ext fun m ↦ ?_⟩
  exact Module.eq_of_isLocalized_span s hs _
    (fun f ↦ TensorProduct.mk A (Localization.Away (f : A)) M 1) _ _ fun f ↦ by
      simpa using LinearMap.congr_fun (h0 f) (1 ⊗ₜ m)

end TauCeti.ModuleConnection
