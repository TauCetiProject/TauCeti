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
sets, along the extensions of `D`. Both criteria are stated for arbitrary `IsLocalization` models
so they apply directly to stalks and section rings over basic open sets. The connection need not be
flat.

## Main results

* `TauCeti.ModuleConnection.pCurvature_eq_zero_iff_forall_isMaximal`: the criterion at the maximal
  ideals.
* `TauCeti.ModuleConnection.pCurvature_eq_zero_iff_forall_away`: the criterion on a cover by basic
  open sets.
* `TauCeti.ModuleConnection.prod_pCurvature_eq_zero_iff_forall_isMaximal`,
  `TauCeti.ModuleConnection.prod_pCurvature_eq_zero_iff_forall_away`: the corresponding criteria
  for finite products of `p`-curvatures.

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
the extension of `D` to any `IsLocalization.AtPrime` model of the local ring. -/
theorem pCurvature_eq_zero_iff_forall_isMaximal
    (Aₚ : ∀ (P : Ideal A) [P.IsMaximal], Type*)
    [∀ (P : Ideal A) [P.IsMaximal], CommRing (Aₚ P)]
    [∀ (P : Ideal A) [P.IsMaximal], Algebra A (Aₚ P)]
    [∀ (P : Ideal A) [P.IsMaximal], Algebra R (Aₚ P)]
    [∀ (P : Ideal A) [P.IsMaximal], IsScalarTower R A (Aₚ P)]
    [∀ (P : Ideal A) [P.IsMaximal], IsLocalization.AtPrime (Aₚ P) P]
    [∀ (P : Ideal A) [P.IsMaximal], ExpChar (Aₚ P) p] (D : Derivation R A A) :
    c.pCurvature p D = 0 ↔ ∀ (P : Ideal A) [P.IsMaximal],
      (c.baseChange (KaehlerDifferential.D R (Aₚ P))
        ((KaehlerDifferential.map R R A (Aₚ P)).liftBaseChange _)
        (fun a ↦ by simp)).pCurvature p
          (((Algebra.linearMap A (Aₚ P)).compDer D).extendOfIsLocalization P.primeCompl) = 0 := by
  have h (P : Ideal A) [P.IsMaximal] := pCurvature_baseChange c p D
    (((Algebra.linearMap A (Aₚ P)).compDer D).extendOfIsLocalization
      P.primeCompl) fun a ↦ by simp
  simp only [h]
  refine ⟨fun h0 P _ ↦ by rw [h0, LinearMap.baseChange_zero], fun h0 ↦ LinearMap.ext fun m ↦ ?_⟩
  exact Module.eq_of_localization_maximal _
    (fun P _ ↦ TensorProduct.mk A (Aₚ P) M 1) _ _ fun P _ ↦ by
      simpa using LinearMap.congr_fun (h0 P) (1 ⊗ₜ m)

/-- If the elements of `s` generate the unit ideal of `A`, the `p`-curvature along `D` vanishes if
and only if it vanishes over any `IsLocalization.Away f` model for all `f ∈ s`, along the extension
of `D`. -/
theorem pCurvature_eq_zero_iff_forall_away {s : Set A} (hs : Ideal.span s = ⊤)
    (B : s → Type*) [∀ f, CommRing (B f)] [∀ f, Algebra A (B f)] [∀ f, Algebra R (B f)]
    [∀ f, IsScalarTower R A (B f)] [∀ f : s, IsLocalization.Away f.val (B f)]
    [∀ f, ExpChar (B f) p] (D : Derivation R A A) :
    c.pCurvature p D = 0 ↔ ∀ f : s,
      (c.baseChange (KaehlerDifferential.D R (B f))
        ((KaehlerDifferential.map R R A (B f)).liftBaseChange _)
        (fun a ↦ by simp)).pCurvature p
          (((Algebra.linearMap A (B f)).compDer D).extendOfIsLocalization
            (.powers f.val)) = 0 := by
  have h (f : s) := pCurvature_baseChange c p D
    (((Algebra.linearMap A (B f)).compDer D).extendOfIsLocalization
      (.powers f.val)) fun a ↦ by simp
  simp only [h]
  refine ⟨fun h0 f ↦ by rw [h0, LinearMap.baseChange_zero], fun h0 ↦ LinearMap.ext fun m ↦ ?_⟩
  exact Module.eq_of_isLocalized_span s hs _
    (fun f ↦ TensorProduct.mk A (B f) M 1) _ _ fun f ↦ by
      simpa using LinearMap.congr_fun (h0 f) (1 ⊗ₜ m)

private theorem prod_baseChange_eq (B : Type*) [CommRing B] [Algebra A B] [Algebra R B]
    [IsScalarTower R A B] [ExpChar B p] (S : Submonoid A) [IsLocalization S B]
    (L : List (Derivation R A A)) :
    (L.map fun D ↦ (c.baseChange (KaehlerDifferential.D R B)
      ((KaehlerDifferential.map R R A B).liftBaseChange _)
      (fun a ↦ by simp)).pCurvature p
        (((Algebra.linearMap A B).compDer D).extendOfIsLocalization S)).prod =
      ((L.map (c.pCurvature p)).prod).baseChange B := by
  induction L with
  | nil => simp
  | cons D Ds ih =>
    simp only [List.map_cons, List.prod_cons, ih,
      pCurvature_baseChange c p D
        (((Algebra.linearMap A B).compDer D).extendOfIsLocalization S) (fun a ↦ by simp),
      Module.End.mul_eq_comp, LinearMap.baseChange_comp]

/-- A finite product of `p`-curvatures vanishes iff it vanishes at every maximal ideal, along the
extensions of the derivations to any `IsLocalization.AtPrime` model of the local ring. -/
theorem prod_pCurvature_eq_zero_iff_forall_isMaximal
    (Aₚ : ∀ (P : Ideal A) [P.IsMaximal], Type*)
    [∀ (P : Ideal A) [P.IsMaximal], CommRing (Aₚ P)]
    [∀ (P : Ideal A) [P.IsMaximal], Algebra A (Aₚ P)]
    [∀ (P : Ideal A) [P.IsMaximal], Algebra R (Aₚ P)]
    [∀ (P : Ideal A) [P.IsMaximal], IsScalarTower R A (Aₚ P)]
    [∀ (P : Ideal A) [P.IsMaximal], IsLocalization.AtPrime (Aₚ P) P]
    [∀ (P : Ideal A) [P.IsMaximal], ExpChar (Aₚ P) p] (L : List (Derivation R A A)) :
    (L.map (c.pCurvature p)).prod = 0 ↔ ∀ (P : Ideal A) [P.IsMaximal],
      (L.map fun D ↦ (c.baseChange (KaehlerDifferential.D R (Aₚ P))
        ((KaehlerDifferential.map R R A (Aₚ P)).liftBaseChange _)
        (fun a ↦ by simp)).pCurvature p
          (((Algebra.linearMap A (Aₚ P)).compDer D).extendOfIsLocalization
            P.primeCompl)).prod = 0 := by
  simp only [prod_baseChange_eq c p]
  refine ⟨fun h0 P _ ↦ by rw [h0, LinearMap.baseChange_zero], fun h0 ↦ LinearMap.ext fun m ↦ ?_⟩
  exact Module.eq_of_localization_maximal _
    (fun P _ ↦ TensorProduct.mk A (Aₚ P) M 1) _ _ fun P _ ↦ by
      simpa using LinearMap.congr_fun (h0 P) (1 ⊗ₜ m)

/-- If `s` generates the unit ideal of `A`, a finite product of `p`-curvatures vanishes iff it
vanishes over any `IsLocalization.Away f` model for all `f ∈ s`. -/
theorem prod_pCurvature_eq_zero_iff_forall_away {s : Set A} (hs : Ideal.span s = ⊤)
    (B : s → Type*) [∀ f, CommRing (B f)] [∀ f, Algebra A (B f)] [∀ f, Algebra R (B f)]
    [∀ f, IsScalarTower R A (B f)] [∀ f : s, IsLocalization.Away f.val (B f)]
    [∀ f, ExpChar (B f) p] (L : List (Derivation R A A)) :
    (L.map (c.pCurvature p)).prod = 0 ↔ ∀ f : s,
      (L.map fun D ↦ (c.baseChange (KaehlerDifferential.D R (B f))
        ((KaehlerDifferential.map R R A (B f)).liftBaseChange _)
        (fun a ↦ by simp)).pCurvature p
          (((Algebra.linearMap A (B f)).compDer D).extendOfIsLocalization
            (.powers f.val))).prod = 0 := by
  simp only [prod_baseChange_eq c p]
  refine ⟨fun h0 f ↦ by rw [h0, LinearMap.baseChange_zero], fun h0 ↦ LinearMap.ext fun m ↦ ?_⟩
  exact Module.eq_of_isLocalized_span s hs _
    (fun f ↦ TensorProduct.mk A (B f) M 1) _ _ fun f ↦ by
      simpa using LinearMap.congr_fun (h0 f) (1 ⊗ₜ m)

end TauCeti.ModuleConnection
