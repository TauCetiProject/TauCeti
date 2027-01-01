/-
Copyright (c) 2027 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.Connection.BaseChange.Basic
public import TauCeti.RingTheory.Connection.Integrable.Basic
import TauCeti.RingTheory.Derivation.FormallyEtale

/-!
# Curvature under base change

Evaluated curvature commutes with base change for compatible derivations. In a flat
formally étale extension, extended derivations detect flatness when the differentials
are finitely presented.
-/

public section

open scoped KaehlerDifferential
open TensorProduct

namespace TauCeti.ModuleConnection

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]

section Compatible

variable {S B : Type*} [CommRing S] [CommRing B]
  [Algebra S B] [Algebra R S] [Algebra R B] [Algebra A B]
  [IsScalarTower R S B] [IsScalarTower R A B]

/-- Evaluated curvature pulls back along compatible pairs of derivations. -/
theorem evalCurvature_baseChange (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (D E : Derivation R A A) (D' E' : Derivation S B B)
    (hD : ∀ a : A, D' (algebraMap A B a) = algebraMap A B (D a))
    (hE : ∀ a : A, E' (algebraMap A B a) = algebraMap A B (E a)) :
    (c.baseChange (KaehlerDifferential.D S B)
      ((KaehlerDifferential.map R S A B).liftBaseChange B)
      (fun a ↦ by simp)).evalCurvature D' E' = (c.evalCurvature D E).baseChange B := by
  have hDE (a : A) : ⁅D', E'⁆ (algebraMap A B a) = algebraMap A B (⁅D, E⁆ a) := by
    simp only [Derivation.commutator_apply, hD, hE, map_sub]
  let c' := c.baseChange (KaehlerDifferential.D S B)
    ((KaehlerDifferential.map R S A B).liftBaseChange B) (fun a ↦ by simp)
  have he (m : M) : c'.evalCurvature D' E' ((1 : B) ⊗ₜ[A] m) =
      (c.evalCurvature D E).baseChange B ((1 : B) ⊗ₜ[A] m) := by
    dsimp only [c']
    simp only [evalCurvature_apply, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
      evalDerivation_baseChange_one_tmul c D D' hD,
      evalDerivation_baseChange_one_tmul c E E' hE,
      evalDerivation_baseChange_one_tmul c ⁅D, E⁆ ⁅D', E'⁆ hDE, LinearMap.baseChange_tmul,
      TensorProduct.tmul_sub]
  apply LinearMap.ext
  intro x
  refine TensorProduct.inductionOn x (fun b m ↦ ?_) (fun x y hx hy ↦ ?_)
  · have h : b ⊗ₜ[A] m = b • ((1 : B) ⊗ₜ[A] m) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h, map_smul, map_smul, he]
  · rw [map_add, map_add, hx, hy]

end Compatible

variable {B : Type*} [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
  {c : ModuleConnection (KaehlerDifferential.D R A) M}

/-- Pullback along a flat formally étale map preserves flatness for finitely presented
differentials. -/
theorem IsFlat.baseChange_of_formallyEtale (hc : c.IsFlat)
    [Algebra.FormallyEtale A B] [Module.Flat A B] [Module.FinitePresentation A Ω[A⁄R]] :
    (c.baseChange (KaehlerDifferential.D R B)
      ((KaehlerDifferential.map R R A B).liftBaseChange B) (fun a ↦ by simp)).IsFlat := by
  let extend (D : Derivation R A A) : Derivation R B B :=
    ((Algebra.linearMap A B).compDer D).extendOfFormallyEtale B
  have hs : Submodule.span B (Set.range extend) = ⊤ :=
    Derivation.span_range_extendOfFormallyEtale_eq_top
  refine (isFlat_iff_evalCurvature_on _ hs).2 ?_
  rintro _ ⟨D, rfl⟩ _ ⟨E, rfl⟩
  have h (F : Derivation R A A) (a : A) :
      extend F (algebraMap A B a) = algebraMap A B (F a) := by simp [extend]
  rw [evalCurvature_baseChange c D E _ _ (h D) (h E),
    isFlat_iff_forall_evalCurvature_eq_zero.mp hc D E, LinearMap.baseChange_zero]

end TauCeti.ModuleConnection
