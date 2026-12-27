/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.Huber.ModuleTopology.BaseChange
public import TauCeti.RingTheory.Huber.LocalizationTopology.RatLoc
import TauCeti.Algebra.Algebra.IsUnit
import TauCeti.RingTheory.Huber.LocalizationTopology.Noetherian
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Completing localized modules

Let `B` be a Huber ring with a noetherian ring of definition. Suppose that the localization
of `M` at `s` is finite over the uncompleted rational localization. Completing it for the
natural module topology gives the tensor product of `ratLoc P T s hden` with `M` over `B`.
The comparison uses `PairOfDefinition.completedBaseChangeEquiv` for localization, in the
direction from completed fractions to tensors. It carries restrictions to changes of
coefficients on the ring factor.

## References

* R. Huber, *A generalization of formal schemes and rigid analytic varieties*, Math. Z. 217
  (1994), §2, Lemma 2.3(iii) and proof of Theorem 2.5, Case I, pp. 526–527.
-/

public section

open TensorProduct UniformSpace LocalizedModule

namespace TauCeti.Huber.PairOfDefinition

variable {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
  (P : PairOfDefinition B) (T : Finset B) (s : B)
  (hden : P.HasDenominatorPower T s (Localization.Away s))
  (M : Type*) [AddCommGroup M] [Module B M]
  [Module.Finite (Localization.Away s) (LocalizedModule (.powers s) M)]
  [IsNoetherianRing P.ringOfDefinition]
  [UniformSpace (LocalizedModule (.powers s) M)] [IsUniformAddGroup (LocalizedModule (.powers s) M)]
  (hM : letI := P.locTopology T s _ hden
        IsModuleTopology (Localization.Away s) (LocalizedModule (.powers s) M))

/-- Completing a localized module amounts to extending scalars to the completed rational
localization, with the natural module topology on the tensor product. -/
noncomputable def ratLocTensorHomeomorph :
    letI := moduleTopology (ratLoc P T s hden) (ratLoc P T s hden ⊗[B] M)
    Completion (LocalizedModule (.powers s) M) ≃ₜ+ ratLoc P T s hden ⊗[B] M := by
  let A := Localization.Away s
  let N := LocalizedModule (.powers s) M
  letI := P.locUniformSpace _ _ _ hden
  have := P.isUniformAddGroup_locUniformSpace _ _ _ hden
  have := P.isTopologicalRing_locUniformSpace _ _ _ hden
  have := P.continuousSMul_locUniformSpace _ _ _ hden
  have := uniformContinuousConstSMul_of_continuousConstSMul B A
  have : IsModuleTopology A N := by
    rw [P.locUniformSpace_toTopologicalSpace]
    exact hM
  have := IsModuleTopology.toContinuousSMul A N
  have := uniformContinuousConstSMul_of_continuousConstSMul A N
  let Q := P.localizationUniform _ _ _ hden
  have : IsNoetherianRing Q.ringOfDefinition := by
    rw [PairOfDefinition.localizationUniform_ringOfDefinition]
    exact P.isNoetherianRing_locSubring (Finset.finite_toSet _) _ _
  letI := moduleTopology (Completion A) (Completion A ⊗[B] M)
  letI := Q.completionModule (M := N)
  exact (Q.completedBaseChangeEquiv (LocalizedModule.isBaseChange _ M)).symm.toContinuousAddEquiv

/-- A fraction `m/u` maps to `(1/u) ⊗ m`. -/
@[simp]
theorem ratLocTensorHomeomorph_coe_mk (m : M) (u : Submonoid.powers s) :
    P.ratLocTensorHomeomorph T s hden M hM (LocalizedModule.mk m u) =
      (Localization.mk 1 u : ratLoc P T s hden) ⊗ₜ[B] m := by
  have he : LocalizedModule.mk m u = Localization.mk 1 u • mkLinearMap _ M m := by
    rw [mkLinearMap_apply, mk_smul_mk, one_smul, mul_one]
  simp only [he, ratLocTensorHomeomorph,
    ContinuousLinearEquiv.toContinuousAddEquiv_coe, completedBaseChangeEquiv_symm_coe_smul]

/-- An element with denominator one maps to its scalar extension. -/
@[simp high]
theorem ratLocTensorHomeomorph_coe_mk_one (m : M) :
    P.ratLocTensorHomeomorph T s hden M hM (LocalizedModule.mk m (1 : Submonoid.powers s)) =
      (1 : ratLoc P T s hden) ⊗ₜ[B] m := by
  let := P.locUniformSpace _ _ _ hden
  rw [ratLocTensorHomeomorph_coe_mk, Localization.mk_one_eq_algebraMap, map_one]
  exact congrArg (fun a : ratLoc P T s hden ↦ a ⊗ₜ[B] m) (Completion.coe_one (Localization.Away s))

/-- On the original localization the comparison respects the base ring action. -/
@[simp]
theorem ratLocTensorHomeomorph_coe_smul (b : B)
    (x : LocalizedModule (.powers s) M) :
    P.ratLocTensorHomeomorph T s hden M hM ↑(b • x) =
      b • P.ratLocTensorHomeomorph T s hden M hM x := by
  induction x using LocalizedModule.induction_on with
  | _ m u => rw [smul'_mk, ratLocTensorHomeomorph_coe_mk,
      ratLocTensorHomeomorph_coe_mk, tmul_smul]

/-- A restriction extending the identity on `M` becomes change of coefficients on tensors.
This applies to any algebra homomorphism between the completed localizations and any linear
map between the localized modules that preserves the original generators. -/
theorem ratLocTensorHomeomorph_coe_restriction
    (T' : Finset B) (s' : B) (hden' : P.HasDenominatorPower T' s' (Localization.Away s'))
    [Module.Finite (Localization.Away s') (LocalizedModule (.powers s') M)]
    [UniformSpace (LocalizedModule (.powers s') M)]
    [IsUniformAddGroup (LocalizedModule (.powers s') M)]
    (hM' : letI := P.locTopology T' s' _ hden'
           IsModuleTopology (Localization.Away s') (LocalizedModule (.powers s') M))
    (g : LocalizedModule (.powers s) M →ₗ[B] LocalizedModule (.powers s') M)
    (hg : ∀ m, g (LocalizedModule.mk m 1) = LocalizedModule.mk m 1)
    (ρ : ratLoc P T s hden →ₐ[B] ratLoc P T' s' hden')
    (x : LocalizedModule (.powers s) M) :
    P.ratLocTensorHomeomorph T' s' hden' M hM' (g x) =
      ρ.toLinearMap.rTensor M (P.ratLocTensorHomeomorph T s hden M hM x) := by
  induction x using LocalizedModule.induction_on with
  | _ m u =>
    have hu := (isUnit_algebraMap_ratLoc P T s hden).algebraMap_powers u
    have hu' := hu.map ρ
    rw [AlgHom.commutes] at hu'
    apply hu'.smul_left_cancel.mp
    have h : u.val • LocalizedModule.mk m u = LocalizedModule.mk m 1 := by
      rw [smul'_mk]
      exact mk_cancel u m
    -- Clear the denominator on both sides before comparing the two images of m.
    simp only [IsScalarTower.algebraMap_smul, ← map_smul (ρ.toLinearMap.rTensor M),
      ← ratLocTensorHomeomorph_coe_smul, ← map_smul g, h, hg]
    simp only [ratLocTensorHomeomorph_coe_mk_one, LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply, map_one]

end TauCeti.Huber.PairOfDefinition
