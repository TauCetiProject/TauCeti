/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.Perfectoid.ACris.Galois
import TauCeti.Algebra.Ring.Action.End
import TauCeti.NumberTheory.Padics.Module
import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# The integral Tate logarithm without a kernel generator

The divided-power series for the logarithm of a Teichmüller lift makes sense directly
in the completed envelope of the ideal `ker θ`. It gives a
linear map on the whole Tate module. In every principal presentation this map agrees with
`TauCeti.Perfectoid.tateLogarithm`, so its image defines the integral periods
independently of both a kernel generator and a choice of roots of unity.

See J.-M. Fontaine, *Le corps des périodes p-adiques*, §§2.3.3–2.3.4.
-/

public noncomputable section

namespace TauCeti.Perfectoid.ACris

open _root_.Ideal _root_.WittVector TauCeti.PreTilt
open periodPDEnvelopeOfIdeal.Completion
open scoped TauCeti.Perfectoid.ACris

variable (p : ℕ) [Fact p.Prime] {O : Type*} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]

local notation "W" => _root_.WittVector p (PreTilt O p)
local notation "kerθ" => RingHom.ker (fontaineTheta O p)
local notation "D" => ACris p O
local notation "T" => TateModule p (Additive Oˣ)
local notation "γ" => dividedPowers p kerθ

private def muPD (x : Additive (tateSubgroup O p)) : pdIdeal p kerθ :=
  ⟨algebraMap W D (mu p x.toMul.val.val), algebraMap_mem_pdIdeal p kerθ
    (RingHom.mem_ker.mpr (x.toMul.val.val.fontaineTheta_mu_eq_zero
      (mem_tateSubgroup.mp x.toMul.property)))⟩

/-- The divided-power series for the logarithm of a Teichmüller lift with untilt one. -/
def logTeichmuller : Additive (tateSubgroup O p) →+ D :=
  AddMonoidHom.mk' (fun x ↦ (γ).logOneAdd (RingHom.id D) (muPD p x)) fun x y ↦ by
    rw [← (γ).logOneAdd_add_add_mul (RingHom.id D) (isAdic p kerθ) (Fact.out : p.Prime).ne_zero
      (Ideal.mem_span_singleton_self _)]
    congr 1
    apply Subtype.ext
    simp only [muPD, toMul_add, Subgroup.coe_mul, Units.val_mul, Submodule.coe_add,
      Submodule.coe_smul, smul_eq_mul, mu_eq, map_sub, map_one, map_mul]
    ring

/-- Express the Teichmüller logarithm as the divided-power logarithm of the lift minus one. -/
theorem logTeichmuller_eq_logOneAdd (x : Additive (tateSubgroup O p)) :
    logTeichmuller p x = (γ).logOneAdd (RingHom.id D)
      ⟨algebraMap W D (mu p x.toMul.val.val), algebraMap_mem_pdIdeal p kerθ
        (RingHom.mem_ker.mpr (x.toMul.val.val.fontaineTheta_mu_eq_zero
          (mem_tateSubgroup.mp x.toMul.property)))⟩ := (rfl)

/-- The integral series converges for every prime, including two. -/
theorem hasSum_logTeichmuller (x : Additive (tateSubgroup O p)) :
    HasSum (fun n : ℕ ↦ (n.factorial : D) * ((-1 : D) ^ n *
      (γ).dpow (n + 1) (algebraMap W D (mu p x.toMul.val.val)))) (logTeichmuller p x) := by
  refine ((γ).hasSum_logOneAdd (RingHom.id D) (isAdic p kerθ)
    (Fact.out : p.Prime).ne_zero
    (Ideal.mem_span_singleton_self _) (muPD p x)).congr_fun fun n ↦ ?_
  simp only [RingHom.id_apply, muPD, mul_assoc, mul_left_comm]

variable {ξ : _root_.WittVector p (PreTilt O p)}

/-- In any principal presentation the intrinsic series gives the usual logarithm. -/
@[simp]
theorem presentation_logTeichmuller (hξ : kerθ = span {ξ})
    (x : Additive (tateSubgroup O p)) :
    presentation p hξ (logTeichmuller p x) =
      Perfectoid.logTeichmuller p hξ x.toMul.val.val (mem_tateSubgroup.mp x.toMul.property) := by
  rw [Perfectoid.logTeichmuller_eq_logOneAdd,
    periodPDEnvelopeCompletion.logOneAdd_eq_dividedPowers_logOneAdd]
  refine ((γ).map_logOneAdd (RingHom.id D) (isAdic p kerθ) (Fact.out : p.Prime).ne_zero
    (Ideal.mem_span_singleton_self _)
    (RingHom.id (ACris.Principal p ξ)) (isDPMorphism_presentation p hξ)
    (presentation p hξ : D →+* ACris.Principal p ξ)
    (continuous_presentation p hξ) rfl (muPD p x)).trans ?_
  refine Eq.trans ?_ (DividedPowers.map_logOneAdd _ _
    (periodPDEnvelopeCompletion.isAdic p W ξ) (Fact.out : p.Prime).ne_zero
    (Ideal.mem_span_singleton_self _)
    (RingHom.id (ACris.Principal p ξ))
      (periodPDEnvelopeCompletion.isDPMorphism_algebraMap_completion p W ξ)
    (RingHom.id _) continuous_id rfl
    (teichmullerSubOnePD p hξ _ (mem_tateSubgroup.mp x.toMul.property))).symm
  congr 1
  apply Subtype.ext
  simp only [muPD, RingHom.coe_coe, AlgEquiv.commutes, coe_teichmullerSubOnePD,
    ← IsScalarTower.algebraMap_apply W (periodPDEnvelope p W ξ) (ACris.Principal p ξ)]

variable (O) in
/-- The integral Tate logarithm in the completed envelope of Fontaine's kernel. -/
def tateLogarithm : T →ₗ[ℤ_[p]] D :=
  let f := (logTeichmuller p).comp (tateModuleEquiv O p).symm.toAddMonoidHom
  have : IsHausdorff (IsLocalRing.maximalIdeal ℤ_[p]) D :=
    IsHausdorff.of_map (J := span {(p : D)})
      (PadicInt.map_maximalIdeal_eq_span_p (algebraMap ℤ_[p] D)).le
  { f with map_smul' := PadicInt.map_smul_of_isHausdorff f }

/-- The Tate logarithm is the series for the corresponding tilt unit. -/
theorem tateLogarithm_apply (x : T) :
    tateLogarithm p O x = logTeichmuller p ((tateModuleEquiv O p).symm x) := (rfl)

/-- Evaluation on the compatible system of roots associated to a tilt unit. -/
@[simp]
theorem tateLogarithm_tateModuleEquiv
    (x : Additive (tateSubgroup O p)) :
    tateLogarithm p O (tateModuleEquiv O p x) = logTeichmuller p x := by
  rw [tateLogarithm_apply, AddEquiv.symm_apply_apply]

variable {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (span {(p : R)}) R] (f : O →+* R)

/-- The Teichmüller logarithm commutes with maps of untilts. -/
@[simp]
theorem map_logTeichmuller (x : Additive (tateSubgroup O p)) :
    map p f (logTeichmuller p x) =
      logTeichmuller p (.ofMul ((PreTilt.map p f x.toMul.val.val).toTateSubgroup
        (by rw [PreTilt.untilt_natural, mem_tateSubgroup.mp x.toMul.property, map_one]))) := by
  rw [logTeichmuller_eq_logOneAdd, logTeichmuller_eq_logOneAdd,
    (γ).map_logOneAdd (RingHom.id D) (isAdic p kerθ) (Fact.out : p.Prime).ne_zero
    (Ideal.mem_span_singleton_self _) (RingHom.id _) (isDPMorphism_map p f) _
    (continuous_map p f) rfl]
  congr 1
  apply Subtype.ext
  simp only [map_algebraMap, toMul_ofMul, _root_.PreTilt.coe_toTateSubgroup,
    mu_eq, map_sub, map_one, map_teichmuller]

/-- The integral Tate logarithm is natural for maps of untilts, including Galois actions. -/
@[simp]
theorem map_tateLogarithm (x : T) :
    map p f (tateLogarithm p O x) =
      tateLogarithm p R (TateModule.map (Units.map f.toMonoidHom).toAdditive x) := by
  obtain ⟨y, rfl⟩ := (tateModuleEquiv O p).surjective x
  rw [f.map_tateModuleEquiv, tateLogarithm_tateModuleEquiv, tateLogarithm_tateModuleEquiv,
    map_logTeichmuller]

/-- The action on the integral Tate logarithm is induced by the action on Tate systems. -/
@[simp low]
theorem galoisAction_tateLogarithm {G : Type*} [Monoid G] [MulSemiringAction G O]
    (g : G) (x : T) :
    galoisAction p O g (tateLogarithm p O x) =
      tateLogarithm p O (TateModule.map
        (Units.map (_root_.MulSemiringAction.toRingHom G O g).toMonoidHom).toAdditive x) := by
  rw [galoisAction_apply, map_tateLogarithm]

/-- On a domain the group action scales the integral Tate logarithm by the
cyclotomic character. -/
@[simp]
theorem galoisAction_tateLogarithm_eq_cyclotomicCharacter_smul [IsDomain O]
    {G : Type*} [Group G] [MulSemiringAction G O] (g : G) (x : T) :
    galoisAction p O g (tateLogarithm p O x) =
      (cyclotomicCharacter O p (_root_.MulSemiringAction.toRingEquiv G O g)).val •
        tateLogarithm p O x := by
  rw [galoisAction_tateLogarithm, MulSemiringAction.toRingHom_eq_toRingEquiv,
    RingHom.toMonoidHom_eq_coe, RingEquiv.tateModuleMap_eq_smul, map_smul]

/-- On the integers of ℂₚ the integral Tate logarithm transforms by the cyclotomic character. -/
theorem galoisAction_tateLogarithm_padicComplexInt
    {K : Type*} [Field K] [Algebra ℚ_[p] K] [Algebra K (PadicAlgCl p)]
    [IsScalarTower ℚ_[p] K (PadicAlgCl p)] (g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
    (x : TateModule p (Additive 𝓞_ℂ_[p]ˣ)) :
    galoisAction p 𝓞_ℂ_[p] g (tateLogarithm p 𝓞_ℂ_[p] x) =
      (cyclotomicCharacter (PadicAlgCl p) p g.toRingEquiv).val • tateLogarithm p 𝓞_ℂ_[p] x := by
  rw [galoisAction_tateLogarithm_eq_cyclotomicCharacter_smul,
    PadicComplex.cyclotomicCharacter_integer]

/-- Every generator identifies the integral Tate map with the principal one. -/
@[simp]
theorem presentation_tateLogarithm (hξ : kerθ = span {ξ}) (x : T) :
    presentation p hξ (tateLogarithm p O x) = Perfectoid.tateLogarithm p hξ x := by
  obtain ⟨y, rfl⟩ := (tateModuleEquiv O p).surjective x
  rw [tateLogarithm_tateModuleEquiv, presentation_logTeichmuller,
    Perfectoid.tateLogarithm_tateModuleEquiv]

/-- Witt Frobenius sends the logarithm of a system of roots to that of its
termwise `p`-th power, even without assuming the kernel is principal. -/
@[simp]
theorem wittFrobenius_logTeichmuller (x : Additive (tateSubgroup O p)) :
    wittFrobenius p (logTeichmuller p x) = logTeichmuller p (p • x) := by
  rw [logTeichmuller_eq_logOneAdd, logTeichmuller_eq_logOneAdd,
    (γ).map_logOneAdd (RingHom.id D) (isAdic p kerθ) (Fact.out : p.Prime).ne_zero
    (Ideal.mem_span_singleton_self _)
    (RingHom.id D) (isDPMorphism_wittFrobenius p) _
    (continuous_wittFrobenius p) rfl]
  congr 1
  apply Subtype.ext
  simp [wittFrobenius_algebraMap, mu_eq]

/-- Frobenius acts by multiplication by `p` on the entire integral Tate image. -/
@[simp]
theorem wittFrobenius_tateLogarithm (x : T) :
    wittFrobenius p (tateLogarithm p O x) = p * tateLogarithm p O x := by
  obtain ⟨y, rfl⟩ := (tateModuleEquiv O p).surjective x
  rw [tateLogarithm_tateModuleEquiv, wittFrobenius_logTeichmuller,
    map_nsmul, nsmul_eq_mul]

end TauCeti.Perfectoid.ACris

namespace TauCeti.Perfectoid

open scoped ACris

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [IsDomain O]
  [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]
  {ξ : _root_.WittVector p (PreTilt O p)}
  (hξ : RingHom.ker (_root_.WittVector.fontaineTheta O p) = Ideal.span {ξ})
  {G : Type*} [Group G] [MulSemiringAction G O]

local notation "σ" => _root_.MulSemiringAction.toRingEquiv G O

namespace ACris.Principal

/-- The integral Tate logarithm transforms by the cyclotomic character on every
compatible system of roots of unity. -/
@[simp]
theorem galoisAction_tateLogarithm (g : G)
    (x : TateModule p (Additive Oˣ)) :
    galoisAction hξ g (Perfectoid.tateLogarithm p hξ x) =
      (cyclotomicCharacter O p (σ g)).val • Perfectoid.tateLogarithm p hξ x := by
  have h := congrArg (ACris.presentation p hξ)
    (ACris.galoisAction_tateLogarithm_eq_cyclotomicCharacter_smul p g x)
  simpa only [ACris.presentation_galoisAction, ACris.presentation_tateLogarithm,
    Algebra.smul_def, map_mul, ACris.presentation_algebraMap_padicInt] using h

end ACris.Principal

end TauCeti.Perfectoid
