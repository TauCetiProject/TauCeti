/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.Perfectoid.ACris.Ideal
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

namespace TauCeti.periodPDEnvelopeOfIdeal.Completion

open Ideal _root_.WittVector TauCeti.Perfectoid TauCeti.PreTilt
open scoped TauCeti.Perfectoid.ACris

variable (p : ℕ) [Fact p.Prime] {O : Type*} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]

local notation "W" => _root_.WittVector p (PreTilt O p)
local notation "kerθ" => RingHom.ker (fontaineTheta O p)
local notation "D" => Completion p kerθ
local notation "T" => TateModule p (Additive Oˣ)
local notation "γ" => dividedPowers p kerθ

private def muPD (x : Additive (tateSubgroup O p)) : pdIdeal p kerθ :=
  ⟨algebraMap W D (mu p x.toMul.val.val), algebraMap_mem_pdIdeal p kerθ
    (RingHom.mem_ker.mpr (x.toMul.val.val.fontaineTheta_mu_eq_zero
      (mem_tateSubgroup.mp x.toMul.property)))⟩

/-- The divided-power series for the logarithm of a Teichmüller lift with untilt one. -/
def logTeichmuller (x : Additive (tateSubgroup O p)) : D :=
  (γ).logOneAdd (RingHom.id D) (muPD p x)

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

/-- The logarithm takes products of tilt units with untilt one to sums. -/
@[simp]
theorem logTeichmuller_add (x y : Additive (tateSubgroup O p)) :
    logTeichmuller p (x + y) = logTeichmuller p x + logTeichmuller p y := by
  unfold logTeichmuller
  rw [← (γ).logOneAdd_add_add_mul (RingHom.id D) (isAdic p kerθ) (Fact.out : p.Prime).ne_zero
    (Ideal.mem_span_singleton_self _)]
  congr 1
  apply Subtype.ext
  simp only [muPD, toMul_add, Subgroup.coe_mul, Units.val_mul, Submodule.coe_add,
    Submodule.coe_smul, smul_eq_mul, mu_eq, map_sub, map_one, map_mul]
  ring

/-- The tilt unit one has logarithm zero. -/
@[simp]
theorem logTeichmuller_zero : logTeichmuller p (0 : Additive (tateSubgroup O p)) = 0 :=
  map_zero (AddMonoidHom.mk' (logTeichmuller (O := O) p) (logTeichmuller_add p))

/-- The logarithm takes natural multiples of a Tate system to multiples of its logarithm. -/
@[simp]
theorem logTeichmuller_nsmul (n : ℕ) (x : Additive (tateSubgroup O p)) :
    logTeichmuller p (n • x) = n • logTeichmuller p x :=
  map_nsmul (AddMonoidHom.mk' (logTeichmuller p) (logTeichmuller_add p)) n x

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
    (RingHom.id (ACris p ξ)) (isDPMorphism_presentation p hξ)
    (presentation p hξ : D →+* ACris p ξ) (continuous_presentation p hξ) rfl (muPD p x)).trans ?_
  refine Eq.trans ?_ (DividedPowers.map_logOneAdd _ _
    (periodPDEnvelopeCompletion.isAdic p W ξ) (Fact.out : p.Prime).ne_zero
    (Ideal.mem_span_singleton_self _)
    (RingHom.id (ACris p ξ)) (periodPDEnvelopeCompletion.isDPMorphism_algebraMap_completion p W ξ)
    (RingHom.id _) continuous_id rfl
    (teichmullerSubOnePD p hξ _ (mem_tateSubgroup.mp x.toMul.property))).symm
  congr 1
  apply Subtype.ext
  simp only [muPD, RingHom.coe_coe, AlgEquiv.commutes, coe_teichmullerSubOnePD,
    ← IsScalarTower.algebraMap_apply W (periodPDEnvelope p W ξ) (ACris p ξ)]

variable (O) in
/-- The integral Tate logarithm in the completed envelope of Fontaine's kernel. -/
def tateLogarithm : T →ₗ[ℤ_[p]] D :=
  let f : T →+ D := (AddMonoidHom.mk' (logTeichmuller (O := O) p)
    (logTeichmuller_add p)).comp (tateModuleEquiv O p).symm.toAddMonoidHom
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

local notation "Wmap" => _root_.WittVector.map (PreTilt.map p f)
local notation "hmap" => ker_fontaineTheta_le_comap (p := p) f

/-- The Teichmüller logarithm commutes with maps of untilts. -/
@[simp]
theorem mapUntilt_logTeichmuller (x : Additive (tateSubgroup O p)) :
    ACris.Ideal.mapUntilt p f (logTeichmuller p x) =
      logTeichmuller p (.ofMul ((PreTilt.map p f x.toMul.val.val).toTateSubgroup
        (by rw [PreTilt.untilt_natural, mem_tateSubgroup.mp x.toMul.property, map_one]))) := by
  rw [ACris.Ideal.mapUntilt_def]
  unfold logTeichmuller
  rw [(γ).map_logOneAdd (RingHom.id D) (isAdic p kerθ) (Fact.out : p.Prime).ne_zero
    (Ideal.mem_span_singleton_self _) (RingHom.id _) (isDPMorphism_map p Wmap hmap) _
    (continuous_map p Wmap hmap) rfl]
  congr 1
  apply Subtype.ext
  simp only [muPD, map_algebraMap, toMul_ofMul, _root_.PreTilt.coe_toTateSubgroup,
    mu_eq, map_sub, map_one, map_teichmuller]

/-- The integral Tate logarithm is natural for maps of untilts, including Galois actions. -/
@[simp]
theorem mapUntilt_tateLogarithm (x : T) :
    ACris.Ideal.mapUntilt p f (tateLogarithm p O x) =
      tateLogarithm p R (TateModule.map (Units.map f.toMonoidHom).toAdditive x) := by
  obtain ⟨y, rfl⟩ := (tateModuleEquiv O p).surjective x
  rw [f.map_tateModuleEquiv, tateLogarithm_tateModuleEquiv, tateLogarithm_tateModuleEquiv,
    mapUntilt_logTeichmuller]

/-- The action on the integral Tate logarithm is induced by the action on Tate systems. -/
@[simp low]
theorem galoisAction_tateLogarithm {G : Type*} [Monoid G] [MulSemiringAction G O]
    (g : G) (x : T) :
    ACris.Ideal.galoisAction p O g (tateLogarithm p O x) =
      tateLogarithm p O (TateModule.map
        (Units.map (_root_.MulSemiringAction.toRingHom G O g).toMonoidHom).toAdditive x) := by
  rw [ACris.Ideal.galoisAction_apply, mapUntilt_tateLogarithm]

/-- On the integers of ℂₚ the integral Tate logarithm transforms by the cyclotomic character. -/
@[simp]
theorem galoisAction_tateLogarithm_eq_cyclotomicCharacter_smul
    {K : Type*} [Field K] [Algebra ℚ_[p] K] [Algebra K (PadicAlgCl p)]
    [IsScalarTower ℚ_[p] K (PadicAlgCl p)] (g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
    (x : TateModule p (Additive 𝓞_ℂ_[p]ˣ)) :
    ACris.Ideal.galoisAction p 𝓞_ℂ_[p] g (tateLogarithm p 𝓞_ℂ_[p] x) =
      (cyclotomicCharacter (PadicAlgCl p) p g.toRingEquiv).val • tateLogarithm p 𝓞_ℂ_[p] x := by
  rw [galoisAction_tateLogarithm, PadicComplexInt.toRingHom_eq_galoisEquiv,
    ← TateModule.mapLinearMap_apply, g.tateModuleMapLinearMap_galoisEquiv, LinearMap.smul_apply,
    LinearMap.id_apply, map_smul]

/-- Every generator identifies the integral Tate map with the principal one. -/
@[simp]
theorem presentation_tateLogarithm (hξ : kerθ = span {ξ}) (x : T) :
    presentation p hξ (tateLogarithm p O x) = Perfectoid.tateLogarithm p hξ x := by
  obtain ⟨y, rfl⟩ := (tateModuleEquiv O p).surjective x
  rw [tateLogarithm_tateModuleEquiv, presentation_logTeichmuller,
    Perfectoid.tateLogarithm_tateModuleEquiv]

/-- Over a domain with principal Fontaine kernel the integral Tate logarithm is injective. -/
theorem tateLogarithm_injective [IsDomain O] (h : (kerθ).IsPrincipal) :
    Function.Injective (tateLogarithm p O) := by
  by_cases he : ∃ ε : PreTilt O p, PreTilt.IsPrimitiveRootSystem ε
  · obtain ⟨ε, hε⟩ := he
    obtain ⟨g, hg⟩ := h.principal
    rw [submodule_span_eq] at hg
    have hker := hε.ker_fontaineTheta_eq_span_xi_of_ker_eq_span hg
    intro x y hxy
    apply Perfectoid.tateLogarithm_injective p hker hε hker
    rw [← presentation_tateLogarithm p hker, ← presentation_tateLogarithm p hker, hxy]
  · have := subsingleton_tateModule_of_not_exists_isPrimitiveRootSystem he
    exact fun _ _ _ ↦ Subsingleton.elim _ _

local notation "φ" => _root_.WittVector.frobenius (p := p) (R := PreTilt O p)
local notation "hφ" => _root_.WittVector.isFrobeniusLift_frobenius p (PreTilt O p)

/-- Witt Frobenius sends the logarithm of a system of roots to that of its
termwise `p`-th power, even without assuming the kernel is principal. -/
@[simp]
theorem frobeniusLift_logTeichmuller (x : Additive (tateSubgroup O p)) :
    frobeniusLift p kerθ φ hφ (logTeichmuller p x) = logTeichmuller p (p • x) := by
  unfold logTeichmuller
  rw [(γ).map_logOneAdd (RingHom.id D) (isAdic p kerθ) (Fact.out : p.Prime).ne_zero
    (Ideal.mem_span_singleton_self _)
    (RingHom.id D) (isDPMorphism_frobeniusLift p kerθ φ hφ) _
    (continuous_frobeniusLift p kerθ φ hφ) rfl]
  congr 1
  apply Subtype.ext
  simp [muPD, frobeniusLift_algebraMap, mu_eq]

/-- Frobenius acts by multiplication by `p` on the entire integral Tate image. -/
@[simp]
theorem frobeniusLift_tateLogarithm (x : T) :
    frobeniusLift p kerθ φ hφ (tateLogarithm p O x) = p * tateLogarithm p O x := by
  obtain ⟨y, rfl⟩ := (tateModuleEquiv O p).surjective x
  rw [tateLogarithm_tateModuleEquiv, frobeniusLift_logTeichmuller,
    logTeichmuller_nsmul, nsmul_eq_mul]

end TauCeti.periodPDEnvelopeOfIdeal.Completion
