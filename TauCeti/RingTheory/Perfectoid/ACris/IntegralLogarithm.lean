/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.Perfectoid.ACris.TateModule
public import TauCeti.RingTheory.DividedPowers.Padic.IdealEnvelope.Functoriality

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

/-- The integral series converges for every prime, including two. -/
theorem hasSum_logTeichmuller (x : Additive (tateSubgroup O p)) :
    HasSum (fun n : ℕ ↦ (n.factorial : D) * ((-1 : D) ^ n *
      (γ).dpow (n + 1) (algebraMap W D (mu p x.toMul.val.val)))) (logTeichmuller p x) := by
  refine ((γ).hasSum_logOneAdd (RingHom.id D) (isAdic p kerθ)
    (Fact.out : p.Prime).ne_zero (muPD p x)).congr_fun fun n ↦ ?_
  simp only [RingHom.id_apply, muPD, mul_assoc, mul_left_comm]

/-- The logarithm takes products of tilt units with untilt one to sums. -/
theorem logTeichmuller_add (x y : Additive (tateSubgroup O p)) :
    logTeichmuller p (x + y) = logTeichmuller p x + logTeichmuller p y := by
  unfold logTeichmuller
  rw [← (γ).logOneAdd_add_add_mul (RingHom.id D) (isAdic p kerθ) (Fact.out : p.Prime).ne_zero]
  congr 1
  apply Subtype.ext
  simp only [muPD, toMul_add, Subgroup.coe_mul, Units.val_mul, Submodule.coe_add,
    Submodule.coe_smul, smul_eq_mul, mu_eq, map_sub, map_one, map_mul]
  ring

variable {ξ : _root_.WittVector p (PreTilt O p)}

/-- In any principal presentation the intrinsic series gives the usual logarithm. -/
@[simp]
theorem presentation_logTeichmuller (hξ : kerθ = span {ξ})
    (x : Additive (tateSubgroup O p)) :
    presentation p hξ (logTeichmuller p x) =
      Perfectoid.logTeichmuller p hξ x.toMul.val.val (mem_tateSubgroup.mp x.toMul.property) := by
  have hx := mem_tateSubgroup.mp x.toMul.property
  have hm : algebraMap W D (mu p x.toMul.val.val) ∈ pdIdeal p kerθ := (muPD p x).property
  have h := (hasSum_logTeichmuller p x).map (presentation p hξ : D →+* ACris p ξ)
    (continuous_presentation p hξ)
  rw [logTeichmuller_eq_logOneAdd]
  refine HasSum.unique h ?_
  have hs := periodPDEnvelopeCompletion.hasSum_logOneAdd p W ξ (teichmullerSubOnePD p hξ _ hx)
  refine hs.congr_fun fun n ↦ ?_
  dsimp only [Function.comp_apply]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
  rw [(isDPMorphism_presentation p hξ).map_dpow hm, RingHom.coe_coe, AlgEquiv.commutes]
  rw [← periodPDEnvelopeCompletion.dividedPowers_dpow_algebraMap_of_mem p W ξ
    (teichmullerSubOnePD p hξ _ hx).property, coe_teichmullerSubOnePD,
    ← IsScalarTower.algebraMap_apply W (periodPDEnvelope p W ξ) (ACris p ξ)]
  ac_rfl

-- Additivity suffices because the target is separated and scalars are integers modulo p^k.
private theorem map_smul_of_isHausdorff {M R : Type*} [AddCommGroup M] [Module ℤ_[p] M]
    [CommRing R] [Algebra ℤ_[p] R] [IsHausdorff (span {(p : R)}) R]
    (f : M →+ R) (c : ℤ_[p]) (x : M) : f (c • x) = c • f x := by
  apply (IsHausdorff.eq_iff_smodEq (I := span {(p : R)})).mpr
  intro k
  obtain ⟨b, hb⟩ := mem_span_singleton.mp (PadicInt.appr_spec k c)
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    show c = (c.appr k : ℤ_[p]) + (p : ℤ_[p]) ^ k * b from (sub_eq_iff_eq_add'.mp hb)]
  simp only [add_smul, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_add,
    map_nsmul, add_sub_add_left_eq_sub]
  rw [← smul_sub, nsmul_eq_mul, Nat.cast_pow]
  exact mul_mem_right _ _ (mem_span_singleton_self _)

variable (O) in
/-- The integral Tate logarithm in the completed envelope of Fontaine's kernel. -/
def tateLogarithm : T →ₗ[ℤ_[p]] D :=
  let f : T →+ D := (AddMonoidHom.mk' (logTeichmuller (O := O) p)
    (logTeichmuller_add p)).comp (tateModuleEquiv O p).symm.toAddMonoidHom
  { f with map_smul' := map_smul_of_isHausdorff p f }

/-- The Tate logarithm is the series for the corresponding tilt unit. -/
theorem tateLogarithm_apply (x : T) :
    tateLogarithm p O x = logTeichmuller p ((tateModuleEquiv O p).symm x) := (rfl)

/-- Evaluation on the compatible system of roots associated to a tilt unit. -/
@[simp]
theorem tateLogarithm_tateModuleEquiv
    (x : Additive (tateSubgroup O p)) :
    tateLogarithm p O (tateModuleEquiv O p x) = logTeichmuller p x := by
  rw [tateLogarithm_apply, AddEquiv.symm_apply_apply]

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
    have hp := hε.isPrimitiveRoot_untilt_frobeniusEquiv_symm
    have hx : xi p ε ∈ kerθ := RingHom.mem_ker.mpr (ε.fontaineTheta_xi_eq_zero hp)
    have hker := ker_fontaineTheta_eq_span_of_isDistinguished h hx
      (ε.isDistinguished_xi hp.pow_eq_one)
    intro x y hxy
    apply Perfectoid.tateLogarithm_injective p hker hε hker
    rw [← presentation_tateLogarithm p hker, ← presentation_tateLogarithm p hker, hxy]
  · -- Without a primitive system every successive root still has untilt one.
    have hu (x : Additive (tateSubgroup O p)) (n : ℕ) :
        (((frobeniusEquiv (PreTilt O p) p).symm^[n]) x.toMul.val.val).untilt = 1 := by
      induction n with
      | zero => exact mem_tateSubgroup.mp x.toMul.property
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact of_not_not fun hn ↦ he ⟨_, ih, hn⟩
    intro x y _
    apply (tateModuleEquiv O p).symm.injective
    exact Additive.toMul.injective <| Subtype.ext <| Units.ext <|
      PreTilt.ext_untilt_iterate fun n ↦ (hu _ n).trans (hu _ n).symm

local notation "φ" => _root_.WittVector.frobenius (p := p) (R := PreTilt O p)
local notation "hφ" => _root_.WittVector.isFrobeniusLift_frobenius p (PreTilt O p)

/-- Witt Frobenius sends the logarithm of a system of roots to that of its
termwise `p`-th power, even without assuming the kernel is principal. -/
@[simp]
theorem frobeniusLift_logTeichmuller (x : Additive (tateSubgroup O p)) :
    frobeniusLift p kerθ φ hφ (logTeichmuller p x) = logTeichmuller p (p • x) := by
  have hm : algebraMap W D (mu p x.toMul.val.val) ∈ pdIdeal p kerθ := (muPD p x).property
  refine ((hasSum_logTeichmuller p x).map _ (continuous_frobeniusLift p kerθ φ hφ)).unique ?_
  refine (hasSum_logTeichmuller p (p • x)).congr_fun fun n ↦ ?_
  simp only [Function.comp_apply, map_mul, map_pow, map_natCast, map_neg, map_one,
    (isDPMorphism_frobeniusLift p kerθ φ hφ).map_dpow hm, frobeniusLift_algebraMap]
  simp [mu_eq]

/-- Frobenius acts by multiplication by `p` on the entire integral Tate image. -/
@[simp]
theorem frobeniusLift_tateLogarithm (x : T) :
    frobeniusLift p kerθ φ hφ (tateLogarithm p O x) = p * tateLogarithm p O x := by
  obtain ⟨y, rfl⟩ := (tateModuleEquiv O p).surjective x
  rw [tateLogarithm_tateModuleEquiv, frobeniusLift_logTeichmuller,
    ← tateLogarithm_tateModuleEquiv p, map_nsmul, map_nsmul, nsmul_eq_mul,
    tateLogarithm_tateModuleEquiv]

end TauCeti.periodPDEnvelopeOfIdeal.Completion
