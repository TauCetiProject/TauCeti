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
in the completed envelope of the ideal `ker θ`. For a principal kernel it gives a
linear map on the whole Tate module. In every presentation this map agrees with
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

/-- The divided-power series for the logarithm of a Teichmüller lift with untilt one. -/
def logTeichmuller (x : Additive (tateSubgroup O p)) : D :=
  ∑' n : ℕ, (n.factorial : D) * ((-1 : D) ^ n *
    (γ).dpow (n + 1) (algebraMap W D (mu p x.toMul.val.val)))

/-- The integral series converges for every prime, including two. -/
theorem hasSum_logTeichmuller (x : Additive (tateSubgroup O p)) :
    HasSum (fun n : ℕ ↦ (n.factorial : D) * ((-1 : D) ^ n *
      (γ).dpow (n + 1) (algebraMap W D (mu p x.toMul.val.val)))) (logTeichmuller p x) :=
  ((isAdic p kerθ).summable_natCast_factorial_mul (Fact.out : p.Prime).ne_zero
    (mem_span_singleton_self (p : D)) _).hasSum

variable {ξ : _root_.WittVector p (PreTilt O p)}

/-- In any principal presentation the intrinsic series gives the usual logarithm. -/
@[simp]
theorem presentation_logTeichmuller (hξ : kerθ = span {ξ})
    (x : Additive (tateSubgroup O p)) :
    presentation p hξ (logTeichmuller p x) =
      Perfectoid.logTeichmuller p hξ x.toMul.val.val (mem_tateSubgroup.mp x.toMul.property) := by
  have hx := mem_tateSubgroup.mp x.toMul.property
  have hm := algebraMap_mem_pdIdeal p kerθ
    (RingHom.mem_ker.mpr (x.toMul.val.val.fontaineTheta_mu_eq_zero hx))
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

private theorem presentation_logTeichmuller_symm (hξ : kerθ = span {ξ}) (x : T) :
    presentation p hξ (logTeichmuller p ((tateModuleEquiv O p).symm x)) =
      Perfectoid.tateLogarithm p hξ x := by
  obtain ⟨y, rfl⟩ := (tateModuleEquiv O p).surjective x
  rw [AddEquiv.symm_apply_apply, presentation_logTeichmuller, tateLogarithm_tateModuleEquiv]

/-- The integral Tate logarithm in the completed envelope of Fontaine's kernel.
Principality is used only to verify linearity. -/
def tateLogarithm (h : (kerθ).IsPrincipal) : T →ₗ[ℤ_[p]] D :=
  IsLinearMap.mk' (fun x ↦ logTeichmuller p ((tateModuleEquiv O p).symm x)) (by
    obtain ⟨⟨ξ, hξ⟩⟩ := h
    let L := ((presentation p hξ).symm.restrictScalars ℤ_[p]).toLinearMap.comp
      (Perfectoid.tateLogarithm p hξ)
    have he : (fun x ↦ logTeichmuller p ((tateModuleEquiv O p).symm x)) = L := by
      funext x
      exact (presentation p hξ).eq_symm_apply.mpr (presentation_logTeichmuller_symm p hξ x)
    rw [he]
    exact L.isLinear)

/-- The Tate logarithm is the series for the corresponding tilt unit. -/
theorem tateLogarithm_apply (h : (kerθ).IsPrincipal) (x : T) :
    tateLogarithm p h x = logTeichmuller p ((tateModuleEquiv O p).symm x) := (rfl)

/-- Evaluation on the compatible system of roots associated to a tilt unit. -/
@[simp]
theorem tateLogarithm_tateModuleEquiv (h : (kerθ).IsPrincipal)
    (x : Additive (tateSubgroup O p)) :
    tateLogarithm p h (tateModuleEquiv O p x) = logTeichmuller p x := by
  rw [tateLogarithm_apply, AddEquiv.symm_apply_apply]

/-- Every generator identifies the integral Tate map with the principal one. -/
@[simp]
theorem presentation_tateLogarithm (hξ : kerθ = span {ξ}) (x : T) :
    presentation p hξ (tateLogarithm p ⟨⟨ξ, hξ⟩⟩ x) = Perfectoid.tateLogarithm p hξ x :=
  presentation_logTeichmuller_symm p hξ x

/-- Over a domain with principal Fontaine kernel the integral Tate logarithm is injective. -/
theorem tateLogarithm_injective [IsDomain O] (h : (kerθ).IsPrincipal) :
    Function.Injective (tateLogarithm p h) := by
  by_cases he : ∃ ε : PreTilt O p, PreTilt.IsPrimitiveRootSystem ε
  · obtain ⟨ε, hε⟩ := he
    have hp := hε.isPrimitiveRoot_untilt_frobeniusEquiv_symm
    have hker : kerθ = span {xi p ε} := by
      obtain ⟨⟨g, hg⟩⟩ := h
      have hg₀ := coeff_zero_mem_jacobson_of_mem_ker_fontaineTheta
        (hg ▸ mem_span_singleton_self g : g ∈ kerθ)
      have hx : xi p ε ∈ kerθ := RingHom.mem_ker.mpr (ε.fontaineTheta_xi_eq_zero hp)
      have hd := ε.isDistinguished_xi hp.pow_eq_one
      obtain ⟨y, hy⟩ := mem_span_singleton'.mp (hg ▸ hx)
      rw [← hy] at hd ⊢
      rw [hg, span_singleton_mul_left_unit
        ((isDistinguished_mul_iff_of_coeff_zero_mem_jacobson hg₀ y).mp hd).1]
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
  have hm := algebraMap_mem_pdIdeal p kerθ (RingHom.mem_ker.mpr
    (x.toMul.val.val.fontaineTheta_mu_eq_zero (mem_tateSubgroup.mp x.toMul.property)))
  refine ((hasSum_logTeichmuller p x).map _ (continuous_frobeniusLift p kerθ φ hφ)).unique ?_
  refine (hasSum_logTeichmuller p (p • x)).congr_fun fun n ↦ ?_
  simp only [Function.comp_apply, map_mul, map_pow, map_natCast, map_neg, map_one,
    (isDPMorphism_frobeniusLift p kerθ φ hφ).map_dpow hm, frobeniusLift_algebraMap]
  simp [mu_eq]

/-- Frobenius acts by multiplication by `p` on the entire integral Tate image. -/
@[simp↓]
theorem frobeniusLift_tateLogarithm (h : (kerθ).IsPrincipal) (x : T) :
    frobeniusLift p kerθ φ hφ (tateLogarithm p h x) = p * tateLogarithm p h x := by
  obtain ⟨y, rfl⟩ := (tateModuleEquiv O p).surjective x
  rw [tateLogarithm_tateModuleEquiv, frobeniusLift_logTeichmuller,
    ← tateLogarithm_tateModuleEquiv p h, map_nsmul, map_nsmul, nsmul_eq_mul,
    tateLogarithm_tateModuleEquiv]

end TauCeti.periodPDEnvelopeOfIdeal.Completion
