/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.Perfectoid.ACris.TateModule

/-!
# The rational Tate logarithm on the canonical crystalline plus ring

Scalar extension of the integral Tate logarithm gives the period line without choosing a
kernel generator. Its comparison with the principal construction detects injectivity.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), §2.3.
-/

public noncomputable section

namespace TauCeti.Perfectoid.BCrisPlus

open scoped ACris TensorProduct
open _root_.WittVector TauCeti.PreTilt

variable (p : ℕ) [Fact p.Prime] {O R : Type*} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R]

local notation "T" => TateModule p (Additive Oˣ)
local notation "V" => ℚ_[p] ⊗[ℤ_[p]] T

variable (O) in
/-- The rational Tate logarithm obtained by extending scalars on the integral logarithm. -/
def rationalTateLogarithm : V →ₗ[ℚ_[p]] BCrisPlus p O :=
  ((IsScalarTower.toAlgHom ℤ_[p] (ACris p O) (BCrisPlus p O)).toLinearMap.comp
    (ACris.tateLogarithm p O)).liftBaseChange ℚ_[p]

@[simp]
theorem rationalTateLogarithm_tmul (a : ℚ_[p]) (x : T) :
    rationalTateLogarithm p O (a ⊗ₜ x) =
      a • algebraMap (ACris p O) (BCrisPlus p O) (ACris.tateLogarithm p O x) := by
  simp [rationalTateLogarithm]

@[simp]
theorem presentation_rationalTateLogarithm {ξ : _root_.WittVector p (PreTilt O p)}
    (hξ : RingHom.ker (fontaineTheta O p) = Ideal.span {ξ}) (x : V) :
    presentation p hξ (rationalTateLogarithm p O x) =
      Perfectoid.rationalTateLogarithm p hξ x := by
  induction x using TensorProduct.inductionOn with
  | tmul a x => simp [Algebra.smul_def, ACris.presentation_tateLogarithm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A principal Fontaine kernel suffices for injectivity over a domain. -/
theorem rationalTateLogarithm_injective [IsDomain O]
    (h : (RingHom.ker (fontaineTheta O p)).IsPrincipal) :
    Function.Injective (rationalTateLogarithm p O) := by
  obtain ⟨ξ, hξ⟩ := h.principal
  rw [Ideal.submodule_span_eq] at hξ
  intro x y hxy
  apply Perfectoid.rationalTateLogarithm_injective p hξ
  rw [← presentation_rationalTateLogarithm, ← presentation_rationalTateLogarithm, hxy]

@[simp]
theorem map_rationalTateLogarithm (f : O →+* R) (x : V) :
    map p f (rationalTateLogarithm p O x) = rationalTateLogarithm p R
      ((TateModule.mapLinearMap (Units.map f.toMonoidHom).toAdditive).baseChange ℚ_[p] x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x => simp [Algebra.smul_def]
  | add x y hx hy => simp only [map_add, hx, hy]

@[simp]
theorem wittFrobenius_rationalTateLogarithm (x : V) :
    wittFrobenius p (rationalTateLogarithm p O x) = p * rationalTateLogarithm p O x := by
  induction x using TensorProduct.inductionOn with
  | tmul a x => simp [Algebra.smul_def, mul_left_comm]
  | add x y hx hy => simp only [map_add, hx, hy, mul_add]

@[simp low]
theorem galoisAction_rationalTateLogarithm {G : Type*} [Monoid G] [MulSemiringAction G O]
    (g : G) (x : V) :
    galoisAction p O g (rationalTateLogarithm p O x) =
      rationalTateLogarithm p O ((TateModule.mapLinearMap
        (Units.map (_root_.MulSemiringAction.toRingHom G O g).toMonoidHom).toAdditive).baseChange
          ℚ_[p] x) := by
  rw [galoisAction_apply, map_rationalTateLogarithm]

/-- Over a domain the induced group action scales rational Tate periods by the
cyclotomic character. -/
@[simp]
theorem galoisAction_rationalTateLogarithm_eq_cyclotomicCharacter_smul [IsDomain O]
    {G : Type*} [Group G] [MulSemiringAction G O] (g : G) (x : V) :
    galoisAction p O g (rationalTateLogarithm p O x) =
      (cyclotomicCharacter O p (_root_.MulSemiringAction.toRingEquiv G O g)).val •
        rationalTateLogarithm p O x := by
  rw [galoisAction_rationalTateLogarithm, MulSemiringAction.toRingHom_eq_toRingEquiv,
    RingHom.toMonoidHom_eq_coe,
    (_root_.MulSemiringAction.toRingEquiv G O g).tateModuleMapLinearMap_eq_smul,
    LinearMap.baseChange_smul, LinearMap.baseChange_id, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.map_smul_of_tower]

/-- An isomorphism of untilts sends nonzero elements of the range of the rational Tate
logarithm to nonzero elements of the corresponding range in the target. -/
theorem mapsTo_nonzero_rationalTateLogarithm (e : O ≃+* R) :
    Set.MapsTo (map p e.toRingHom)
      {x | x ∈ LinearMap.range (rationalTateLogarithm p O) ∧ x ≠ 0}
      {y | y ∈ LinearMap.range (rationalTateLogarithm p R) ∧ y ≠ 0} := by
  rintro _ ⟨⟨x, rfl⟩, hx⟩
  refine ⟨⟨_, (map_rationalTateLogarithm p e.toRingHom x).symm⟩, ?_⟩
  intro h
  apply hx
  have he := congrArg (map p e.symm.toRingHom) h
  rwa [← RingHom.comp_apply, ← map_comp,
    RingEquiv.symm_toRingHom_comp_toRingHom,
    map_id, RingHom.id_apply, map_zero] at he

variable [IsDomain O] {ε : PreTilt O p} (hε : PreTilt.IsPrimitiveRootSystem ε)

/-- The image of the rational Tate logarithm is the span of
the logarithm of any primitive system. -/
theorem range_rationalTateLogarithm :
    LinearMap.range (rationalTateLogarithm p O) =
      Submodule.span ℚ_[p] {(algebraMap (ACris p O) (BCrisPlus p O)
        (ACris.tateLogarithm p O (tateModuleEquiv O p hε.toTateSubgroup)))} := by
  rw [← (hε.tateBasis.baseChange ℚ_[p]).constr_self ℚ_[p] (rationalTateLogarithm p O),
    Module.Basis.constr_range, Set.range_unique]
  simp [Module.Basis.baseChange_apply]

/-- A primitive system has nonzero rational period when the Fontaine kernel is principal. -/
theorem algebraMap_tateLogarithm_ne_zero (h : (RingHom.ker (fontaineTheta O p)).IsPrincipal) :
    algebraMap (ACris p O) (BCrisPlus p O)
      (ACris.tateLogarithm p O (tateModuleEquiv O p hε.toTateSubgroup)) ≠ 0 := by
  obtain ⟨ξ, hξ⟩ := h.principal
  rw [Ideal.submodule_span_eq] at hξ
  intro hz
  apply Perfectoid.algebraMap_tateLogarithm_ne_zero p hξ hε
  simpa only [presentation_algebraMap, ACris.presentation_tateLogarithm, map_zero] using
    congrArg (presentation p hξ) hz

end TauCeti.Perfectoid.BCrisPlus

namespace TauCeti.Perfectoid

open scoped ACris TensorProduct
open _root_.WittVector

variable (p : ℕ) [Fact p.Prime] {O R : Type*} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R]
  {ξ : _root_.WittVector p (PreTilt O p)} {ζ : _root_.WittVector p (PreTilt R p)}
  (hξ : RingHom.ker (fontaineTheta O p) = Ideal.span {ξ})
  (hζ : RingHom.ker (fontaineTheta R p) = Ideal.span {ζ}) (f : O →+* R)

local notation "T" => TateModule p (Additive Oˣ)

/-- On rational Tate periods the crystalline map acts by scalar extension of the
levelwise map on roots of unity. -/
@[simp]
theorem BCrisPlus.Principal.map_rationalTateLogarithm (x : ℚ_[p] ⊗[ℤ_[p]] T) :
    BCrisPlus.Principal.map p hξ hζ f (Perfectoid.rationalTateLogarithm p hξ x) =
      Perfectoid.rationalTateLogarithm p hζ
        ((TateModule.mapLinearMap (Units.map f.toMonoidHom).toAdditive).baseChange ℚ_[p] x) := by
  rw [← BCrisPlus.presentation_rationalTateLogarithm, ← BCrisPlus.presentation_map,
    BCrisPlus.map_rationalTateLogarithm, BCrisPlus.presentation_rationalTateLogarithm]

end TauCeti.Perfectoid

namespace TauCeti.Perfectoid

open scoped ACris TensorProduct

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [IsDomain O]
  [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]
  {ξ : _root_.WittVector p (PreTilt O p)}
  (hξ : RingHom.ker (_root_.WittVector.fontaineTheta O p) = Ideal.span {ξ})
  {G : Type*} [Group G] [MulSemiringAction G O]

local notation "σ" => _root_.MulSemiringAction.toRingEquiv G O

namespace BCrisPlus.Principal

/-- The plus action scales the rational Tate logarithm by the cyclotomic character. -/
@[simp]
theorem galoisAction_rationalTateLogarithm (g : G)
    (x : ℚ_[p] ⊗[ℤ_[p]] TateModule p (Additive Oˣ)) :
    galoisAction hξ g (Perfectoid.rationalTateLogarithm p hξ x) =
      (cyclotomicCharacter O p (σ g)).val •
        Perfectoid.rationalTateLogarithm p hξ x := by
  have h := congrArg (BCrisPlus.presentation p hξ)
    (BCrisPlus.galoisAction_rationalTateLogarithm_eq_cyclotomicCharacter_smul p g x)
  rw [presentation_galoisAction, presentation_rationalTateLogarithm, Algebra.smul_def,
    IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (BCrisPlus p O), map_mul,
    presentation_algebraMap_padic, presentation_rationalTateLogarithm] at h
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (BCrisPlus.Principal p ξ)]
  exact h

end BCrisPlus.Principal

end TauCeti.Perfectoid
