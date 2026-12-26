/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.Perfectoid.ACris.Constants
public import TauCeti.RingTheory.Perfectoid.ACris.RationalLogarithm
public import TauCeti.RingTheory.Perfectoid.AMax.CyclotomicLogarithm
import TauCeti.RingTheory.Perfectoid.Cyclotomic.Regular

/-!
# Unramified constants after inverting crystalline Tate periods

Let `O` be a `p`-adically complete domain where `p` is a nonunit, with a primitive root
system `ε` and a generator `ξ` of the Fontaine kernel. Then `xi p ε` also generates the
kernel. For any such `ξ`, the unramified coefficient field embeds in crystalline plus
periods localized at all nonzero rational Tate periods.

To rule out zero denominators, change the presentation of the Fontaine kernel to
the one attached to a primitive root system and compare with maximal plus periods.
There the logarithm of the system is a nonzerodivisor, hence so is the image of
every nonzero element of the rational Tate line. This argument does not require
injectivity of the comparison on the entire crystalline plus ring.

## References

* Brinon and Conrad, *CMI summer school notes on p-adic Hodge theory*, §9.1.
* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, §III.2.
-/

public section

namespace TauCeti.Perfectoid.BCrisPlus.Principal

open scoped ACris
open TauCeti.PreTilt _root_.WittVector

variable (p : ℕ) [Fact p.Prime] {O : Type*} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O]
  {ξ : _root_.WittVector p (PreTilt O p)}
  (hξ : RingHom.ker (fontaineTheta O p) = Ideal.span {ξ})
  {ε : PreTilt O p} (hε : PreTilt.IsPrimitiveRootSystem ε)

local notation "comparison" => RingHom.comp (TauCeti.Perfectoid.toBMaxPlus p ε)
  (map p hξ (hε.ker_fontaineTheta_eq_span_xi_of_ker_eq_span hξ) (RingHom.id O))
local notation "periods" =>
  Set.ofPred (fun x ↦ x ∈ LinearMap.range (Perfectoid.rationalTateLogarithm p hξ) ∧ x ≠ 0)

/-- Over a `p`-adically complete domain with primitive root system `ε`, for any generator `ξ`
of the Fontaine kernel, every product of nonzero rational Tate periods maps to a
nonzerodivisor in maximal plus periods under comparison via `xi p ε`. -/
theorem closure_nonzero_rationalTateLogarithm_le_comap_nonZeroDivisors :
    Submonoid.closure periods ≤ (nonZeroDivisors (BMaxPlus p ε)).comap comparison := by
  apply Submonoid.closure_le.mpr
  rintro x ⟨hx, hne⟩
  rw [Perfectoid.range_rationalTateLogarithm p hξ hε, Submodule.mem_span_singleton] at hx
  obtain ⟨a, rfl⟩ := hx
  have ha : a ≠ 0 := fun h ↦ hne (by rw [h, zero_smul])
  rw [SetLike.mem_coe, Submonoid.mem_comap, Algebra.smul_def, map_mul]
  have hu := (isUnit_iff_ne_zero.mpr ha).map (algebraMap ℚ_[p] (BCrisPlus.Principal p ξ))
  refine mul_mem (hu.map comparison).mem_nonZeroDivisors ?_
  have hker := hε.ker_fontaineTheta_eq_span_xi_of_ker_eq_span hξ
  rw [RingHom.comp_apply, map_algebraMap, ACris.Principal.map_id_tateLogarithm,
    hε.toTateSubgroup_def,
    tateLogarithm_eq_cyclotomicLogarithm p hε.untilt_eq_one hker]
  have h := hε.untilt_frobeniusEquiv_symm_ne_one
  exact toBMaxPlus_cyclotomicLogarithm_mem_nonZeroDivisors p ε
    (ε.isSMulRegular_xi_of_untilt_ne_one h) hker h

include hε in
/-- Over a `p`-adically complete domain with a primitive root system, the nonzero rational
Tate periods generate a multiplicative system avoiding zero for any generator `ξ` of
the Fontaine kernel. -/
theorem zero_notMem_closure_nonzero_rationalTateLogarithm :
    (0 : BCrisPlus.Principal p ξ) ∉ Submonoid.closure periods := by
  have h := hε.untilt_frobeniusEquiv_symm_ne_one
  have : Nontrivial (BMaxPlus p ε) := nontrivial_of_ne _ _ <|
    toBMaxPlus_cyclotomicLogarithm_ne_zero p ε (ε.isSMulRegular_xi_of_untilt_ne_one h)
      (ε.fontaineTheta_xi_eq_zero hε.isPrimitiveRoot_untilt_frobeniusEquiv_symm) h
  intro hz
  have hm := closure_nonzero_rationalTateLogarithm_le_comap_nonZeroDivisors p hξ hε hz
  rw [Submonoid.mem_comap, map_zero] at hm
  exact zero_notMem_nonZeroDivisors hm

include hε in
/-- Over a `p`-adically complete domain with a primitive root system, for any generator `ξ`
of the Fontaine kernel, the unramified coefficient field embeds in any localization of
crystalline plus periods at the multiplicative system of nonzero rational Tate periods. -/
theorem algebraMap_comp_unramifiedConstants_injective
    {k : Type*} [Field k] [CharP k p] [PerfectRing k p] (ι : _root_.WittVector p k →+* O)
    (B : Type*) [CommRing B] [Algebra (BCrisPlus.Principal p ξ) B]
    [IsLocalization (Submonoid.closure periods) B] :
    Function.Injective
      ((algebraMap (BCrisPlus.Principal p ξ) B).comp (unramifiedConstants p ξ ι)) := by
  have : Nontrivial B := (IsLocalization.toLocalizationMap (Submonoid.closure periods) B).nontrivial
    (zero_notMem_closure_nonzero_rationalTateLogarithm p hξ hε)
  exact RingHom.injective _

end TauCeti.Perfectoid.BCrisPlus.Principal

namespace TauCeti.Perfectoid.BCrisPlus

open scoped ACris
open _root_.WittVector

variable (p : ℕ) [Fact p.Prime] {O : Type*} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] {ξ : _root_.WittVector p (PreTilt O p)}
  (hξ : RingHom.ker (fontaineTheta O p) = Ideal.span {ξ})

local notation "periods" =>
  Set.ofPred (fun x ↦ x ∈ LinearMap.range (rationalTateLogarithm p O) ∧ x ≠ 0)

/-- Every presentation carries products of nonzero Tate periods to products of nonzero
Tate periods in the principal ring. -/
theorem presentation_mem_closure_nonzero_rationalTateLogarithm {x : BCrisPlus p O}
    (hx : x ∈ Submonoid.closure periods) :
    presentation p hξ x ∈ Submonoid.closure
      {y | y ∈ LinearMap.range (Perfectoid.rationalTateLogarithm p hξ) ∧ y ≠ 0} := by
  have h : Submonoid.closure periods ≤ (Submonoid.closure
      {y | y ∈ LinearMap.range (Perfectoid.rationalTateLogarithm p hξ) ∧ y ≠ 0}).comap
        (presentation p hξ).toRingHom := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨⟨a, rfl⟩, ha⟩
    exact Submonoid.subset_closure ⟨⟨a, (presentation_rationalTateLogarithm p hξ a).symm⟩,
      (map_ne_zero_iff (presentation p hξ) (presentation p hξ).injective).mpr ha⟩
  exact h hx

variable [IsDomain O] {ε : PreTilt O p} (hε : PreTilt.IsPrimitiveRootSystem ε)

include hε in
/-- The maximal comparison sends products of nonzero rational Tate periods to
nonzerodivisors. -/
theorem closure_nonzero_rationalTateLogarithm_le_comap_nonZeroDivisors
    (he : RingHom.ker (fontaineTheta O p) = Ideal.span {xi p ε}) :
    Submonoid.closure periods ≤ (nonZeroDivisors (BMaxPlus p ε)).comap (toBMaxPlus p he) := by
  intro x hx
  have hm := Principal.closure_nonzero_rationalTateLogarithm_le_comap_nonZeroDivisors p he hε
    (presentation_mem_closure_nonzero_rationalTateLogarithm p he hx)
  rw [Submonoid.mem_comap, RingHom.comp_apply, Principal.map_id, RingHom.id_apply] at hm
  rwa [Submonoid.mem_comap, toBMaxPlus_def]

include hε in
/-- In the presence of a primitive root system, products of nonzero Tate periods stay nonzero. -/
theorem zero_notMem_closure_nonzero_rationalTateLogarithm
    (h : (RingHom.ker (fontaineTheta O p)).IsPrincipal) :
    (0 : BCrisPlus p O) ∉ Submonoid.closure periods := by
  obtain ⟨ξ, hξ⟩ := h.principal
  rw [Ideal.submodule_span_eq] at hξ
  intro hz
  apply Principal.zero_notMem_closure_nonzero_rationalTateLogarithm p hξ hε
  simpa only [map_zero] using presentation_mem_closure_nonzero_rationalTateLogarithm p hξ hz

include hε in
/-- The unramified coefficient field embeds after localization at nonzero Tate periods. -/
theorem algebraMap_comp_unramifiedConstants_injective
    (h : (RingHom.ker (fontaineTheta O p)).IsPrincipal)
    {k : Type*} [Field k] [CharP k p] [PerfectRing k p] (ι : _root_.WittVector p k →+* O)
    (B : Type*) [CommRing B] [Algebra (BCrisPlus p O) B]
    [IsLocalization (Submonoid.closure periods) B] :
    Function.Injective ((algebraMap (BCrisPlus p O) B).comp (unramifiedConstants p ι)) := by
  have : Nontrivial B := (IsLocalization.toLocalizationMap (Submonoid.closure periods) B).nontrivial
    (zero_notMem_closure_nonzero_rationalTateLogarithm p hε h)
  exact RingHom.injective _

end TauCeti.Perfectoid.BCrisPlus
