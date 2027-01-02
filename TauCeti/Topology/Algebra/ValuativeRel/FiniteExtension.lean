/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Valuation.DiscreteValuativeRel
public import TauCeti.RingTheory.Valuation.Ramification.Idx
public import TauCeti.RingTheory.Valuation.ValuativeRel.Extension
public import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology

import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Valuation.Algebraic
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.DiscreteValuationRing.IntegralClosure.Basic
import TauCeti.RingTheory.Valuation.Discrete.HasExtension
import TauCeti.RingTheory.Valuation.Henselian
import TauCeti.RingTheory.Valuation.NontrivialComap
import TauCeti.RingTheory.Valuation.Ramification.FundamentalEquality
import TauCeti.RingTheory.Valuation.ValuationRing.AdicComplete
import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.Valuation.ValuativeRel.ValueGroup

/-!
# Extensions of Henselian and adically complete valued fields

This file develops the `ValuativeRel` extension theory needed for finite extensions of complete
discretely valued fields and higher local fields, without any separability assumption on the field
extension or its residue-field extension and with arbitrary residue field.

Every `ValuativeRel K` on a field `K` prolongs to any field extension `L / K`
(`TauCeti.exists_valuativeRel_valuativeExtension`). When `𝒪[K]` is Henselian and `L / K` is
algebraic, every extending valuative relation has valuation ring `𝒪[L]` equal to the integral
closure of `𝒪[K]` in `L` (`ValuativeExtension.isIntegralClosure_integer`), so the prolongation is
unique (`ValuativeRel.eq_of_valuativeExtension`,
`TauCeti.existsUnique_valuativeRel_valuativeExtension`).

Rank at most one ascends along arbitrary algebraic compatible extensions
(`ValuativeExtension.isRankLeOne`), while discreteness (`ValuativeExtension.isDiscrete`) and
discrete valuation rings (`ValuativeExtension.isDiscreteValuationRing_integer`) ascend along
finite compatible extensions, with no Henselian hypothesis.

When `𝒪[K]` is `𝓂[K]`-adically complete (either trivial or a complete discrete valuation ring),
for every finite compatible extension `L / K`, `𝒪[L]` is a finite free `𝒪[K]`-module
(`ValuativeExtension.moduleFinite_integer`, `ValuativeExtension.moduleFree_integer`) and is
`𝓂[L]`-adically complete (`ValuativeExtension.isAdicComplete_maximalIdeal`), so `L` is complete
for its valuation uniformity (`ValuativeExtension.completeSpace_of_isAdicComplete`), and the
fundamental identity `e(L / K) · [𝓀[L] : 𝓀[K]] = [L : K]` holds
(`ValuativeExtension.ramificationIdx_mul_finrank_residueField`).

## Main results

* `TauCeti.exists_valuativeRel_valuativeExtension`: every valuative relation on a field prolongs to
  any field extension.
* `ValuativeExtension.isIntegralClosure_integer`, `ValuativeRel.eq_of_valuativeExtension`, and
  `TauCeti.existsUnique_valuativeRel_valuativeExtension`: integral-closure characterization and
  unique prolongation along algebraic extensions of Henselian valued fields.
* `ValuativeExtension.isRankLeOne`, `ValuativeExtension.isDiscrete`, and
  `ValuativeExtension.isDiscreteValuationRing_integer`: rank at most one passes to algebraic
  extensions, while discreteness and discrete valuation rings pass to finite extensions.
* `ValuativeExtension.moduleFinite_integer`, `ValuativeExtension.moduleFree_integer`, and
  `ValuativeExtension.isAdicComplete_maximalIdeal`: over an `𝓂[K]`-adically complete valuation
  ring, `𝒪[L]` is a finite free `𝒪[K]`-module and is `𝓂[L]`-adically complete.
* `ValuativeExtension.completeSpace_of_isAdicComplete`: completeness of `L` for its valuation
  uniformity.
* `ValuativeExtension.ramificationIdx_mul_finrank_residueField`:
  `e(L / K) · [𝓀[L] : 𝓀[K]] = [L : K]`.

## References

* J.-P. Serre, *Local Fields*, Chapter II, §2, Proposition 3.
-/

public section

open ValuativeRel IsLocalRing

section General

variable {K L : Type*} [Field K] [ValuativeRel K] [Field L] [Algebra K L]

/-- **Existence of an extending valuative relation on any field extension.** Every valuative
relation on a field `K` prolongs to any field extension `L / K`. -/
theorem TauCeti.exists_valuativeRel_valuativeExtension :
    ∃ _ : ValuativeRel L, ValuativeExtension K L := by
  obtain ⟨B, hB⟩ := (valuation K).valuationSubring.exists_comap_eq (algebraMap K L)
  let _ : ValuativeRel L := ValuativeRel.ofValuation B.valuation
  have : B.valuation.Compatible := Valuation.Compatible.ofValuation B.valuation
  refine ⟨‹_›, ValuativeExtension.of_isEquiv_comap ?_⟩
  refine ((ValuativeRel.isEquiv (valuation L) B.valuation).comap (algebraMap K L)).trans ?_
  rw [Valuation.isEquiv_iff_valuationSubring, Valuation.valuationSubring_comap,
    B.valuationSubring_valuation, hB]

end General

section Henselian

variable {K L : Type*} [Field K] [ValuativeRel K] [HenselianRing 𝒪[K] 𝓂[K]]
  [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

/-- **The valuation ring of a compatible algebraic extension of a Henselian valued field is the
integral closure of `𝒪[K]`.** -/
theorem ValuativeExtension.isIntegralClosure_integer [ValuativeRel L] [ValuativeExtension K L] :
    IsIntegralClosure 𝒪[L] 𝒪[K] L := by
  have hsub : (valuation L).valuationSubring.toSubring =
      (integralClosure (valuation K).valuationSubring L).toSubring :=
    ValuationSubring.toSubring_eq_integralClosure_of_comap_eq
      (ValuativeExtension.comap_valuationSubring K L)
  refine ⟨Subtype.val_injective, fun {x} ↦ ?_⟩
  have hmem : x ∈ 𝒪[L] ↔ IsIntegral 𝒪[K] x := by
    have h1 : x ∈ 𝒪[L] ↔ IsIntegral (valuation K).valuationSubring x := by
      simpa only [ValuationSubring.mem_toSubring, Valuation.mem_valuationSubring_iff,
        ← Valuation.mem_integer_iff, Subalgebra.mem_toSubring,
        mem_integralClosure_iff] using SetLike.ext_iff.1 hsub x
    exact h1.trans (by simp only [IsIntegral, RingHom.IsIntegralElem]; rfl)
  rw [← hmem]
  exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.property⟩

/-- **Uniqueness of the prolonged valuative relation** on an algebraic extension of a Henselian
valued field: any two valuative relations on `L` extending `ValuativeRel K` are equal. -/
theorem ValuativeRel.eq_of_valuativeExtension {v₁ v₂ : ValuativeRel L}
    (h₁ : @ValuativeExtension K L _ _ _ v₁ _) (h₂ : @ValuativeExtension K L _ _ _ v₂ _) :
    v₁ = v₂ := by
  have hsub : (@valuation L _ v₁).valuationSubring = (@valuation L _ v₂).valuationSubring :=
    (ValuationSubring.existsUnique_comap_eq_of_henselianRing (L := L)
      (valuation K).valuationSubring).unique
      (@ValuativeExtension.comap_valuationSubring K L _ _ _ v₁ _ h₁)
      (@ValuativeExtension.comap_valuationSubring K L _ _ _ v₂ _ h₂)
  have heq : (@valuation L _ v₁).IsEquiv (@valuation L _ v₂) :=
    (Valuation.isEquiv_iff_valuationSubring _ _).2 hsub
  ext x y
  exact (@Valuation.vle_iff_le L _ v₁ _ _ (@valuation L _ v₁) inferInstance x y).trans
    ((heq x y).trans
      (@Valuation.vle_iff_le L _ v₂ _ _ (@valuation L _ v₂) inferInstance x y).symm)

/-- **Existence and uniqueness of the prolonged valuative relation** on an algebraic extension of a
Henselian valued field. -/
theorem TauCeti.existsUnique_valuativeRel_valuativeExtension :
    ∃! _ : ValuativeRel L, ValuativeExtension K L := by
  obtain ⟨v, hv⟩ := TauCeti.exists_valuativeRel_valuativeExtension (K := K) (L := L)
  exact ⟨v, hv, fun w hw ↦ ValuativeRel.eq_of_valuativeExtension hw hv⟩

end Henselian

section RankAndDiscrete

/-- **Rank at most one ascends along algebraic extensions.** For an algebraic compatible extension
`L / K`, `ValueGroupWithZero L / ValueGroupWithZero K` is torsion, so archimedeanity passes from
`K` to `L`. -/
theorem ValuativeExtension.isRankLeOne (K : Type*) [Field K] [ValuativeRel K] [IsRankLeOne K]
    {L : Type*} [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    [ValuativeRel L] [ValuativeExtension K L] : IsRankLeOne L := by
  rw [isRankLeOne_iff_mulArchimedean]
  have : MulArchimedean (ValueGroupWithZero K) := isRankLeOne_iff_mulArchimedean.1 ‹_›
  refine ⟨fun x y hy ↦ ?_⟩
  rcases le_or_gt x 1 with hx | hx
  · exact ⟨0, by simpa using hx⟩
  · obtain ⟨a, rfl⟩ := valuation_surjective x
    obtain ⟨b, rfl⟩ := valuation_surjective y
    obtain ⟨m, r, hm, -, hr⟩ := (valuation L).exists_map_pow_eq_map_algebraMap_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic (R := K) a)
    obtain ⟨k, s, hk, -, hs⟩ := (valuation L).exists_map_pow_eq_map_algebraMap_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic (R := K) b)
    have h1s : 1 < valuation K s := by
      have h1 : (1 : ValueGroupWithZero L) < valuation L (algebraMap K L s) :=
        hs ▸ one_lt_pow₀ hy hk.ne'
      rw [← map_one (valuation L), ← map_one (algebraMap K L),
        Valuation.HasExtension.val_map_lt_iff (vR := valuation K) (vA := valuation L),
        map_one] at h1
      exact h1
    obtain ⟨N, hN⟩ := MulArchimedean.arch (valuation K r) h1s
    refine ⟨k * N, ?_⟩
    have hle : valuation L (algebraMap K L r) ≤ valuation L (algebraMap K L (s ^ N)) := by
      rw [Valuation.HasExtension.val_map_le_iff (vR := valuation K) (vA := valuation L), map_pow]
      exact hN
    calc valuation L a
        ≤ valuation L a ^ m := le_self_pow₀ hx.le hm.ne'
      _ = valuation L (algebraMap K L r) := hr
      _ ≤ valuation L (algebraMap K L (s ^ N)) := hle
      _ = (valuation L b ^ k) ^ N := by rw [map_pow, map_pow, hs]
      _ = valuation L b ^ (k * N) := (pow_mul _ _ _).symm

/-- **Discreteness ascends along finite extensions**, with no rank-one, nontriviality, or Henselian
hypothesis. -/
theorem ValuativeExtension.isDiscrete (K : Type*) [Field K] [ValuativeRel K] [IsDiscrete K]
    {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L]
    [ValuativeRel L] [ValuativeExtension K L] : IsDiscrete L := by
  obtain ⟨γ₀, hγ₀_lt, hγ₀_max⟩ := (inferInstance : IsDiscrete K).has_maximal_element
  rcases eq_or_ne γ₀ 0 with rfl | hγ₀
  · refine ⟨0, zero_lt_one, fun δ hδ ↦ ?_⟩
    obtain ⟨x, rfl⟩ := valuation_surjective δ
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have : (valuation L).IsNontrivial :=
        (Valuation.isNontrivial_iff_exists_lt_one _).mpr ⟨x, hx, hδ⟩
      obtain ⟨r, hr0, hr1⟩ := (Valuation.isNontrivial_iff_exists_lt_one _).mp
        (Valuation.isNontrivial_comap_algebraMap (K := K) (valuation L))
      rw [Valuation.comap_apply, ValuativeExtension.valuation_algebraMap_lt_one_iff] at hr1
      exact absurd ((valuation K).zero_iff.1 (nonpos_iff_eq_zero.1 (hγ₀_max _ hr1))) hr0
  · obtain ⟨a, ha⟩ := valuation_surjective γ₀
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha; exact hγ₀ ha.symm
    have hfa_lt : valuation L (algebraMap K L a) < 1 :=
      (ValuativeExtension.valuation_algebraMap_lt_one_iff a).2 (ha.symm ▸ hγ₀_lt)
    have hfa_max : ∀ x : K, valuation L (algebraMap K L x) < 1 →
        valuation L (algebraMap K L x) ≤ valuation L (algebraMap K L a) := fun x hx ↦ by
      rw [Valuation.HasExtension.val_map_le_iff (vR := valuation K) (vA := valuation L), ha]
      exact hγ₀_max _ ((ValuativeExtension.valuation_algebraMap_lt_one_iff x).1 hx)
    have hSfin : (Set.range (valuation L) ∩ Set.Ico (valuation L (algebraMap K L a)) 1).Finite :=
      (valuation L).finite_range_inter_Ico_of_isFiniteRelIndex ha0 hfa_max
    have hSne : hSfin.toFinset.Nonempty :=
      ⟨valuation L (algebraMap K L a), hSfin.mem_toFinset.2 ⟨⟨_, rfl⟩, le_rfl, hfa_lt⟩⟩
    refine ⟨hSfin.toFinset.max' hSne,
      (hSfin.mem_toFinset.1 (Finset.max'_mem _ hSne)).2.2, fun δ hδ ↦ ?_⟩
    rcases le_or_gt δ (valuation L (algebraMap K L a)) with hle | hgt
    · exact hle.trans (Finset.le_max' _ _ (hSfin.mem_toFinset.2 ⟨⟨_, rfl⟩, le_rfl, hfa_lt⟩))
    · obtain ⟨x, rfl⟩ := valuation_surjective δ
      exact Finset.le_max' _ _ (hSfin.mem_toFinset.2 ⟨⟨x, rfl⟩, hgt.le, hδ⟩)

/-- The valuation ring of a finite compatible extension of a discretely valued field is a discrete
valuation ring, without any Henselian or separability hypothesis. -/
theorem ValuativeExtension.isDiscreteValuationRing_integer (K : Type*) [Field K] [ValuativeRel K]
    [IsDiscreteValuationRing 𝒪[K]] {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L]
    [ValuativeRel L] [ValuativeExtension K L] : IsDiscreteValuationRing 𝒪[L] := by
  have hcomap : (valuation L).valuationSubring.comap (algebraMap K L) =
      (valuation K).valuationSubring := ValuativeExtension.comap_valuationSubring K L
  have : IsDiscreteValuationRing ((valuation L).valuationSubring.comap (algebraMap K L)) :=
    hcomap ▸ inferInstanceAs (IsDiscreteValuationRing (valuation K).valuationSubring)
  have : IsDiscreteValuationRing (valuation L).valuationSubring :=
    ValuationSubring.isDiscreteValuationRing_of_isDiscreteValuationRing_comap K
      (valuation L).valuationSubring
  exact inferInstanceAs (IsDiscreteValuationRing (valuation L).valuationSubring)

end RankAndDiscrete

section Complete

variable {K L : Type*} [Field K] [ValuativeRel K] [IsAdicComplete 𝓂[K] 𝒪[K]]
  [Field L] [Algebra K L] [FiniteDimensional K L] [ValuativeRel L] [ValuativeExtension K L]

/-- A valuation ring whose maximal ideal is adically separated is Noetherian (either a field or a
discrete valuation ring). -/
private theorem isNoetherianRing_integer_of_isHausdorff {K : Type*} [Field K] [ValuativeRel K]
    [IsHausdorff 𝓂[K] 𝒪[K]] : IsNoetherianRing 𝒪[K] := by
  by_cases hm : 𝓂[K] = ⊥
  · let _ : Field 𝒪[K] := (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hm).toField
    infer_instance
  · have : IsDiscreteValuationRing 𝒪[K] :=
      TauCeti.ValuationRing.isDiscreteValuationRing_of_isHausdorff_maximalIdeal hm
    infer_instance

/-- Over a valued field with `𝓂[K]`-adically complete valuation ring, `𝒪[L]` is a finite
`𝒪[K]`-module for every finite compatible extension `L / K`, without any separability
hypothesis. -/
theorem ValuativeExtension.moduleFinite_integer : Module.Finite 𝒪[K] 𝒪[L] := by
  by_cases hm : 𝓂[K] = ⊥
  · let _ : Field 𝒪[K] := (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hm).toField
    refine Module.finite_of_finrank_pos ?_
    rw [← IsFractionRing.finrank_eq 𝒪[K] K 𝒪[L] L]
    exact Module.finrank_pos
  · have : IsDiscreteValuationRing 𝒪[K] :=
      TauCeti.ValuationRing.isDiscreteValuationRing_of_isHausdorff_maximalIdeal hm
    have : IsIntegralClosure 𝒪[L] 𝒪[K] L := ValuativeExtension.isIntegralClosure_integer
    exact TauCeti.IsIntegralClosure.finite_of_isAdicComplete 𝒪[K] K L 𝒪[L]

/-- Over a valued field with `𝓂[K]`-adically complete valuation ring, `𝒪[L]` is a free
`𝒪[K]`-module for every finite compatible extension `L / K`, without any separability
hypothesis. -/
theorem ValuativeExtension.moduleFree_integer : Module.Free 𝒪[K] 𝒪[L] := by
  by_cases hm : 𝓂[K] = ⊥
  · let _ : Field 𝒪[K] := (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hm).toField
    exact Module.Free.of_divisionRing 𝒪[K] 𝒪[L]
  · have : IsDiscreteValuationRing 𝒪[K] :=
      TauCeti.ValuationRing.isDiscreteValuationRing_of_isHausdorff_maximalIdeal hm
    have : IsIntegralClosure 𝒪[L] 𝒪[K] L := ValuativeExtension.isIntegralClosure_integer
    exact TauCeti.IsIntegralClosure.free_of_isAdicComplete 𝒪[K] K L 𝒪[L]

/-- Over a valued field with `𝓂[K]`-adically complete valuation ring, `𝒪[L]` is `𝓂[L]`-adically
complete for every finite compatible extension `L / K`, without any separability hypothesis. -/
theorem ValuativeExtension.isAdicComplete_maximalIdeal (K : Type*) [Field K] [ValuativeRel K]
    [IsAdicComplete 𝓂[K] 𝒪[K]] {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [ValuativeRel L] [ValuativeExtension K L] :
    IsAdicComplete 𝓂[L] 𝒪[L] := by
  have : IsNoetherianRing 𝒪[K] := isNoetherianRing_integer_of_isHausdorff
  have : Module.Finite 𝒪[K] 𝒪[L] := ValuativeExtension.moduleFinite_integer
  exact IsAdicComplete.of_finite_of_isLocalRing 𝒪[K] 𝒪[L]

/-- A finite compatible extension of a valued field with `𝓂[K]`-adically complete valuation ring
is complete for its valuation uniformity. -/
theorem ValuativeExtension.completeSpace_of_isAdicComplete (K : Type*) [Field K] [ValuativeRel K]
    [IsAdicComplete 𝓂[K] 𝒪[K]] {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [ValuativeRel L] [ValuativeExtension K L] [UniformSpace L]
    [IsUniformAddGroup L] [IsValuativeTopology L] : CompleteSpace L := by
  have : IsAdicComplete 𝓂[L] 𝒪[L] := ValuativeExtension.isAdicComplete_maximalIdeal K
  exact TauCeti.completeSpace_of_isAdicComplete_maximalIdeal L

/-- **The fundamental identity `e · f = [L : K]` for a finite extension of a valued field with
`𝓂[K]`-adically complete valuation ring**, without any separability hypothesis on `L / K` or on
`𝓀[L] / 𝓀[K]`. -/
theorem ValuativeExtension.ramificationIdx_mul_finrank_residueField :
    (valuation L).ramificationIdx K * Module.finrank 𝓀[K] 𝓀[L] = Module.finrank K L := by
  have : Module.Finite (valuation K).valuationSubring (valuation L).valuationSubring :=
    ValuativeExtension.moduleFinite_integer
  exact Valuation.HasExtension.ramificationIdx_mul_finrank_residueField_eq_finrank
    (valuation K) (valuation L)

end Complete
