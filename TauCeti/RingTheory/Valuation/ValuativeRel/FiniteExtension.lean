/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Valuation.DiscreteValuativeRel
public import TauCeti.RingTheory.Valuation.Ramification.Idx
public import TauCeti.RingTheory.Valuation.ValuativeRel.Extension

import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Valuation.Algebraic
import TauCeti.Algebra.GroupWithZero.Range
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.DiscreteValuationRing.IntegralClosure.Basic
import TauCeti.RingTheory.Valuation.Discrete.HasExtension
import TauCeti.RingTheory.Valuation.FiniteExtension
import TauCeti.RingTheory.Valuation.Henselian
import TauCeti.RingTheory.Valuation.NontrivialComap
import TauCeti.RingTheory.Valuation.Ramification.FundamentalEquality
import TauCeti.RingTheory.Valuation.ValuationRing.AdicComplete
import TauCeti.RingTheory.Valuation.ValuationRing.Free
import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.Valuation.ValuativeRel.ValueGroup
import TauCeti.RingTheory.Valuation.ValueGroupTransport

/-!
# Extensions of Henselian and adically complete valued fields

This file develops the algebraic `ValuativeRel` extension theory needed for finite extensions of
complete discretely valued fields and higher local fields, without any separability assumption on
the field extension or its residue-field extension and with arbitrary residue field.

Every `ValuativeRel K` on a field `K` prolongs to any field extension `L / K`
(`TauCeti.exists_valuativeRel_valuativeExtension`). When `𝒪[K]` is Henselian and `L / K` is
algebraic, every extending valuative relation has valuation ring `𝒪[L]` equal to the integral
closure of `𝒪[K]` in `L` (`ValuativeExtension.isIntegralClosure_integer`), so the prolongation is
unique (`ValuativeExtension.valuativeRel_eq`,
`TauCeti.existsUnique_valuativeRel_valuativeExtension`).

Rank at most one ascends along arbitrary algebraic compatible extensions
(`ValuativeExtension.isRankLeOne`), while discreteness (`ValuativeExtension.isDiscrete`) and
discrete valuation rings (`ValuativeExtension.isDiscreteValuationRing_integer`) ascend along
finite compatible extensions, with no Henselian hypothesis.

Over a nontrivial `𝓂[K]`-adically precomplete valued field, any compatible extension whose
valuation ring is a discrete valuation ring and whose residue field is finite over `𝓀[K]` is
automatically finite-dimensional (`ValuativeExtension.finiteDimensional_of_finite_residueField`).
When `𝒪[K]` is `𝓂[K]`-adically complete (either trivial or a complete discrete valuation ring),
for every finite compatible extension `L / K`, `𝒪[L]` is a finite free `𝒪[K]`-module
(`ValuativeExtension.moduleFinite_integer`, `ValuativeExtension.moduleFree_integer`) and is
`𝓂[L]`-adically complete (`ValuativeExtension.isAdicComplete_maximalIdeal`), and for every
compatible extension `L / K` the fundamental identity `e(L / K) · [𝓀[L] : 𝓀[K]] = [L : K]` holds
(`ValuativeExtension.ramificationIdx_mul_finrank_residueField`).

## Main results

* `TauCeti.exists_valuativeRel_valuativeExtension`: every valuative relation on a field prolongs to
  any field extension.
* `ValuativeExtension.isIntegralClosure_integer`, `ValuativeExtension.valuativeRel_eq`, and
  `TauCeti.existsUnique_valuativeRel_valuativeExtension`: integral-closure characterization and
  unique prolongation along algebraic extensions of Henselian valued fields.
* `ValuativeExtension.isRankLeOne`, `ValuativeExtension.isDiscrete`, and
  `ValuativeExtension.isDiscreteValuationRing_integer`: rank at most one passes to algebraic
  extensions, while discreteness and discrete valuation rings pass to finite extensions.
* `ValuativeExtension.moduleFinite_integer`, `ValuativeExtension.moduleFree_integer`, and
  `ValuativeExtension.isAdicComplete_maximalIdeal`: over an `𝓂[K]`-adically complete valuation
  ring, `𝒪[L]` is a finite free `𝒪[K]`-module and is `𝓂[L]`-adically complete.
* `ValuativeExtension.finiteDimensional_of_finite_residueField`: finiteness criterion from a
  discrete valuation ring above and a finite residue extension.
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

/-- Mathlib defines `Valuation.valuationSubring` by extending `Valuation.integer`, so both carry
the same ring and algebra structures on the same subtype, and integrality over them coincides. -/
private theorem isIntegral_valuationSubring_iff_integer {K L : Type*} [Field K] [ValuativeRel K]
    [Field L] [Algebra K L] (x : L) :
    IsIntegral (valuation K).valuationSubring x ↔ IsIntegral 𝒪[K] x := by
  simp only [IsIntegral, RingHom.IsIntegralElem]
  rfl

section Henselian

variable {K L : Type*} [Field K] [ValuativeRel K] [HenselianRing 𝒪[K] 𝓂[K]]
  [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

/-- **The valuation ring of a compatible algebraic extension of a Henselian valued field is the
integral closure of `𝒪[K]`.** -/
theorem ValuativeExtension.isIntegralClosure_integer [ValuativeRel L] [ValuativeExtension K L] :
    IsIntegralClosure 𝒪[L] 𝒪[K] L := by
  refine ⟨Subtype.val_injective, fun {x} ↦ ?_⟩
  have h1 := ValuationSubring.mem_iff_isIntegral_of_comap_eq
    (ValuativeExtension.comap_valuationSubring K L) (Algebra.IsAlgebraic.isAlgebraic x)
  have hmem : x ∈ 𝒪[L] ↔ IsIntegral 𝒪[K] x :=
    ((Valuation.mem_valuationSubring_iff _ _).symm.trans h1).trans
      (isIntegral_valuationSubring_iff_integer x)
  rw [← hmem]
  exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.property⟩

/-- **Uniqueness of the prolonged valuative relation** on an algebraic extension of a Henselian
valued field: any two valuative relations on `L` extending `ValuativeRel K` are equal. -/
theorem ValuativeExtension.valuativeRel_eq {v₁ v₂ : ValuativeRel L}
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
  exact ⟨v, hv, fun _ hw ↦ hw.valuativeRel_eq hv⟩

end Henselian

section RankAndDiscrete

/-- **Rank at most one ascends along algebraic extensions.** An algebraic compatible extension of a
valued field of rank at most one has rank at most one. -/
theorem ValuativeExtension.isRankLeOne (K : Type*) [Field K] [ValuativeRel K] [IsRankLeOne K]
    {L : Type*} [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    [ValuativeRel L] [ValuativeExtension K L] : IsRankLeOne L := by
  rw [isRankLeOne_iff_mulArchimedean]
  have : MulArchimedean (ValueGroupWithZero K) := isRankLeOne_iff_mulArchimedean.1 ‹_›
  refine ⟨fun x y hy ↦ ?_⟩
  rcases le_or_gt x 1 with hx | hx
  · exact ⟨0, by simpa using hx⟩
  · -- `ValueGroupWithZero L / ValueGroupWithZero K` is torsion, so archimedeanity passes up.
    obtain ⟨a, rfl⟩ := valuation_surjective x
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
  -- `Valuation.valuationSubring` extends `Valuation.integer`, so both carry the same ring
  -- structure on the same subtype.
  have : IsDiscreteValuationRing ((valuation L).valuationSubring.comap (algebraMap K L)) :=
    hcomap ▸ inferInstanceAs (IsDiscreteValuationRing (valuation K).valuationSubring)
  have : IsDiscreteValuationRing (valuation L).valuationSubring :=
    ValuationSubring.isDiscreteValuationRing_of_isDiscreteValuationRing_comap K
      (valuation L).valuationSubring
  exact inferInstanceAs (IsDiscreteValuationRing (valuation L).valuationSubring)

end RankAndDiscrete

section Complete

/-- **Finiteness criterion over a precomplete valued field.** A compatible extension `L / K` of a
nontrivial `𝓂[K]`-adically precomplete valued field whose valuation ring `𝒪[L]` is a discrete
valuation ring and whose residue extension `𝓀[L] / 𝓀[K]` is finite is finite-dimensional, with no
algebraicity or separability hypothesis. -/
theorem ValuativeExtension.finiteDimensional_of_finite_residueField
    {K L : Type*} [Field K] [ValuativeRel K] [IsNontrivial K] [IsPrecomplete 𝓂[K] 𝒪[K]]
    [Field L] [Algebra K L] [ValuativeRel L] [ValuativeExtension K L]
    [IsDiscreteValuationRing 𝒪[L]] [Module.Finite 𝓀[K] 𝓀[L]] :
    FiniteDimensional K L := by
  -- The restricted value group is a nontrivial subgroup of the cyclic value group of `L`.
  have hnt : ((valuation L).comap (algebraMap K L)).IsNontrivial :=
    (Valuation.HasExtension.val_isEquiv_comap (vR := valuation K)
      (vA := valuation L)).isNontrivial_iff.1 inferInstance
  have : IsCyclic ((valuation L).comap (algebraMap K L)).valueGroup :=
    Subgroup.isCyclic_of_le ((valuation L).valueGroup_comap_le (algebraMap K L))
  have : ((valuation L).comap (algebraMap K L)).IsRankOneDiscrete := .mk' _
  have : (valuation K).IsRankOneDiscrete :=
    .of_isEquiv (Valuation.HasExtension.val_isEquiv_comap
      (vR := valuation K) (vA := valuation L)).symm
  have hmap := Valuation.map_maximalIdeal_valuationSubring (valuation K) (valuation L)
  have hepos := Valuation.HasExtension.ramificationIdx_pos (valuation K) (valuation L)
  have hrad : (𝓂[K].map (algebraMap 𝒪[K] 𝒪[L])).radical = 𝓂[L] := by
    -- `Valuation.valuationSubring` extends `Valuation.integer`, so both carry the same structure.
    change (maximalIdeal (valuation K).valuationSubring |>.map
      (algebraMap (valuation K).valuationSubring (valuation L).valuationSubring)).radical =
      maximalIdeal (valuation L).valuationSubring
    rw [hmap, Ideal.radical_pow _ hepos.ne', Ideal.IsPrime.radical inferInstance]
  have : Module.Finite 𝒪[K] 𝓀[K] :=
    Module.Finite.of_surjective (Algebra.linearMap 𝒪[K] 𝓀[K]) IsLocalRing.residue_surjective
  have : Module.Finite 𝒪[K] 𝓀[L] := Module.Finite.trans 𝓀[K] 𝓀[L]
  have : Module.Finite 𝒪[K] 𝒪[L] := Module.Finite.of_radical_map_maximalIdeal_eq 𝒪[K] 𝒪[L] hrad
  -- `Valuation.valuationSubring` extends `Valuation.integer`, so `Module.Finite` coincides on both.
  have : Module.Finite (valuation K).valuationSubring (valuation L).valuationSubring := this
  exact Valuation.moduleFinite_of_moduleFinite_valuationSubring (valuation K) (valuation L)

variable {K L : Type*} [Field K] [ValuativeRel K] [IsAdicComplete 𝓂[K] 𝒪[K]]
  [Field L] [Algebra K L] [ValuativeRel L] [ValuativeExtension K L]

/-- Over a valued field with `𝓂[K]`-adically complete valuation ring, `𝒪[L]` is a finite
`𝒪[K]`-module for every finite compatible extension `L / K`, without any separability
hypothesis. -/
theorem ValuativeExtension.moduleFinite_integer [FiniteDimensional K L] :
    Module.Finite 𝒪[K] 𝒪[L] := by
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
theorem ValuativeExtension.moduleFree_integer [FiniteDimensional K L] :
    Module.Free 𝒪[K] 𝒪[L] := by
  have : Module.Finite 𝒪[K] 𝒪[L] := ValuativeExtension.moduleFinite_integer
  infer_instance

/-- Over a valued field with `𝓂[K]`-adically complete valuation ring, `𝒪[L]` is `𝓂[L]`-adically
complete for every finite compatible extension `L / K`, without any separability hypothesis. -/
theorem ValuativeExtension.isAdicComplete_maximalIdeal (K : Type*) [Field K] [ValuativeRel K]
    [IsAdicComplete 𝓂[K] 𝒪[K]] {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [ValuativeRel L] [ValuativeExtension K L] :
    IsAdicComplete 𝓂[L] 𝒪[L] := by
  have : IsNoetherianRing 𝒪[K] :=
    TauCeti.ValuationRing.isNoetherianRing_of_isHausdorff_maximalIdeal
  have : Module.Finite 𝒪[K] 𝒪[L] := ValuativeExtension.moduleFinite_integer
  exact IsAdicComplete.of_finite_of_isLocalRing 𝒪[K] 𝒪[L]

omit [IsAdicComplete 𝓂[K] 𝒪[K]] in
/-- If `K` has trivial valuation (`𝓂[K] = ⊥`), then any compatible extension with finite
ramification index and finite residue extension is finite-dimensional. -/
private theorem finiteDimensional_of_maximalIdeal_eq_bot (hm : 𝓂[K] = ⊥)
    [((valuation L).comap (algebraMap K L)).valueGroup.IsFiniteRelIndex (valuation L).valueGroup]
    [Module.Finite 𝓀[K] 𝓀[L]] : FiniteDimensional K L := by
  have htriv : ¬ (valuation K).IsNontrivial := fun hnt ↦ by
    obtain ⟨x, hx0, hx1⟩ := (Valuation.isNontrivial_iff_exists_lt_one _).1 hnt
    have hx : (⟨x, hx1.le⟩ : 𝒪[K]) ∈ 𝓂[K] :=
      (IsLocalRing.mem_maximalIdeal _).2 (Valuation.Integer.not_isUnit_iff_valuation_lt_one.2 hx1)
    rw [hm, Submodule.mem_bot] at hx
    exact hx0 (congrArg Subtype.val hx)
  have hbot : ((valuation L).comap (algebraMap K L)).valueGroup = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro γ hγ
    by_contra hγ1
    obtain ⟨x, hx⟩ := MonoidWithZeroHom.mem_valueGroup_iff.1 hγ
    exact htriv ((Valuation.HasExtension.val_isEquiv_comap
      (vR := valuation K) (vA := valuation L)).isNontrivial_iff.2
        ⟨x, by simpa [Valuation.comap_apply, ← hx] using γ.ne_zero,
          fun h ↦ hγ1 (Units.ext (hx.symm.trans h))⟩)
  have hfin : Finite (valuation L).valueGroup := by
    have hidx := Subgroup.relIndex_ne_zero
      (H := ((valuation L).comap (algebraMap K L)).valueGroup) (K := (valuation L).valueGroup)
    rw [hbot, Subgroup.relIndex_bot_left] at hidx
    exact Nat.finite_of_card_ne_zero hidx
  have hLbot : 𝓂[L] = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    rcases eq_or_ne (y : L) 0 with h0 | h0
    · exact Subtype.ext h0
    · have hlt : valuation L (y : L) < 1 :=
        Valuation.Integer.not_isUnit_iff_valuation_lt_one.1 ((IsLocalRing.mem_maximalIdeal _).1 hy)
      let g : (valuation L).valueGroup :=
        ⟨Units.mk0 _ ((valuation L).ne_zero_iff.2 h0), MonoidWithZeroHom.mem_valueGroup _ ⟨_, rfl⟩⟩
      exact (not_isOfFinOrder_of_isMulTorsionFree (a := g) (fun h ↦ hlt.ne (by
        simpa [g] using congrArg (fun u : (valuation L).valueGroup ↦ (u.val : ValueGroupWithZero L))
          h)) (isOfFinOrder_of_finite g)).elim
  have : Module.Finite 𝒪[K] 𝓀[K] :=
    Module.Finite.of_surjective (Algebra.linearMap 𝒪[K] 𝓀[K]) IsLocalRing.residue_surjective
  have : Module.Finite 𝒪[K] 𝓀[L] := Module.Finite.trans 𝓀[K] 𝓀[L]
  have hinj : Function.Injective (IsLocalRing.residue 𝒪[L]) :=
    (RingHom.injective_iff_ker_eq_bot _).2 (by rw [IsLocalRing.ker_residue, hLbot])
  have hbij : Function.Bijective (IsScalarTower.toAlgHom 𝒪[K] 𝒪[L] 𝓀[L]).toLinearMap :=
    ⟨fun _ _ h ↦ hinj h, IsLocalRing.residue_surjective⟩
  have : Module.Finite 𝒪[K] 𝒪[L] :=
    Module.Finite.equiv (LinearEquiv.ofBijective _ hbij).symm
  -- `Valuation.valuationSubring` extends `Valuation.integer`, so `Module.Finite` coincides on both.
  have : Module.Finite (valuation K).valuationSubring (valuation L).valuationSubring := this
  exact Valuation.moduleFinite_of_moduleFinite_valuationSubring (valuation K) (valuation L)

/-- **The fundamental identity `e · f = [L : K]` for a compatible extension of a valued field with
`𝓂[K]`-adically complete valuation ring**, without any finiteness or separability hypothesis on
`L / K` or on `𝓀[L] / 𝓀[K]`. -/
theorem ValuativeExtension.ramificationIdx_mul_finrank_residueField :
    (valuation L).ramificationIdx K * Module.finrank 𝓀[K] 𝓀[L] = Module.finrank K L := by
  by_cases hfd : FiniteDimensional K L
  · -- `Valuation.valuationSubring` extends `Valuation.integer`, so `Module.Finite` coincides.
    have : Module.Finite (valuation K).valuationSubring (valuation L).valuationSubring :=
      ValuativeExtension.moduleFinite_integer
    exact Valuation.HasExtension.ramificationIdx_mul_finrank_residueField_eq_finrank
      (valuation K) (valuation L)
  · rw [Module.finrank_of_infinite_dimensional hfd]
    by_contra hne
    have he : (valuation L).ramificationIdx K ≠ 0 := left_ne_zero_of_mul hne
    have hf : Module.finrank 𝓀[K] 𝓀[L] ≠ 0 := right_ne_zero_of_mul hne
    have : Module.Finite 𝓀[K] 𝓀[L] := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hf)
    have : ((valuation L).comap (algebraMap K L)).valueGroup.IsFiniteRelIndex
        (valuation L).valueGroup := (Valuation.ramificationIdx_ne_zero_iff (valuation L)).1 he
    by_cases hm : 𝓂[K] = ⊥
    · exact hfd (finiteDimensional_of_maximalIdeal_eq_bot hm)
    · have : IsDiscreteValuationRing 𝒪[K] :=
        TauCeti.ValuationRing.isDiscreteValuationRing_of_isHausdorff_maximalIdeal hm
      have : IsNontrivial K := (isNontrivial_iff_isNontrivial (valuation K)).2 inferInstance
      have : (valuation L).IsRankOneDiscrete :=
        Valuation.IsRankOneDiscrete.of_isFiniteRelIndex (valuation K) (valuation L)
      have : IsDiscreteValuationRing (valuation L).valuationSubring :=
        Valuation.valuationSubring_isDiscreteValuationRing (valuation L)
      -- `Valuation.valuationSubring` extends `Valuation.integer`, so both carry the same ring
      -- structure on the same subtype.
      have : IsDiscreteValuationRing 𝒪[L] :=
        inferInstanceAs (IsDiscreteValuationRing (valuation L).valuationSubring)
      exact hfd ValuativeExtension.finiteDimensional_of_finite_residueField

end Complete
