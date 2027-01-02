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

import Mathlib.RingTheory.Valuation.Algebraic
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.DiscreteValuationRing.IntegralClosure.Basic
import TauCeti.RingTheory.Valuation.Discrete.HasExtension
import TauCeti.RingTheory.Valuation.Henselian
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
for its valuation uniformity (`ValuativeExtension.completeSpace_of_isAdicComplete`), `𝓀[L]` is a
finite extension of `𝓀[K]` (`ValuativeExtension.moduleFinite_residueField`), and the fundamental
identity `e(L / K) · [𝓀[L] : 𝓀[K]] = [L : K]` holds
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
* `ValuativeExtension.moduleFinite_residueField` and
  `ValuativeExtension.ramificationIdx_mul_finrank_residueField`: `𝓀[L] / 𝓀[K]` is finite and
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

/-- An algebraic compatible extension of a field with trivial valuative relation (`∀ δ < 1, δ ≤ 0`)
is discrete. -/
private theorem isDiscrete_of_forall_lt_one_le_zero {K L : Type*} [Field K] [ValuativeRel K]
    [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] [ValuativeRel L] [ValuativeExtension K L]
    (hmax : ∀ δ : ValueGroupWithZero K, δ < 1 → δ ≤ 0) : IsDiscrete L := by
  refine ⟨0, zero_lt_one, fun δ hδ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := valuation_surjective δ
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · obtain ⟨n, r, hn, -, hr⟩ := (valuation L).exists_map_pow_eq_map_algebraMap_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic (R := K) x)
    have hr0 : r ≠ 0 := by
      rintro rfl
      simp only [map_zero] at hr
      exact pow_ne_zero n ((valuation L).ne_zero_iff.2 hx) hr
    have hr1 : valuation K r = 1 := by
      rcases lt_trichotomy (valuation K r) 1 with hlt | heq | hgt
      · exact absurd ((valuation K).zero_iff.1 (nonpos_iff_eq_zero.1 (hmax _ hlt))) hr0
      · exact heq
      · have hinv : valuation K r⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
        exact absurd (inv_eq_zero.1 ((valuation K).zero_iff.1
          (nonpos_iff_eq_zero.1 (hmax _ hinv)))) hr0
    have h1 : valuation L x ^ n = 1 := by
      rw [hr]
      have hle := (ValuativeExtension.valuation_algebraMap_le_one_iff (A := K) (B := L) r).2 hr1.le
      have hge : (1 : ValueGroupWithZero L) ≤ valuation L (algebraMap K L r) := by
        rw [← map_one (valuation L), ← map_one (algebraMap K L),
          Valuation.HasExtension.val_map_le_iff (vR := valuation K) (vA := valuation L), map_one]
        exact hr1.ge
      exact le_antisymm hle hge
    exact absurd h1 (pow_lt_one₀ zero_le hδ hn.ne').ne

/-- **Discreteness ascends along finite extensions**, with no rank-one, nontriviality, or Henselian
hypothesis. -/
theorem ValuativeExtension.isDiscrete (K : Type*) [Field K] [ValuativeRel K] [IsDiscrete K]
    {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L]
    [ValuativeRel L] [ValuativeExtension K L] : IsDiscrete L := by
  obtain ⟨γ₀, hγ₀_lt, hγ₀_max⟩ := (inferInstance : IsDiscrete K).has_maximal_element
  rcases eq_or_ne γ₀ 0 with rfl | hγ₀
  · exact isDiscrete_of_forall_lt_one_le_zero hγ₀_max
  · obtain ⟨a, ha⟩ := valuation_surjective γ₀
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha; exact hγ₀ ha.symm
    have hfa_lt : valuation L (algebraMap K L a) < 1 := by
      rw [← map_one (valuation L), ← map_one (algebraMap K L),
        Valuation.HasExtension.val_map_lt_iff (vR := valuation K) (vA := valuation L), map_one, ha]
      exact hγ₀_lt
    have hfa_max : ∀ x : K, valuation L (algebraMap K L x) < 1 →
        valuation L (algebraMap K L x) ≤ valuation L (algebraMap K L a) := fun x hx ↦ by
      rw [← map_one (valuation L), ← map_one (algebraMap K L),
        Valuation.HasExtension.val_map_lt_iff (vR := valuation K) (vA := valuation L),
        map_one] at hx
      rw [Valuation.HasExtension.val_map_le_iff (vR := valuation K) (vA := valuation L), ha]
      exact hγ₀_max _ hx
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

/-- When `𝓂[K] = ⊥`, the valuation on `K` is trivial, so every element of `K` lies in `𝒪[K]`, and
hence every element of an algebraic compatible extension `L / K` lies in `𝒪[L]`. -/
private theorem mem_integer_of_maximalIdeal_eq_bot (hm : 𝓂[K] = ⊥) :
    (∀ x : K, x ∈ 𝒪[K]) ∧ (∀ y : L, y ∈ 𝒪[L]) := by
  have hK : ∀ x : K, x ∈ 𝒪[K] := fun x ↦ by
    rcases le_or_gt (valuation K x) 1 with hx | hx
    · exact hx
    · have hinv : valuation K x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hx
      have hmem : (⟨x⁻¹, hinv.le⟩ : 𝒪[K]) ∈ 𝓂[K] :=
        (IsLocalRing.mem_maximalIdeal _).2
          (Valuation.Integer.not_isUnit_iff_valuation_lt_one.2 hinv)
      rw [hm, Submodule.mem_bot] at hmem
      have hx0 : x = 0 := inv_eq_zero.1 (congrArg Subtype.val hmem)
      subst hx0
      simp at hx
  refine ⟨hK, fun y ↦ ?_⟩
  have : IsIntegralClosure 𝒪[L] 𝒪[K] L := ValuativeExtension.isIntegralClosure_integer
  have htop : 𝒪[K] = ⊤ := eq_top_iff.2 fun x _ ↦ hK x
  have hy : IsIntegral 𝒪[K] y := by
    obtain ⟨p, hpm, hpe⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := K) y).isIntegral
    let eK : 𝒪[K] ≃+* K := (RingEquiv.subringCongr htop).trans Subring.topEquiv
    refine ⟨p.map (eK.symm : K →+* 𝒪[K]), hpm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    convert hpe using 2
    ext x
    simp [eK, IsScalarTower.algebraMap_apply 𝒪[K] K L, Algebra.algebraMap_ofSubsemiring_apply]
  obtain ⟨z, hz⟩ := this.isIntegral_iff.1 hy
  exact hz ▸ z.property

/-- A valuation ring whose maximal ideal is adically separated is Noetherian (either a field or a
discrete valuation ring). -/
private theorem isNoetherianRing_integer_of_isHausdorff {K : Type*} [Field K] [ValuativeRel K]
    [IsHausdorff 𝓂[K] 𝒪[K]] : IsNoetherianRing 𝒪[K] := by
  by_cases hm : 𝓂[K] = ⊥
  · have hK : 𝒪[K] = ⊤ := eq_top_iff.2 fun x _ ↦ by
      rcases le_or_gt (valuation K x) 1 with hx | hx
      · exact hx
      · have hinv : valuation K x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hx
        have hmem : (⟨x⁻¹, hinv.le⟩ : 𝒪[K]) ∈ 𝓂[K] :=
          (IsLocalRing.mem_maximalIdeal _).2
            (Valuation.Integer.not_isUnit_iff_valuation_lt_one.2 hinv)
        rw [hm, Submodule.mem_bot] at hmem
        have hx0 : x = 0 := inv_eq_zero.1 (congrArg Subtype.val hmem)
        subst hx0
        simp at hx
    let eK : 𝒪[K] ≃+* K := (RingEquiv.subringCongr hK).trans Subring.topEquiv
    have : IsField 𝒪[K] := eK.toMulEquiv.isField (Field.toIsField K)
    let _ : Field 𝒪[K] := this.toField
    infer_instance
  · have : IsDiscreteValuationRing 𝒪[K] :=
      TauCeti.ValuationRing.isDiscreteValuationRing_of_isHausdorff_maximalIdeal hm
    infer_instance

/-- Over a valued field with `𝓂[K]`-adically complete valuation ring, `𝒪[L]` is a finite
`𝒪[K]`-module for every finite compatible extension `L / K`, without any separability
hypothesis. -/
theorem ValuativeExtension.moduleFinite_integer : Module.Finite 𝒪[K] 𝒪[L] := by
  classical
  by_cases hm : 𝓂[K] = ⊥
  · obtain ⟨hK, hL⟩ := mem_integer_of_maximalIdeal_eq_bot (K := K) (L := L) hm
    let eK : 𝒪[K] ≃+* K := (RingEquiv.subringCongr (eq_top_iff.2 fun x _ ↦ hK x)).trans
      Subring.topEquiv
    let eL : 𝒪[L] ≃+* L := (RingEquiv.subringCongr (eq_top_iff.2 fun y _ ↦ hL y)).trans
      Subring.topEquiv
    obtain ⟨s, hs⟩ := (inferInstance : Module.Finite K L)
    refine ⟨⟨s.image eL.symm, eq_top_iff.2 fun y _ ↦ ?_⟩⟩
    have hy : (y : L) ∈ Submodule.span K (s : Set L) := hs.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun z _ ↦ eL.symm z ∈ Submodule.span 𝒪[K]
      ((s.image eL.symm : Finset 𝒪[L]) : Set 𝒪[L])) ?_ ?_ ?_ ?_ hy
    · intro z hz
      exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hz))
    · simp
    · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha
      have hsmul : eL.symm (c • a) = eK.symm c • eL.symm a :=
        Subtype.ext (by simp [eK, eL, Algebra.smul_def, Valuation.HasExtension.val_algebraMap])
      rw [hsmul]
      exact Submodule.smul_mem _ _ ha
  · have : IsDiscreteValuationRing 𝒪[K] :=
      TauCeti.ValuationRing.isDiscreteValuationRing_of_isHausdorff_maximalIdeal hm
    have : IsIntegralClosure 𝒪[L] 𝒪[K] L := ValuativeExtension.isIntegralClosure_integer
    exact TauCeti.IsIntegralClosure.finite_of_isAdicComplete 𝒪[K] K L 𝒪[L]

/-- Over a valued field with `𝓂[K]`-adically complete valuation ring, `𝒪[L]` is a free
`𝒪[K]`-module for every finite compatible extension `L / K`, without any separability
hypothesis. -/
theorem ValuativeExtension.moduleFree_integer : Module.Free 𝒪[K] 𝒪[L] := by
  by_cases hm : 𝓂[K] = ⊥
  · obtain ⟨hK, _⟩ := mem_integer_of_maximalIdeal_eq_bot (K := K) (L := L) hm
    let eK : 𝒪[K] ≃+* K := (RingEquiv.subringCongr (eq_top_iff.2 fun x _ ↦ hK x)).trans
      Subring.topEquiv
    have : IsField 𝒪[K] := eK.toMulEquiv.isField (Field.toIsField K)
    let _ : DivisionRing 𝒪[K] := this.toField.toDivisionRing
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

/-- Over a valued field with `𝓂[K]`-adically complete valuation ring, the residue-field extension
`𝓀[L] / 𝓀[K]` is finite-dimensional. -/
theorem ValuativeExtension.moduleFinite_residueField : Module.Finite 𝓀[K] 𝓀[L] := by
  have : Module.Finite 𝒪[K] 𝒪[L] := ValuativeExtension.moduleFinite_integer
  exact inferInstance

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
