/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.Topology.ContinuousMap.LocallyConstant
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
public import TauCeti.RingTheory.Valuation.AbsolutelyIntegrallyClosed

import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Spectrum.Prime.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.IntegralClosure.LineCharts

/-!
# Splitting absolutely integrally closed subrings of an algebraically closed field

For a ring homomorphism `γ : D →+* K` into an algebraically closed field `K` and an ideal `J` of
`D`, this file develops the algebraic and spectral splitting machinery on the poset
`TauCeti.aicSubrings γ` of absolutely integrally closed subrings of `K` containing the image of
`γ`.

Given a subring `B ∈ aicSubrings γ` that is not a valuation ring of `K`, replacing `B` by the
integral closures `B₁ = integralClosureAdjoin B t` and `B₂ = integralClosureAdjoin B t⁻¹` of
`B[t]` and `B[t⁻¹]` for a suitable `t ∈ K` with `t, t⁻¹ ∉ B` produces a splitting
(`TauCeti.aicSubrings.IsSplitting`): `B < B₁`, `B < B₂`, `B₃ = B₁ ⊔ B₂`, and every valuation
subring of `K` containing `B` contains `B₁` or `B₂`. Consequently:

* `B₁ ⊓ B₂ = B` (`TauCeti.aicSubrings.IsSplitting.inf_eq`);
* the overlap `B₃ = B₁ ⊔ B₂` is a localization of either chart away from `t` or `t⁻¹`, hence
  absolutely integrally closed (`TauCeti.aicSubrings.overlapChart`,
  `TauCeti.aicSubrings.isSplitting_adjoinChart`);
* the spectra `Spec (B₁ / J B₁)` and `Spec (B₂ / J B₂)` cover `Spec (B / J B)`
  (`TauCeti.aicSubrings.IsSplitting.mem_range_comap_or`);
* any locally constant function on `Spec (B / J B)` pulling back to `0` on both charts is `0`
  (`TauCeti.aicSubrings.IsSplitting.eq_zero_of_map_eq_zero`);
* when `D` is a pre-valuation ring and `ℓ` is a prime invertible in `D`, line-chart clopen descent
  and Kummer surjectivity give the joint existence of a splitting `B₁, B₂, B₃` and a
  Mayer–Vietoris exact sequence for `TauCeti.aicSubrings.locallyConstantFunctor J γ (ZMod ℓ)`
  across all branches of the splitting dichotomy
  (`TauCeti.aicSubrings.exists_isSplitting_isMayerVietorisExact`).

## Main definitions

* `TauCeti.aicSubrings`: the set of absolutely integrally closed subrings of `K` containing
  `γ.range`.
* `TauCeti.aicSubrings.quotientFunctor`: the functor `B ↦ B / J B` on `aicSubrings γ`.
* `TauCeti.aicSubrings.locallyConstantFunctor`: the functor
  `B ↦ LocallyConstant (Spec (B / J B)) Λ` on `aicSubrings γ`.
* `TauCeti.integralClosureAdjoin`: the integral closure of `S[s]` in `K`.
* `TauCeti.IsMayerVietorisExact`: exactness of `0 → F a → F b₁ × F b₂ → F c → 0` for a functor
  `F : P ⥤ AddCommGrpCat` from a preorder.
* `TauCeti.aicSubrings.IsSplitting`: a splitting of `B` into strictly larger `B₁, B₂` generating
  `B₃` such that every valuation subring over `B` contains `B₁` or `B₂`.
* `TauCeti.aicSubrings.adjoinChart`, `TauCeti.aicSubrings.overlapChart`: the constructed
  reciprocal-adjunction charts and their absolutely integrally closed overlap.

## Main results

* `TauCeti.IsAbsolutelyIntegrallyClosed.isIntegrallyClosedIn`: every absolutely integrally closed
  subring of a field `K` is integrally closed in `K`.
* `TauCeti.IsAbsolutelyIntegrallyClosed.isLocalization_away`,
  `TauCeti.IsAbsolutelyIntegrallyClosed.isLocalization_away_integralClosureAdjoin`,
  `TauCeti.isLocalization_away_sup_integralClosureAdjoin_left`,
  `TauCeti.isAbsolutelyIntegrallyClosed_sup_integralClosureAdjoin`: recognizing the reciprocal
  adjunction charts and their join as localizations.
* `TauCeti.IsAbsolutelyIntegrallyClosed.exists_notMem_and_inv_notMem`: dichotomy for a
  non-valuation absolutely integrally closed subring `S ⊆ K` and an ideal `I` of `S`.
* `TauCeti.exists_locallyConstant_of_fibers`: gluing locally constant functions along a two-chart
  cover from open fiber descent.
* `TauCeti.aicSubrings.exists_valuationSubring_mem_range_comap`: every prime of `B / J B` lifts to
  every intermediate `B' ≤ V` for a dominating valuation subring `V`.
* `TauCeti.aicSubrings.isSplitting_adjoinChart`,
  `TauCeti.aicSubrings.IsSplitting.inf_eq`, `TauCeti.aicSubrings.IsSplitting.mem_range_comap_or`,
  `TauCeti.aicSubrings.IsSplitting.eq_zero_of_map_eq_zero`,
  `TauCeti.aicSubrings.exists_isOpen_preimage_eq_of_mul_one_sub_eq_one`,
  `TauCeti.aicSubrings.exists_map_eq_and_map_eq_of_mul_one_sub_eq_one`,
  `TauCeti.aicSubrings.isMayerVietorisExact_locallyConstantFunctor_of_mul_sub_one_mem`,
  `TauCeti.aicSubrings.exists_isSplitting_isMayerVietorisExact`:
  constructed splitting, open/clopen descent, spectral gluing, Kummer surjectivity, and
  Mayer–Vietoris exactness.

## Provenance

Adapted from `New.Variety.absIntegrallyClosedSubrings`,
`New.Variety.absIntegrallyClosedSubrings.quotientFunctor`,
`New.Variety.IsAbsIntegrallyClosed.isLocalization_away`,
`New.Variety.IsAbsIntegrallyClosed.exists_notMem_and_inv_notMem`,
`New.Variety.integralClosureAdjoin`, `New.Variety.isIntegral_adjoin_pair_of_le_sup`,
`New.Variety.mem_range_algebraMap_prod_of_inf_eq`, `New.Variety.exists_locallyConstant_of_fibers`,
`New.Variety.IsMayerVietorisExact`,
`New.Variety.absIntegrallyClosedSubrings.exists_valuationSubring_mem_range_comap`,
`New.Variety.absIntegrallyClosedSubrings.IsSplitting`, and
`New.Variety.absIntegrallyClosedSubrings.exists_isSplitting_isMayerVietorisExact` in
`src/Lib/Cohomology/ProperBaseChange/SubringSplitting.lean`, together with the line-chart descent
and Kummer surjectivity arguments in `src/Lib/Cohomology/ProperBaseChange/LineCharts.lean` and
multivariate Hensel lifting in `src/Lib/General/Algebra/MultivariatePolynomials.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), expressed over
TauCeti's `TauCeti.IsAbsolutelyIntegrallyClosed`, `TauCeti.HenselianLocalRing.comp_bijective`, and
`PrimeSpectrum.fiberIdempotent`.
-/

@[expose] public section

namespace TauCeti

open CategoryTheory CommRingCat Ideal _root_.IsLocalRing IsLocalization LocalSubring Polynomial
  PrimeSpectrum Subring

/-! ### Absolutely integrally closed subrings and `integralClosureAdjoin` -/

section AICSubringBasics

variable {K : Type*} [Field K] {S T U : Subring K}

/-- Every absolutely integrally closed subring of a field `K` is integrally closed in `K`. -/
theorem IsAbsolutelyIntegrallyClosed.isIntegrallyClosedIn (S : Subring K)
    [IsAbsolutelyIntegrallyClosed S] : IsIntegrallyClosedIn S K := by
  rw [isIntegrallyClosedIn_iff]
  refine ⟨S.subtype_injective, fun {x} hx ↦ ?_⟩
  obtain ⟨p, hp_monic, hp_eval⟩ := hx
  have hsplits : p.Splits := IsAbsolutelyIntegrallyClosed.splits hp_monic
  rw [Polynomial.splits_iff_exists_multiset] at hsplits
  obtain ⟨s, hs⟩ := hsplits
  have hlc : p.leadingCoeff = 1 := hp_monic.leadingCoeff
  rw [hlc, map_one, one_mul] at hs
  have h0 := congrArg (Polynomial.eval₂ (algebraMap S K) x) hs
  rw [hp_eval, Polynomial.eval₂_multiset_prod] at h0
  simp only [Multiset.map_map, Function.comp_def, Polynomial.eval₂_sub, Polynomial.eval₂_X,
    Polynomial.eval₂_C] at h0
  obtain ⟨r, _, hr⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0.symm)
  exact ⟨r, (sub_eq_zero.mp hr).symm⟩

/-- An element `a` of a subring `S` of a field `K` with `a ≠ 0` and `a⁻¹ ∈ S` is a unit of `S`. -/
theorem isUnit_of_inv_mem_subring (a : S) (ha : (a : K) ≠ 0) (hmem : (a : K)⁻¹ ∈ S) :
    IsUnit a :=
  isUnit_iff_exists_inv.mpr ⟨⟨(a : K)⁻¹, hmem⟩, Subtype.ext (mul_inv_cancel₀ ha)⟩

/-- If neither `b` nor `1 - b` is a unit of a subring `S` of a field `K`, then `t = 1 - b⁻¹`
satisfies `t ∉ S`, `t⁻¹ ∉ S`, and `b * (1 - t) = 1`. -/
theorem exists_notMem_and_inv_notMem_of_not_isUnit (b : S) (hb : ¬IsUnit b)
    (h1 : ¬IsUnit (1 - b)) :
    ∃ t : K, t ∉ S ∧ t⁻¹ ∉ S ∧ (b : K) * (1 - t) = 1 := by
  have hb0 : (b : K) ≠ 0 := fun h ↦ h1 (by simp [ZeroMemClass.coe_eq_zero.mp h])
  have h10 : 1 - (b : K) ≠ 0 := fun h ↦
    hb (by simp [show b = 1 from Subtype.ext (sub_eq_zero.mp h).symm])
  refine ⟨1 - (b : K)⁻¹, fun hmem ↦ hb ?_, fun hmem ↦ h1 ?_, by simp [hb0]⟩
  · exact isUnit_of_inv_mem_subring b hb0 (by simpa using S.sub_mem S.one_mem hmem)
  · have hinv : (1 - (b : K))⁻¹ = 1 - (1 - (b : K)⁻¹)⁻¹ := by
      have h10' : (b : K) - 1 ≠ 0 := fun h ↦ h10 (by linear_combination -h)
      have hne : 1 - (b : K)⁻¹ = ((b : K) - 1) / (b : K) := by field_simp [hb0]
      rw [hne, inv_div]
      field_simp [hb0, h10, h10']
      ring
    have hinv_mem : (1 - (b : K))⁻¹ ∈ S := by
      simpa only [hinv] using S.sub_mem S.one_mem hmem
    exact isUnit_of_inv_mem_subring (1 - b) h10 hinv_mem

/-- **Splitting dichotomy for non-valuation absolutely integrally closed subrings.** Let `S` be an
absolutely integrally closed subring of `K` that is not a valuation ring of `K`, and let `I` be an
ideal of `S`. Then there is `t ∈ K` with `t ∉ S` and `t⁻¹ ∉ S` such that either `b * (1 - t) = 1`
for some `b : S` satisfying `b * (b - 1) ∈ I ∨ ∀ r ∈ I, ∃ ε : S, ε + r * ε ^ 2 = 1`, or `S` is a
local ring. -/
theorem IsAbsolutelyIntegrallyClosed.exists_notMem_and_inv_notMem
    [hS : IsAbsolutelyIntegrallyClosed S] (I : Ideal S) (hnot : ¬∀ x : K, x ∈ S ∨ x⁻¹ ∈ S) :
    ∃ t : K, t ∉ S ∧ t⁻¹ ∉ S ∧
      ((∃ b : S, (b : K) * (1 - t) = 1 ∧
          (b * (b - 1) ∈ I ∨ ∀ r ∈ I, ∃ ε : S, ε + r * ε ^ 2 = 1)) ∨
        IsLocalRing S) := by
  by_contra hnone
  have hunit : ∀ b : S, (b * (b - 1) ∈ I ∨ ∀ r ∈ I, ∃ ε : S, ε + r * ε ^ 2 = 1) →
      IsUnit b ∨ IsUnit (1 - b) := fun b hb ↦ by
    by_contra h
    push Not at h
    obtain ⟨t, ht, ht_inv, hmul⟩ := exists_notMem_and_inv_notMem_of_not_isUnit b h.1 h.2
    exact hnone ⟨t, ht, ht_inv, Or.inl ⟨b, hmul, hb⟩⟩
  have hsolve : ∀ r ∈ I, ∃ ε : S, ε + r * ε ^ 2 = 1 := fun r hr ↦ by
    let p : S[X] := X ^ 2 - X - C r
    have hp_monic : p.Monic := by
      have hdeg : (X + C r : S[X]).degree < (X ^ 2 : S[X]).degree := by
        calc (X + C r : S[X]).degree ≤ max (X : S[X]).degree (C r).degree := degree_add_le _ _
          _ ≤ 1 := max_le degree_X_le (degree_C_le.trans (by norm_num))
          _ < (X ^ 2 : S[X]).degree := by
            nontriviality S
            rw [degree_X_pow]
            norm_num
      have hp_eq : p = X ^ 2 - (X + C r) := by simp [p, sub_add_eq_sub_sub]
      rw [hp_eq]
      exact (monic_X_pow 2).sub_of_left hdeg
    have hp_deg : 0 < p.natDegree := by
      nontriviality S
      have hdeg : (X + C r : S[X]).natDegree < (X ^ 2 : S[X]).natDegree := by
        calc (X + C r : S[X]).natDegree ≤ max (X : S[X]).natDegree (C r).natDegree :=
              natDegree_add_le _ _
          _ ≤ 1 := max_le natDegree_X_le (by simp)
          _ < (X ^ 2 : S[X]).natDegree := by rw [natDegree_X_pow]; norm_num
      have hp_eq : p = X ^ 2 - (X + C r) := by simp [p, sub_add_eq_sub_sub]
      rw [hp_eq, natDegree_sub_eq_left_of_natDegree_lt hdeg, natDegree_X_pow]
      norm_num
    obtain ⟨ρ, hρ⟩ := hS.exists_root p hp_monic hp_deg
    have hprod : ρ * (ρ - 1) = r := by
      have h0 : ρ ^ 2 - ρ - r = 0 := by simpa [p, IsRoot] using hρ
      linear_combination h0
    obtain hu | hu := hunit ρ (Or.inl (by rwa [hprod]))
    · obtain ⟨ε, hε⟩ := hu.exists_right_inv
      exact ⟨ε, by linear_combination (ρ * ε - ε + 1) * hε - ε ^ 2 * hprod⟩
    · obtain ⟨ε, hε⟩ := hu.exists_right_inv
      exact ⟨ε, by linear_combination (1 - ρ * ε) * hε - ε ^ 2 * hprod⟩
  have hlocal : IsLocalRing S :=
    IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ hunit a (Or.inr hsolve)
  push Not at hnot
  obtain ⟨t, ht, ht_inv⟩ := hnot
  exact hnone ⟨t, ht, ht_inv, Or.inr hlocal⟩

/-- The integral closure in `K` of the subring `S[s]` generated by `S` and `s`. -/
def integralClosureAdjoin (S : Subring K) (s : K) : Subring K :=
  (integralClosure ↥(S ⊔ Subring.closure {s}) K).toSubring

/-- For a subring `U` of `K` that is integrally closed in `K`, `integralClosureAdjoin S s ≤ U`
if and only if `S ≤ U` and `s ∈ U`. -/
theorem integralClosureAdjoin_le_iff {s : K} [IsIntegrallyClosedIn U K] :
    integralClosureAdjoin S s ≤ U ↔ S ≤ U ∧ s ∈ U := by
  refine Subring.integralClosure_subring_le_iff.trans (sup_le_iff.trans ?_)
  rw [Subring.closure_le, Set.singleton_subset_iff, SetLike.mem_coe]

/-- In an algebraically closed field `K`, `integralClosureAdjoin S s` is absolutely integrally
closed. -/
instance isAbsolutelyIntegrallyClosed_integralClosureAdjoin [IsAlgClosed K] (S : Subring K)
    (s : K) : IsAbsolutelyIntegrallyClosed (integralClosureAdjoin S s) := by
  have : IsAbsolutelyIntegrallyClosed K :=
    isAbsolutelyIntegrallyClosed_iff_isAlgClosed.mpr inferInstance
  exact inferInstanceAs
    (IsAbsolutelyIntegrallyClosed (integralClosure ↥(S ⊔ Subring.closure {s}) K))

/-- `S` is contained in `integralClosureAdjoin S s`. -/
theorem le_integralClosureAdjoin (S : Subring K) (s : K) :
    S ≤ integralClosureAdjoin S s :=
  fun x hx ↦ (integralClosure ↥(S ⊔ Subring.closure {s}) K).algebraMap_mem
    ⟨x, (le_sup_left : S ≤ S ⊔ Subring.closure {s}) hx⟩

/-- `s` belongs to `integralClosureAdjoin S s`. -/
theorem mem_integralClosureAdjoin (S : Subring K) (s : K) :
    s ∈ integralClosureAdjoin S s :=
  (integralClosure ↥(S ⊔ Subring.closure {s}) K).algebraMap_mem
    ⟨s, (le_sup_right : Subring.closure {s} ≤ S ⊔ Subring.closure {s})
      (Subring.subset_closure rfl)⟩

/-- Let `S ≤ T` be subrings of `K` with `S` absolutely integrally closed, and let `y ∈ T` be the
inverse of `x : S`. If `T` lies in every absolutely integrally closed subring containing `S` and
`y`, then `T` is `Localization.Away x` for the inclusion algebra structure. -/
theorem IsAbsolutelyIntegrallyClosed.isLocalization_away {hST : S ≤ T}
    [IsAbsolutelyIntegrallyClosed S] (x : S) {y : K} (hy : y ∈ T) (hinv : (x : K) * y = 1)
    (hmin : ∀ {U : Subring K}, IsAbsolutelyIntegrallyClosed U → S ≤ U → y ∈ U → T ≤ U) :
    @IsLocalization.Away S _ x T _ (Subring.inclusion hST).toAlgebra := by
  let : Algebra S T := (Subring.inclusion hST).toAlgebra
  have hx_unit : IsUnit (S.subtype x) := isUnit_iff_exists_inv.mpr ⟨y, hinv⟩
  let φ : Localization.Away x →+* K := IsLocalization.Away.lift x hx_unit
  have hφ_alg : ∀ r : S, φ (algebraMap S (Localization.Away x) r) = r :=
    IsLocalization.Away.lift_eq x hx_unit
  have hφ_inv : φ (IsLocalization.Away.invSelf x) = y := by
    rw [eq_inv_of_mul_eq_one_right hinv, ← hφ_alg]
    exact eq_inv_of_mul_eq_one_right (by rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one])
  have : IsAbsolutelyIntegrallyClosed (Localization.Away x) :=
    IsAbsolutelyIntegrallyClosed.of_isLocalization (Submonoid.powers x)
  have hclosed : IsAbsolutelyIntegrallyClosed φ.range :=
    IsAbsolutelyIntegrallyClosed.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have hle : T ≤ φ.range :=
    hmin hclosed (fun r hr ↦ ⟨_, hφ_alg ⟨r, hr⟩⟩) ⟨IsLocalization.Away.invSelf x, hφ_inv⟩
  refine IsLocalization.Away.mk x (isUnit_iff_exists_inv.mpr ⟨⟨y, hy⟩, Subtype.ext hinv⟩)
    (fun z ↦ ?_) (fun a b hab ↦ ?_)
  · obtain ⟨u, hu⟩ : ∃ u : Localization.Away x, φ u = z := hle z.property
    obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj x u
    have hclear : (z : K) * (x : K) ^ n = r := by
      rw [← hu, ← hφ_alg x, ← map_pow, ← map_mul, hr, hφ_alg]
    exact ⟨n, r, Subtype.ext hclear⟩
  · exact ⟨0, by rw [Subring.inclusion_injective hST hab]⟩

/-- If `S` is an absolutely integrally closed subring of `K` and `b * (1 - t) = 1` for `b : S` and
`t : K`, then `integralClosureAdjoin S t` is the localization of `S` away from `b`. -/
theorem IsAbsolutelyIntegrallyClosed.isLocalization_away_integralClosureAdjoin
    [IsAbsolutelyIntegrallyClosed S] {t : K} (b : S) (hb : (b : K) * (1 - t) = 1) :
    @IsLocalization.Away S _ b (integralClosureAdjoin S t) _
      (Subring.inclusion (le_integralClosureAdjoin S t)).toAlgebra := by
  refine IsAbsolutelyIntegrallyClosed.isLocalization_away (hST := le_integralClosureAdjoin S t) b
    (sub_mem (one_mem _) (mem_integralClosureAdjoin S t)) hb fun {U} hU hSU hmem ↦ ?_
  have : IsIntegrallyClosedIn U K := IsAbsolutelyIntegrallyClosed.isIntegrallyClosedIn U
  exact integralClosureAdjoin_le_iff.mpr ⟨hSU, by simpa using sub_mem (one_mem U) hmem⟩

/-- If `S` is an absolutely integrally closed subring of `K` and `b * (1 - t) = 1` for `b : S` and
`t : K` with `t ≠ 0`, then `integralClosureAdjoin S t⁻¹` is the localization of `S` away from
`1 - b`. -/
theorem IsAbsolutelyIntegrallyClosed.isLocalization_away_integralClosureAdjoin_inv
    [IsAbsolutelyIntegrallyClosed S] {t : K} (ht : t ≠ 0) (b : S) (hb : (b : K) * (1 - t) = 1) :
    @IsLocalization.Away S _ (1 - b) (integralClosureAdjoin S t⁻¹) _
      (Subring.inclusion (le_integralClosureAdjoin S t⁻¹)).toAlgebra := by
  have h1b : ((1 - b : S) : K) * (1 - t⁻¹) = 1 := by
    have ht1 : 1 - t ≠ 0 := fun h ↦ by simp [h] at hb
    have hbK : (b : K) = (1 - t)⁻¹ := eq_inv_of_mul_eq_one_left hb
    push_cast
    rw [hbK]
    field_simp [ht, ht1]
    ring
  exact IsAbsolutelyIntegrallyClosed.isLocalization_away_integralClosureAdjoin (1 - b) h1b

/-- For an algebraically closed field `K`, a subring `S ≤ K`, and `t : K` with `t ≠ 0`, the join
`integralClosureAdjoin S t ⊔ integralClosureAdjoin S t⁻¹` is the localization of
`integralClosureAdjoin S t` away from `t`. -/
theorem isLocalization_away_sup_integralClosureAdjoin_left [IsAlgClosed K] (S : Subring K) {t : K}
    (ht : t ≠ 0) :
    @IsLocalization.Away (integralClosureAdjoin S t) _ ⟨t, mem_integralClosureAdjoin S t⟩
      ↥(integralClosureAdjoin S t ⊔ integralClosureAdjoin S t⁻¹) _
      (Subring.inclusion le_sup_left).toAlgebra := by
  refine IsAbsolutelyIntegrallyClosed.isLocalization_away (hST := le_sup_left)
    ⟨t, mem_integralClosureAdjoin S t⟩
    ((le_sup_right : integralClosureAdjoin S t⁻¹ ≤
      integralClosureAdjoin S t ⊔ integralClosureAdjoin S t⁻¹) (mem_integralClosureAdjoin S t⁻¹))
    (mul_inv_cancel₀ ht) fun {U} hU hS₁U htinv ↦ ?_
  have : IsIntegrallyClosedIn U K := IsAbsolutelyIntegrallyClosed.isIntegrallyClosedIn U
  exact sup_le hS₁U (integralClosureAdjoin_le_iff.mpr
    ⟨(le_integralClosureAdjoin S t).trans hS₁U, htinv⟩)

/-- For an algebraically closed field `K`, a subring `S ≤ K`, and `t : K` with `t ≠ 0`, the join
`integralClosureAdjoin S t ⊔ integralClosureAdjoin S t⁻¹` is the localization of
`integralClosureAdjoin S t⁻¹` away from `t⁻¹`. -/
theorem isLocalization_away_sup_integralClosureAdjoin_right [IsAlgClosed K] (S : Subring K) {t : K}
    (ht : t ≠ 0) :
    @IsLocalization.Away (integralClosureAdjoin S t⁻¹) _ ⟨t⁻¹, mem_integralClosureAdjoin S t⁻¹⟩
      ↥(integralClosureAdjoin S t ⊔ integralClosureAdjoin S t⁻¹) _
      (Subring.inclusion le_sup_right).toAlgebra := by
  refine IsAbsolutelyIntegrallyClosed.isLocalization_away (hST := le_sup_right)
    ⟨t⁻¹, mem_integralClosureAdjoin S t⁻¹⟩
    ((le_sup_left : integralClosureAdjoin S t ≤
      integralClosureAdjoin S t ⊔ integralClosureAdjoin S t⁻¹) (mem_integralClosureAdjoin S t))
    (inv_mul_cancel₀ ht) fun {U} hU hS₂U htmem ↦ ?_
  have : IsIntegrallyClosedIn U K := IsAbsolutelyIntegrallyClosed.isIntegrallyClosedIn U
  exact sup_le (integralClosureAdjoin_le_iff.mpr
    ⟨(le_integralClosureAdjoin S t⁻¹).trans hS₂U, htmem⟩) hS₂U

/-- For an algebraically closed field `K`, a subring `S ≤ K`, and `t : K` with `t ≠ 0`, the join
`integralClosureAdjoin S t ⊔ integralClosureAdjoin S t⁻¹` is absolutely integrally closed. -/
theorem isAbsolutelyIntegrallyClosed_sup_integralClosureAdjoin [IsAlgClosed K] (S : Subring K)
    {t : K} (ht : t ≠ 0) :
    IsAbsolutelyIntegrallyClosed ↥(integralClosureAdjoin S t ⊔ integralClosureAdjoin S t⁻¹) := by
  let : Algebra (integralClosureAdjoin S t)
      ↥(integralClosureAdjoin S t ⊔ integralClosureAdjoin S t⁻¹) :=
    (Subring.inclusion le_sup_left).toAlgebra
  have : IsLocalization.Away (⟨t, mem_integralClosureAdjoin S t⟩ : integralClosureAdjoin S t)
      ↥(integralClosureAdjoin S t ⊔ integralClosureAdjoin S t⁻¹) :=
    isLocalization_away_sup_integralClosureAdjoin_left S ht
  exact IsAbsolutelyIntegrallyClosed.of_isLocalization
    (Submonoid.powers (⟨t, mem_integralClosureAdjoin S t⟩ : integralClosureAdjoin S t))

/-- If `S` is an absolutely integrally closed subring of `K` and `b * (1 - t) = 1` for `b : S` and
`t : K` with `t ≠ 0`, then `integralClosureAdjoin S t ⊔ integralClosureAdjoin S t⁻¹` is the
localization of `S` away from `b * (1 - b)`. -/
theorem IsAbsolutelyIntegrallyClosed.isLocalization_away_sup_integralClosureAdjoin
    [IsAbsolutelyIntegrallyClosed S] {t : K} (ht : t ≠ 0) (b : S) (hb : (b : K) * (1 - t) = 1) :
    @IsLocalization.Away S _ (b * (1 - b))
      ↥(integralClosureAdjoin S t ⊔ integralClosureAdjoin S t⁻¹) _
      (Subring.inclusion ((le_integralClosureAdjoin S t).trans le_sup_left)).toAlgebra := by
  have h1b : ((1 - b : S) : K) * (1 - t⁻¹) = 1 := by
    have ht1 : 1 - t ≠ 0 := fun h ↦ by simp [h] at hb
    have hbK : (b : K) = (1 - t)⁻¹ := eq_inv_of_mul_eq_one_left hb
    push_cast
    rw [hbK]
    field_simp [ht, ht1]
    ring
  have hmem : (1 - t) * (1 - t⁻¹) ∈ integralClosureAdjoin S t ⊔ integralClosureAdjoin S t⁻¹ :=
    mul_mem
      ((le_sup_left : integralClosureAdjoin S t ≤
        integralClosureAdjoin S t ⊔ integralClosureAdjoin S t⁻¹)
        (sub_mem (one_mem _) (mem_integralClosureAdjoin S t)))
      ((le_sup_right : integralClosureAdjoin S t⁻¹ ≤
        integralClosureAdjoin S t ⊔ integralClosureAdjoin S t⁻¹)
        (sub_mem (one_mem _) (mem_integralClosureAdjoin S t⁻¹)))
  have hinv : ((b * (1 - b) : S) : K) * ((1 - t) * (1 - t⁻¹)) = 1 := by
    rw [Subring.coe_mul]
    calc (b : K) * ((1 - b : S) : K) * ((1 - t) * (1 - t⁻¹))
        = ((b : K) * (1 - t)) * (((1 - b : S) : K) * (1 - t⁻¹)) := by ring
      _ = 1 := by rw [hb, h1b, mul_one]
  refine IsAbsolutelyIntegrallyClosed.isLocalization_away
    (hST := (le_integralClosureAdjoin S t).trans le_sup_left) (b * (1 - b)) hmem hinv
    fun {U} hU hSU hprod ↦ ?_
  have : IsIntegrallyClosedIn U K := IsAbsolutelyIntegrallyClosed.isIntegrallyClosedIn U
  have h1t : 1 - t ∈ U := by
    have heq : 1 - t = ((1 - b : S) : K) * ((1 - t) * (1 - t⁻¹)) := by
      calc 1 - t = (1 - t) * (((1 - b : S) : K) * (1 - t⁻¹)) := by rw [h1b, mul_one]
        _ = ((1 - b : S) : K) * ((1 - t) * (1 - t⁻¹)) := by ring
    rw [heq]
    exact U.mul_mem (hSU (1 - b).property) hprod
  have h1tinv : 1 - t⁻¹ ∈ U := by
    have heq : 1 - t⁻¹ = (b : K) * ((1 - t) * (1 - t⁻¹)) := by
      calc 1 - t⁻¹ = ((b : K) * (1 - t)) * (1 - t⁻¹) := by rw [hb, one_mul]
        _ = (b : K) * ((1 - t) * (1 - t⁻¹)) := by ring
    rw [heq]
    exact U.mul_mem (hSU b.property) hprod
  exact sup_le (integralClosureAdjoin_le_iff.mpr ⟨hSU, by simpa using U.sub_mem U.one_mem h1t⟩)
    (integralClosureAdjoin_le_iff.mpr ⟨hSU, by simpa using U.sub_mem U.one_mem h1tinv⟩)

/-- If `S ≤ T` are subrings of `K` and `T ≤ integralClosureAdjoin S s ⊔ integralClosureAdjoin S t`
for `s, t : T`, then every element of `T` is integral over `S[s, t]`. -/
theorem isIntegral_adjoin_pair_of_le_sup {hST : S ≤ T} (s t : T)
    (hT : T ≤ integralClosureAdjoin S (s : K) ⊔ integralClosureAdjoin S (t : K)) (x : T) :
    letI : Algebra S T := (Subring.inclusion hST).toAlgebra
    IsIntegral (Algebra.adjoin S ({s, t} : Set T)) x := by
  let : Algebra S T := (Subring.inclusion hST).toAlgebra
  let L : Subalgebra S T := Algebra.adjoin S ({s, t} : Set T)
  let : Algebra L K := ((T.subtype).comp L.val).toAlgebra
  have : IsScalarTower L T K := IsScalarTower.of_algebraMap_eq' rfl
  let N : Subalgebra L K := integralClosure L K
  have hS_le_N : S ≤ N.toSubring := fun b hb ↦ N.algebraMap_mem (algebraMap S L ⟨b, hb⟩)
  have hle_N : ∀ u : T, u ∈ L → integralClosureAdjoin S (u : K) ≤ N.toSubring := fun u hu ↦ by
    have : IsIntegrallyClosedIn N.toSubring K :=
      inferInstanceAs (IsIntegrallyClosedIn (integralClosure L K) K)
    exact integralClosureAdjoin_le_iff.mpr ⟨hS_le_N, N.algebraMap_mem ⟨u, hu⟩⟩
  have hsup : integralClosureAdjoin S (s : K) ⊔ integralClosureAdjoin S (t : K) ≤ N.toSubring :=
    sup_le (hle_N s (Algebra.subset_adjoin (by simp))) (hle_N t (Algebra.subset_adjoin (by simp)))
  obtain ⟨p, hp, hpeval⟩ : IsIntegral L (T.subtype x) := hsup (hT x.property)
  refine ⟨p, hp, T.subtype_injective ?_⟩
  rw [map_zero, Polynomial.hom_eval₂]
  exact hpeval

/-- If `S₁ ⊓ S₂ = S` for subrings `S ≤ S₁, S₂ ≤ T` of `K`, then any pair `(x, y) : S₁ × S₂`
whose components agree in `T` lies in the diagonal image of `S`. -/
theorem mem_range_inclusion_prod_of_inf_eq {S₁ S₂ : Subring K} (h₁ : S ≤ S₁) (h₂ : S ≤ S₂)
    (h₁T : S₁ ≤ T) (h₂T : S₂ ≤ T) (hinf : S₁ ⊓ S₂ = S) (x : S₁) (y : S₂)
    (hxy : Subring.inclusion h₁T x = Subring.inclusion h₂T y) :
    ∃ a : S, Subring.inclusion h₁ a = x ∧ Subring.inclusion h₂ a = y := by
  have hval : (x : K) = y := congrArg Subtype.val hxy
  have hx : (x : K) ∈ S := hinf.le ⟨x.property, hval ▸ y.property⟩
  exact ⟨⟨x, hx⟩, Subtype.ext rfl, Subtype.ext hval⟩

end AICSubringBasics

/-! ### Gluing locally constant functions and Mayer–Vietoris exactness -/

section GluingAndMayerVietoris

/-- If the images of `f₁ : X₁ → X` and `f₂ : X₂ → X` cover `X`, then locally constant functions
`x` on `X₁` and `y` on `X₂` glue to a locally constant function on `X` provided every fiber pair
`(x ⁻¹' {c}, y ⁻¹' {c})` is the preimage of a single open set `W ⊆ X`. -/
theorem exists_locallyConstant_of_fibers {X X₁ X₂ Z : Type*} [TopologicalSpace X]
    [TopologicalSpace X₁] [TopologicalSpace X₂] {f₁ : X₁ → X} {f₂ : X₂ → X}
    (hcover : ∀ p : X, p ∈ Set.range f₁ ∨ p ∈ Set.range f₂)
    (x : LocallyConstant X₁ Z) (y : LocallyConstant X₂ Z)
    (hfiber : ∀ c : Z, ∃ W : Set X, IsOpen W ∧ x ⁻¹' {c} = f₁ ⁻¹' W ∧ y ⁻¹' {c} = f₂ ⁻¹' W) :
    ∃ f : LocallyConstant X Z, (∀ p : X₁, f (f₁ p) = x p) ∧ ∀ p : X₂, f (f₂ p) = y p := by
  choose W hW_open hWx hWy using hfiber
  have hval : ∀ p : X, ∃ c : Z, ∀ k : Z, c = k ↔ p ∈ W k := fun p ↦ by
    obtain ⟨p₁, rfl⟩ | ⟨p₂, rfl⟩ := hcover p
    · exact ⟨x p₁, fun k ↦ Set.ext_iff.mp (hWx k) p₁⟩
    · exact ⟨y p₂, fun k ↦ Set.ext_iff.mp (hWy k) p₂⟩
  choose f hf using hval
  have hfiber_eq : ∀ c : Z, f ⁻¹' {c} = W c := fun c ↦ Set.ext fun p ↦ hf p c
  have hlc : IsLocallyConstant f :=
    IsLocallyConstant.iff_isOpen_fiber.mpr fun c ↦ by simpa only [hfiber_eq] using hW_open c
  exact ⟨⟨f, hlc⟩, fun p ↦ (hf (f₁ p) (x p)).mpr ((hWx (x p)).subset rfl),
    fun p ↦ (hf (f₂ p) (y p)).mpr ((hWy (y p)).subset rfl)⟩

/-- Exactness of the Mayer–Vietoris sequence `0 → F a → F b₁ × F b₂ → F c → 0` for a functor
`F : P ⥤ AddCommGrpCat` from a preorder `P` and `a ≤ b₁ ≤ c`, `a ≤ b₂ ≤ c`. -/
structure IsMayerVietorisExact {P : Type*} [Preorder P] (F : P ⥤ AddCommGrpCat) {a b₁ b₂ c : P}
    (l₁ : a ≤ b₁) (l₂ : a ≤ b₂) (h₁ : b₁ ≤ c) (h₂ : b₂ ≤ c) : Prop where
  /-- Injectivity on the left: an element vanishing in `F b₁` and `F b₂` is zero. -/
  eq_zero (f : F.obj a) (hf₁ : F.map l₁.hom f = 0) (hf₂ : F.map l₂.hom f = 0) : f = 0
  /-- Exactness in the middle: compatible elements of `F b₁` and `F b₂` come from `F a`. -/
  exists_glue (x : F.obj b₁) (y : F.obj b₂) (hxy : F.map h₁.hom x = F.map h₂.hom y) :
    ∃ f : F.obj a, F.map l₁.hom f = x ∧ F.map l₂.hom f = y
  /-- Surjectivity on the right: every element of `F c` is a difference. -/
  exists_eq_sub (z : F.obj c) :
    ∃ (x : F.obj b₁) (y : F.obj b₂), z = F.map h₁.hom x - F.map h₂.hom y

end GluingAndMayerVietoris

/-! ### The poset of AIC subrings over `γ : D →+* K` and splittings -/

section AICSubringsPoset

variable {D : Type*} [CommRing D] {K : Type*} [Field K]

/-- In a pre-valuation ring `D`, every element of the extension `J.map ψ` of an ideal `J` along
`ψ : D →+* E` is divisible by `ψ d` for some `d ∈ J`. -/
theorem exists_map_dvd_of_mem_map_of_preValuationRing [PreValuationRing D] {E : Type*} [CommRing E]
    (J : Ideal D) (ψ : D →+* E) {x : E} (hx : x ∈ J.map ψ) : ∃ d ∈ J, ψ d ∣ x := by
  refine Submodule.span_induction ?_ ⟨0, J.zero_mem, by simp⟩ ?_ ?_ hx
  · rintro _ ⟨d, hd, rfl⟩
    exact ⟨d, hd, dvd_rfl⟩
  · rintro y z _ _ ⟨d₁, hd₁, h1⟩ ⟨d₂, hd₂, h2⟩
    obtain h12 | h21 := ValuationRing.dvd_total d₁ d₂
    · exact ⟨d₁, hd₁, dvd_add h1 ((map_dvd ψ h12).trans h2)⟩
    · exact ⟨d₂, hd₂, dvd_add ((map_dvd ψ h21).trans h1) h2⟩
  · rintro r y _ ⟨d, hd, hy⟩
    exact ⟨d, hd, dvd_mul_of_dvd_right hy r⟩

/-- The set of absolutely integrally closed subrings of `K` containing the image of `γ : D →+* K`.
-/
def aicSubrings (γ : D →+* K) : Set (Subring K) :=
  {B : Subring K | γ.range ≤ B ∧ IsAbsolutelyIntegrallyClosed B}

namespace aicSubrings

variable {γ : D →+* K}

/-- Every member of `aicSubrings γ` contains `γ.range`. -/
theorem range_le (B : aicSubrings γ) : γ.range ≤ B.val :=
  B.property.1

/-- Every member of `aicSubrings γ` is absolutely integrally closed. -/
instance isAbsolutelyIntegrallyClosed (B : aicSubrings γ) :
    IsAbsolutelyIntegrallyClosed B.val :=
  B.property.2

/-- The corestriction of `γ : D →+* K` to a member `B` of `aicSubrings γ`. -/
def toRingHom (B : aicSubrings γ) : D →+* B.val :=
  γ.codRestrict B.val fun d ↦ B.property.1 ⟨d, rfl⟩

/-- The extended ideal `J B` of an ideal `J` of `D` along `toRingHom B : D →+* B`. -/
abbrev extendedIdeal (J : Ideal D) (B : aicSubrings γ) : Ideal B.val :=
  J.map (toRingHom B)

/-- Extending `J B` along the inclusion `B ≤ B'` produces `J B'`. -/
theorem map_extendedIdeal (J : Ideal D) {B B' : aicSubrings γ} (hle : B ≤ B') :
    (extendedIdeal J B).map (Subring.inclusion hle) = extendedIdeal J B' :=
  J.map_map (toRingHom B) (Subring.inclusion hle)

/-- Over a pre-valuation ring `D`, any element in `(J B).map ψ` is divisible by `ψ i` for some
`i ∈ J B`. -/
theorem exists_mem_extendedIdeal_dvd [PreValuationRing D] (J : Ideal D) (B : aicSubrings γ)
    {E : Type*} [CommRing E] (ψ : B.val →+* E) {x : E} (hx : x ∈ (extendedIdeal J B).map ψ) :
    ∃ i ∈ extendedIdeal J B, ψ i ∣ x := by
  obtain ⟨d, hd, hdx⟩ :=
    exists_map_dvd_of_mem_map_of_preValuationRing J (ψ.comp (toRingHom B))
      ((J.map_map (toRingHom B) ψ).le hx)
  exact ⟨toRingHom B d, Ideal.mem_map_of_mem _ hd, hdx⟩

/-- If `ℓ : ℕ` is a unit in `D`, then it is a unit in every `B ∈ aicSubrings γ`. -/
theorem isUnit_natCast_of_isUnit {ℓ : ℕ} (hℓ : IsUnit (ℓ : D)) (B : aicSubrings γ) :
    IsUnit (ℓ : B.val) := by
  simpa using hℓ.map (toRingHom B)

/-- The quotient ring homomorphism `B / J B →+* B' / J B'` induced by an inclusion `B ≤ B'`. -/
def quotientMap (J : Ideal D) {B B' : aicSubrings γ} (hle : B ≤ B') :
    B.val ⧸ extendedIdeal J B →+* B'.val ⧸ extendedIdeal J B' :=
  Ideal.Quotient.lift (extendedIdeal J B)
    ((Ideal.Quotient.mk (extendedIdeal J B')).comp (Subring.inclusion hle))
    fun x hx ↦ by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, ← map_extendedIdeal J hle]
      exact Ideal.mem_map_of_mem _ hx

/-- The quotient map sends the class of `x : B` to the class of `x` in `B'`. -/
theorem quotientMap_mk (J : Ideal D) {B B' : aicSubrings γ} (hle : B ≤ B') (x : B.val) :
    quotientMap J hle (Ideal.Quotient.mk (extendedIdeal J B) x) =
      Ideal.Quotient.mk (extendedIdeal J B') (Subring.inclusion hle x) :=
  rfl

/-- The functor `B ↦ B / J B` on `aicSubrings γ`, ordered by inclusion. -/
def quotientFunctor (J : Ideal D) (γ : D →+* K) : aicSubrings γ ⥤ CommRingCat where
  obj B := CommRingCat.of (B.val ⧸ extendedIdeal J B)
  map {B B'} l := CommRingCat.ofHom (quotientMap J l.le)
  map_id B := by
    ext ⟨x⟩
    rfl
  map_comp {B B' B''} f g := by
    ext ⟨x⟩
    rfl

/-- Every prime `p` of `B / J B` lifts to `Spec (B' / J B')` for every `B' ∈ aicSubrings γ` with
`B ≤ B' ≤ V`, for a suitable valuation subring `V` of `K` containing `B`. -/
theorem exists_valuationSubring_mem_range_comap (J : Ideal D) (B : aicSubrings γ)
    (p : PrimeSpectrum (B.val ⧸ extendedIdeal J B)) :
    ∃ V : ValuationSubring K, B.val ≤ V.toSubring ∧
      ∀ (B' : aicSubrings γ) (hle : B ≤ B'), B'.val ≤ V.toSubring →
        p ∈ Set.range (PrimeSpectrum.comap (quotientMap J hle)) := by
  let q : PrimeSpectrum B.val := p.comap (Ideal.Quotient.mk (extendedIdeal J B))
  obtain ⟨V, hV_le⟩ := (LocalSubring.ofPrime B.val q.asIdeal).exists_le_valuationSubring
  obtain ⟨hV, _⟩ := LocalSubring.le_def.mp hV_le
  have hBV : B.val ≤ V.toSubring := (LocalSubring.le_ofPrime B.val q.asIdeal).trans hV
  have hcentre : ∀ a : B.val, (⟨a, hBV a.property⟩ : V) ∈ maximalIdeal V ↔ a ∈ q.asIdeal := fun a ↦
    (IsLocalRing.mem_maximalIdeal _).trans <|
      (not_congr (isUnit_map_iff (Subring.inclusion hV) _)).trans <|
        (IsLocalRing.mem_maximalIdeal _).symm.trans
          (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q.asIdeal a)
  refine ⟨V, hBV, fun B' hle hB'V ↦ ?_⟩
  have hJ : extendedIdeal J B' ≤ (maximalIdeal V).comap (Subring.inclusion hB'V) := by
    refine Ideal.map_le_of_le_comap fun d hd ↦ ?_
    have hq : toRingHom B d ∈ q.asIdeal := by
      change Ideal.Quotient.mk (extendedIdeal J B) (toRingHom B d) ∈ p.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hd)]
      exact p.asIdeal.zero_mem
    exact (hcentre _).mpr hq
  let ψ : B'.val ⧸ extendedIdeal J B' →+* V ⧸ maximalIdeal V :=
    Ideal.Quotient.lift (extendedIdeal J B')
      ((Ideal.Quotient.mk (maximalIdeal V)).comp (Subring.inclusion hB'V))
      fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hJ hx)
  let : Field (V ⧸ maximalIdeal V) := Ideal.Quotient.field (maximalIdeal V)
  refine ⟨PrimeSpectrum.comap ψ ⟨⊥, (Ideal.bot_isMaximal (K := V ⧸ maximalIdeal V)).isPrime⟩, ?_⟩
  ext ⟨a⟩
  change Ideal.Quotient.mk (maximalIdeal V) ⟨a, hBV a.property⟩ = 0 ↔ a ∈ q.asIdeal
  exact Ideal.Quotient.eq_zero_iff_mem.trans (hcentre a)

/-- A **splitting** of `B ∈ aicSubrings γ` into strictly larger `B₁, B₂ ∈ aicSubrings γ` generating
`B₃`: every valuation subring of `K` containing `B` contains `B₁` or `B₂`. -/
structure IsSplitting (B B₁ B₂ B₃ : aicSubrings γ) : Prop where
  /-- `B₁` is strictly larger than `B`. -/
  lt_left : B < B₁
  /-- `B₂` is strictly larger than `B`. -/
  lt_right : B < B₂
  /-- `B₃` is generated by `B₁` and `B₂`. -/
  eq_sup : B₃.val = B₁.val ⊔ B₂.val
  /-- Every valuation subring of `K` containing `B` contains `B₁` or `B₂`. -/
  le_or_le (V : ValuationSubring K) (hV : B.val ≤ V.toSubring) :
    B₁.val ≤ V.toSubring ∨ B₂.val ≤ V.toSubring

namespace IsSplitting

variable {B B₁ B₂ B₃ : aicSubrings γ}

/-- The left chart `B₁` is contained in `B₃`. -/
theorem left_le (h : IsSplitting B B₁ B₂ B₃) : B₁ ≤ B₃ :=
  Subtype.coe_le_coe.mp (le_sup_left.trans h.eq_sup.ge)

/-- The right chart `B₂` is contained in `B₃`. -/
theorem right_le (h : IsSplitting B B₁ B₂ B₃) : B₂ ≤ B₃ :=
  Subtype.coe_le_coe.mp (le_sup_right.trans h.eq_sup.ge)

/-- For a splitting `B` into `B₁` and `B₂`, the intersection `B₁ ⊓ B₂` equals `B`. -/
theorem inf_eq (h : IsSplitting B B₁ B₂ B₃) : B₁.val ⊓ B₂.val = B.val := by
  have : IsIntegrallyClosedIn B.val K := IsAbsolutelyIntegrallyClosed.isIntegrallyClosedIn B.val
  refine le_antisymm ?_ (le_inf h.lt_left.le h.lt_right.le)
  refine (le_iInf fun ⟨V, hBV⟩ ↦ ?_).trans Subring.eq_iInf_of_isIntegrallyClosedIn.ge
  exact (h.le_or_le V hBV).elim inf_le_of_left_le inf_le_of_right_le

/-- The spectra `Spec (B₁ / J B₁)` and `Spec (B₂ / J B₂)` cover `Spec (B / J B)`. -/
theorem mem_range_comap_or (J : Ideal D) (h : IsSplitting B B₁ B₂ B₃)
    (p : PrimeSpectrum (B.val ⧸ extendedIdeal J B)) :
    p ∈ Set.range (PrimeSpectrum.comap (quotientMap J h.lt_left.le)) ∨
      p ∈ Set.range (PrimeSpectrum.comap (quotientMap J h.lt_right.le)) := by
  obtain ⟨V, hBV, hrange⟩ := exists_valuationSubring_mem_range_comap J B p
  exact (h.le_or_le V hBV).imp (hrange B₁ h.lt_left.le) (hrange B₂ h.lt_right.le)

/-- A locally constant function on `Spec (B / J B)` whose pull-backs to `Spec (B₁ / J B₁)` and
`Spec (B₂ / J B₂)` both vanish is zero. -/
theorem eq_zero_of_map_eq_zero {Λ : Type*} [Zero Λ] (J : Ideal D) (h : IsSplitting B B₁ B₂ B₃)
    (f : LocallyConstant (PrimeSpectrum (B.val ⧸ extendedIdeal J B)) Λ)
    (hf₁ : f.comap ⟨PrimeSpectrum.comap (quotientMap J h.lt_left.le),
      PrimeSpectrum.continuous_comap _⟩ = 0)
    (hf₂ : f.comap ⟨PrimeSpectrum.comap (quotientMap J h.lt_right.le),
      PrimeSpectrum.continuous_comap _⟩ = 0) :
    f = 0 := by
  refine LocallyConstant.ext fun p ↦ ?_
  obtain ⟨p₁, rfl⟩ | ⟨p₂, rfl⟩ := h.mem_range_comap_or J p
  · exact LocallyConstant.congr_fun hf₁ p₁
  · exact LocallyConstant.congr_fun hf₂ p₂

end IsSplitting

/-- If `t ∈ K` satisfies `t ∉ B` and `t⁻¹ ∉ B`, then any supplied `B₁, B₂, B₃ ∈ aicSubrings γ`
with `B₁ = integralClosureAdjoin B t`, `B₂ = integralClosureAdjoin B t⁻¹`, and `B₃ = B₁ ⊔ B₂` form
a splitting of `B`. -/
theorem isSplitting_of_integralClosureAdjoin {B B₁ B₂ B₃ : aicSubrings γ}
    {t : K} (ht : t ∉ B.val) (ht_inv : t⁻¹ ∉ B.val)
    (hB₁ : B₁.val = integralClosureAdjoin B.val t)
    (hB₂ : B₂.val = integralClosureAdjoin B.val t⁻¹)
    (hB₃ : B₃.val = B₁.val ⊔ B₂.val) :
    IsSplitting B B₁ B₂ B₃ := by
  have hlt : ∀ {s : K} {B' : aicSubrings γ}, s ∉ B.val → B'.val = integralClosureAdjoin B.val s →
      B < B' := fun {s B'} hs hB' ↦ by
    rw [← Subtype.coe_lt_coe, hB', lt_iff_le_not_ge]
    refine ⟨le_integralClosureAdjoin B.val s,
      fun hle ↦ hs (hle (mem_integralClosureAdjoin B.val s))⟩
  refine ⟨hlt ht hB₁, hlt ht_inv hB₂, hB₃, fun V hV ↦ ?_⟩
  have : IsIntegrallyClosedIn V.toSubring K := inferInstanceAs (IsIntegrallyClosedIn V K)
  rw [hB₁, hB₂, integralClosureAdjoin_le_iff, integralClosureAdjoin_le_iff]
  exact (V.mem_or_inv_mem t).imp (And.intro hV) (And.intro hV)

/-- The chart `integralClosureAdjoin B s` as an element of `aicSubrings γ`. -/
def adjoinChart [IsAlgClosed K] (B : aicSubrings γ) (s : K) : aicSubrings γ :=
  ⟨integralClosureAdjoin B.val s, (range_le B).trans (le_integralClosureAdjoin B.val s),
    inferInstance⟩

/-- The overlap chart `integralClosureAdjoin B t ⊔ integralClosureAdjoin B t⁻¹` as an element of
`aicSubrings γ`, for `t ≠ 0`, proved absolutely integrally closed as a localization of either
chart. -/
def overlapChart [IsAlgClosed K] (B : aicSubrings γ) {t : K} (ht : t ≠ 0) : aicSubrings γ :=
  ⟨integralClosureAdjoin B.val t ⊔ integralClosureAdjoin B.val t⁻¹,
    (range_le B).trans ((le_integralClosureAdjoin B.val t).trans le_sup_left),
    isAbsolutelyIntegrallyClosed_sup_integralClosureAdjoin B.val ht⟩

/-- Given `B ∈ aicSubrings γ` and `t ∈ K` with `t ∉ B` and `t⁻¹ ∉ B`, the constructed reciprocal
adjunction charts `adjoinChart B t`, `adjoinChart B t⁻¹`, and `overlapChart B` form a splitting of
`B`. -/
theorem isSplitting_adjoinChart [IsAlgClosed K] (B : aicSubrings γ) {t : K}
    (ht : t ∉ B.val) (ht_inv : t⁻¹ ∉ B.val) :
    IsSplitting B (adjoinChart B t) (adjoinChart B t⁻¹)
      (overlapChart B (t := t) fun h0 ↦ ht (by rw [h0]; exact B.val.zero_mem)) :=
  isSplitting_of_integralClosureAdjoin ht ht_inv rfl rfl rfl

/-- If `B ≤ B'` in `aicSubrings γ` makes `B'` the localization of `B` away from `b : B`, then
`quotientMap J hle` makes `B' / J B'` the localization of `B / J B` away from the class of `b`. -/
theorem isLocalization_away_quotientMap (J : Ideal D) {B B' : aicSubrings γ} (hle : B ≤ B')
    (b : B.val)
    (hloc : @IsLocalization.Away B.val _ b B'.val _ (Subring.inclusion hle).toAlgebra) :
    @IsLocalization.Away (B.val ⧸ extendedIdeal J B) _
      (Ideal.Quotient.mk (extendedIdeal J B) b) (B'.val ⧸ extendedIdeal J B') _
      (quotientMap J hle).toAlgebra := by
  let : Algebra B.val B'.val := (Subring.inclusion hle).toAlgebra
  let : Algebra (B.val ⧸ extendedIdeal J B) (B'.val ⧸ extendedIdeal J B') :=
    (quotientMap J hle).toAlgebra
  have hunit : IsUnit (quotientMap J hle (Ideal.Quotient.mk (extendedIdeal J B) b)) := by
    rw [quotientMap_mk]
    exact (IsLocalization.Away.algebraMap_isUnit (S := B'.val) b).map
      (Ideal.Quotient.mk (extendedIdeal J B'))
  refine IsLocalization.Away.mk (Ideal.Quotient.mk (extendedIdeal J B) b) hunit
    (fun z ↦ ?_) (fun x y hxy ↦ ?_)
  · obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj b s
    refine ⟨n, Ideal.Quotient.mk (extendedIdeal J B) r, ?_⟩
    change Ideal.Quotient.mk (extendedIdeal J B') s *
        quotientMap J hle (Ideal.Quotient.mk (extendedIdeal J B) b) ^ n =
      quotientMap J hle (Ideal.Quotient.mk (extendedIdeal J B) r)
    rw [quotientMap_mk, quotientMap_mk, ← map_pow, ← map_mul]
    exact congrArg (Ideal.Quotient.mk (extendedIdeal J B')) hr
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hmem : Subring.inclusion hle (x - y) ∈
        (extendedIdeal J B).map (Subring.inclusion hle) := by
      rw [map_extendedIdeal J hle, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, sub_eq_zero]
      exact hxy
    obtain ⟨⟨⟨c, hcI⟩, ⟨_, n, rfl⟩⟩, hcx⟩ :=
      (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers b) B'.val).mp hmem
    have hcx' : algebraMap B.val B'.val (b ^ n * (x - y)) = algebraMap B.val B'.val c := by
      rw [map_mul, mul_comm]
      exact hcx
    obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
      IsLocalization.exists_of_eq (M := Submonoid.powers b) (S := B'.val) hcx'
    refine ⟨m + n, ?_⟩
    rw [← map_pow, ← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub]
    have hprod : b ^ (m + n) * (x - y) = b ^ m * c := by
      have hm' : b ^ m * (b ^ n * (x - y)) = b ^ m * c := hm
      calc b ^ (m + n) * (x - y) = b ^ m * (b ^ n * (x - y)) := by ring
        _ = b ^ m * c := hm'
    rw [hprod]
    exact (extendedIdeal J B).mul_mem_left (b ^ m) hcI

private theorem exists_isOpen_preimage_eq_of_isLocalization_away_pair {R R₁ R₂ R₃ : Type*}
    [CommRing R] [CommRing R₁] [CommRing R₂] [CommRing R₃]
    [Algebra R R₁] [Algebra R R₂] [Algebra R R₃]
    {g₁ : R₁ →+* R₃} {g₂ : R₂ →+* R₃}
    (hg₁ : g₁.comp (algebraMap R R₁) = algebraMap R R₃)
    (hg₂ : g₂.comp (algebraMap R R₂) = algebraMap R R₃)
    (r₁ r₂ : R) [IsLocalization.Away r₁ R₁] [IsLocalization.Away r₂ R₂]
    [IsLocalization.Away (r₁ * r₂) R₃]
    (X₁ : Set (PrimeSpectrum R₁)) (X₂ : Set (PrimeSpectrum R₂))
    (hX₁ : IsOpen X₁) (hX₂ : IsOpen X₂)
    (hcompat : PrimeSpectrum.comap g₁ ⁻¹' X₁ = PrimeSpectrum.comap g₂ ⁻¹' X₂) :
    ∃ W : Set (PrimeSpectrum R), IsOpen W ∧
      X₁ = PrimeSpectrum.comap (algebraMap R R₁) ⁻¹' W ∧
      X₂ = PrimeSpectrum.comap (algebraMap R R₂) ⁻¹' W := by
  have hemb₁ := PrimeSpectrum.localization_away_isOpenEmbedding R₁ r₁
  have hemb₂ := PrimeSpectrum.localization_away_isOpenEmbedding R₂ r₂
  have hrange₁ := PrimeSpectrum.localization_away_comap_range R₁ r₁
  have hrange₂ := PrimeSpectrum.localization_away_comap_range R₂ r₂
  have hrange₃ := PrimeSpectrum.localization_away_comap_range R₃ (r₁ * r₂)
  have hcross : ∀ (p₁ : PrimeSpectrum R₁) (p₂ : PrimeSpectrum R₂),
      PrimeSpectrum.comap (algebraMap R R₁) p₁ = PrimeSpectrum.comap (algebraMap R R₂) p₂ →
        (p₁ ∈ X₁ ↔ p₂ ∈ X₂) := fun p₁ p₂ hp ↦ by
    have hmem₁ : PrimeSpectrum.comap (algebraMap R R₁) p₁ ∈ (PrimeSpectrum.basicOpen r₁ : Set _) :=
      hrange₁ ▸ ⟨p₁, rfl⟩
    have hmem₂ : PrimeSpectrum.comap (algebraMap R R₁) p₁ ∈ (PrimeSpectrum.basicOpen r₂ : Set _) :=
      hrange₂ ▸ ⟨p₂, hp.symm⟩
    have hmem₃ : PrimeSpectrum.comap (algebraMap R R₁) p₁ ∈
        Set.range (PrimeSpectrum.comap (algebraMap R R₃)) := by
      rw [hrange₃]
      exact (PrimeSpectrum.comap (algebraMap R R₁) p₁).isPrime.mul_notMem hmem₁ hmem₂
    obtain ⟨p₃, hp₃⟩ := hmem₃
    have h1 : PrimeSpectrum.comap g₁ p₃ = p₁ := hemb₁.injective (by
      rw [← PrimeSpectrum.comap_comp_apply, hg₁, hp₃])
    have h2 : PrimeSpectrum.comap g₂ p₃ = p₂ := hemb₂.injective (by
      rw [← PrimeSpectrum.comap_comp_apply, hg₂, hp₃, hp])
    rw [← h1, ← h2]
    exact Set.ext_iff.mp hcompat p₃
  refine ⟨PrimeSpectrum.comap (algebraMap R R₁) '' X₁ ∪
      PrimeSpectrum.comap (algebraMap R R₂) '' X₂,
    (hemb₁.isOpenMap _ hX₁).union (hemb₂.isOpenMap _ hX₂),
    Set.ext fun p₁ ↦ ?_, Set.ext fun p₂ ↦ ?_⟩
  · refine ⟨fun hp ↦ Or.inl ⟨p₁, hp, rfl⟩, ?_⟩
    rintro (⟨q₁, hq₁, heq⟩ | ⟨q₂, hq₂, heq⟩)
    · exact hemb₁.injective heq ▸ hq₁
    · exact (hcross p₁ q₂ heq.symm).mpr hq₂
  · refine ⟨fun hp ↦ Or.inr ⟨p₂, hp, rfl⟩, ?_⟩
    rintro (⟨q₁, hq₁, heq⟩ | ⟨q₂, hq₂, heq⟩)
    · exact (hcross q₁ p₂ heq).mp hq₁
    · exact hemb₂.injective heq ▸ hq₂

/-- Open descent for the reciprocal-adjunction charts when `b * (1 - t) = 1`: open subsets of
`Spec (B₁ / J B₁)` and `Spec (B₂ / J B₂)` that agree on `Spec (B₃ / J B₃)` descend to an open
subset of `Spec (B / J B)`. -/
theorem exists_isOpen_preimage_eq_of_mul_one_sub_eq_one [IsAlgClosed K] (J : Ideal D)
    (B : aicSubrings γ) {t : K} (ht : t ∉ B.val) (ht_inv : t⁻¹ ∉ B.val) (b : B.val)
    (hb : (b : K) * (1 - t) = 1)
    (X₁ : Set (PrimeSpectrum ((adjoinChart B t).val ⧸ extendedIdeal J (adjoinChart B t))))
    (X₂ : Set (PrimeSpectrum ((adjoinChart B t⁻¹).val ⧸ extendedIdeal J (adjoinChart B t⁻¹))))
    (hX₁ : IsOpen X₁) (hX₂ : IsOpen X₂)
    (hcompat :
      PrimeSpectrum.comap (quotientMap J (isSplitting_adjoinChart B ht ht_inv).left_le) ⁻¹' X₁ =
        PrimeSpectrum.comap (quotientMap J (isSplitting_adjoinChart B ht ht_inv).right_le) ⁻¹'
          X₂) :
    ∃ W : Set (PrimeSpectrum (B.val ⧸ extendedIdeal J B)), IsOpen W ∧
      X₁ = PrimeSpectrum.comap (quotientMap J (isSplitting_adjoinChart B ht ht_inv).lt_left.le) ⁻¹'
        W ∧
      X₂ = PrimeSpectrum.comap (quotientMap J (isSplitting_adjoinChart B ht ht_inv).lt_right.le) ⁻¹'
        W := by
  have ht0 : t ≠ 0 := fun h0 ↦ ht (by rw [h0]; exact B.val.zero_mem)
  let h := isSplitting_adjoinChart B ht ht_inv
  have h13 : B ≤ overlapChart B ht0 := h.lt_left.le.trans h.left_le
  let : Algebra (B.val ⧸ extendedIdeal J B)
      ((adjoinChart B t).val ⧸ extendedIdeal J (adjoinChart B t)) :=
    (quotientMap J h.lt_left.le).toAlgebra
  let : Algebra (B.val ⧸ extendedIdeal J B)
      ((adjoinChart B t⁻¹).val ⧸ extendedIdeal J (adjoinChart B t⁻¹)) :=
    (quotientMap J h.lt_right.le).toAlgebra
  let : Algebra (B.val ⧸ extendedIdeal J B)
      ((overlapChart B ht0).val ⧸ extendedIdeal J (overlapChart B ht0)) :=
    (quotientMap J h13).toAlgebra
  have : IsLocalization.Away (Ideal.Quotient.mk (extendedIdeal J B) b)
      ((adjoinChart B t).val ⧸ extendedIdeal J (adjoinChart B t)) :=
    isLocalization_away_quotientMap J h.lt_left.le b
      (IsAbsolutelyIntegrallyClosed.isLocalization_away_integralClosureAdjoin b hb)
  have : IsLocalization.Away (Ideal.Quotient.mk (extendedIdeal J B) (1 - b))
      ((adjoinChart B t⁻¹).val ⧸ extendedIdeal J (adjoinChart B t⁻¹)) :=
    isLocalization_away_quotientMap J h.lt_right.le (1 - b)
      (IsAbsolutelyIntegrallyClosed.isLocalization_away_integralClosureAdjoin_inv ht0 b hb)
  have : IsLocalization.Away
      (Ideal.Quotient.mk (extendedIdeal J B) b * Ideal.Quotient.mk (extendedIdeal J B) (1 - b))
      ((overlapChart B ht0).val ⧸ extendedIdeal J (overlapChart B ht0)) := by
    rw [← map_mul]
    exact isLocalization_away_quotientMap J h13 (b * (1 - b))
      (IsAbsolutelyIntegrallyClosed.isLocalization_away_sup_integralClosureAdjoin ht0 b hb)
  exact exists_isOpen_preimage_eq_of_isLocalization_away_pair
    (g₁ := quotientMap J h.left_le) (g₂ := quotientMap J h.right_le)
    (by ext ⟨x⟩; rfl) (by ext ⟨x⟩; rfl)
    (Ideal.Quotient.mk (extendedIdeal J B) b) (Ideal.Quotient.mk (extendedIdeal J B) (1 - b))
    X₁ X₂ hX₁ hX₂ hcompat

/-- Gluing locally constant functions along the reciprocal-adjunction charts when
`b * (1 - t) = 1`: compatible locally constant functions on `Spec (B₁ / J B₁)` and
`Spec (B₂ / J B₂)` glue to `Spec (B / J B)`. -/
theorem exists_map_eq_and_map_eq_of_mul_one_sub_eq_one [IsAlgClosed K] {Λ : Type*} (J : Ideal D)
    (B : aicSubrings γ) {t : K} (ht : t ∉ B.val) (ht_inv : t⁻¹ ∉ B.val) (b : B.val)
    (hb : (b : K) * (1 - t) = 1)
    (x : LocallyConstant
      (PrimeSpectrum ((adjoinChart B t).val ⧸ extendedIdeal J (adjoinChart B t))) Λ)
    (y : LocallyConstant
      (PrimeSpectrum ((adjoinChart B t⁻¹).val ⧸ extendedIdeal J (adjoinChart B t⁻¹))) Λ)
    (hxy : x.comap ⟨PrimeSpectrum.comap (quotientMap J
          (isSplitting_adjoinChart B ht ht_inv).left_le), PrimeSpectrum.continuous_comap _⟩ =
      y.comap ⟨PrimeSpectrum.comap (quotientMap J
          (isSplitting_adjoinChart B ht ht_inv).right_le), PrimeSpectrum.continuous_comap _⟩) :
    ∃ f : LocallyConstant (PrimeSpectrum (B.val ⧸ extendedIdeal J B)) Λ,
      f.comap ⟨PrimeSpectrum.comap (quotientMap J
          (isSplitting_adjoinChart B ht ht_inv).lt_left.le),
        PrimeSpectrum.continuous_comap _⟩ = x ∧
      f.comap ⟨PrimeSpectrum.comap (quotientMap J
          (isSplitting_adjoinChart B ht ht_inv).lt_right.le),
        PrimeSpectrum.continuous_comap _⟩ = y := by
  obtain ⟨f, hf₁, hf₂⟩ :=
    exists_locallyConstant_of_fibers ((isSplitting_adjoinChart B ht ht_inv).mem_range_comap_or J)
      x y fun c ↦ exists_isOpen_preimage_eq_of_mul_one_sub_eq_one J B ht ht_inv b hb _ _
        (x.isLocallyConstant.isOpen_fiber c) (y.isLocallyConstant.isOpen_fiber c)
        (Set.ext fun p ↦ (LocallyConstant.congr_fun hxy p).congr_left)
  exact ⟨f, LocallyConstant.ext hf₁, LocallyConstant.ext hf₂⟩

/-- The functor `B ↦ LocallyConstant (Spec (B / J B)) Λ` on `aicSubrings γ`. -/
def locallyConstantFunctor (J : Ideal D) (γ : D →+* K) (Λ : Type*) [AddCommGroup Λ] :
    aicSubrings γ ⥤ AddCommGrpCat where
  obj B := AddCommGrpCat.of (LocallyConstant (PrimeSpectrum (B.val ⧸ extendedIdeal J B)) Λ)
  map {B B'} l := AddCommGrpCat.ofHom
    { toFun := fun f ↦ f.comap ⟨PrimeSpectrum.comap (quotientMap J l.le),
        PrimeSpectrum.continuous_comap _⟩
      map_zero' := LocallyConstant.ext fun _ ↦ rfl
      map_add' := fun _ _ ↦ LocallyConstant.ext fun _ ↦ rfl }
  map_id B := by
    ext f p
    simp only [AddCommGrpCat.hom_ofHom, AddCommGrpCat.hom_id, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      AddMonoidHom.id_apply, LocallyConstant.coe_comap, Function.comp_apply, ContinuousMap.coe_mk]
    congr 1
    ext ⟨x⟩
    rfl
  map_comp {B B' B''} f g := by
    ext h p
    simp only [AddCommGrpCat.hom_ofHom, AddCommGrpCat.hom_comp, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, AddMonoidHom.comp_apply, LocallyConstant.coe_comap, Function.comp_apply,
      ContinuousMap.coe_mk]
    congr 1
    ext ⟨x⟩
    rfl

/-- When `b * (1 - t) = 1` and `b * (b - 1) ∈ J B`, the locally constant functor on the quotient
spectra is Mayer–Vietoris exact on the constructed reciprocal-adjunction charts. -/
theorem isMayerVietorisExact_locallyConstantFunctor_of_mul_sub_one_mem [IsAlgClosed K]
    (J : Ideal D) (Λ : Type*) [AddCommGroup Λ] (B : aicSubrings γ) {t : K} (ht : t ∉ B.val)
    (ht_inv : t⁻¹ ∉ B.val) (b : B.val) (hb : (b : K) * (1 - t) = 1)
    (hmem : b * (b - 1) ∈ extendedIdeal J B) :
    IsMayerVietorisExact (locallyConstantFunctor J γ Λ)
      (isSplitting_adjoinChart B ht ht_inv).lt_left.le
      (isSplitting_adjoinChart B ht ht_inv).lt_right.le
      (isSplitting_adjoinChart B ht ht_inv).left_le
      (isSplitting_adjoinChart B ht ht_inv).right_le := by
  have ht0 : t ≠ 0 := fun h0 ↦ ht (by rw [h0]; exact B.val.zero_mem)
  let h := isSplitting_adjoinChart B ht ht_inv
  refine ⟨fun f hf₁ hf₂ ↦ h.eq_zero_of_map_eq_zero J f hf₁ hf₂,
    fun x y hxy ↦ exists_map_eq_and_map_eq_of_mul_one_sub_eq_one J B ht ht_inv b hb x y hxy,
    fun z ↦ ⟨0, 0, ?_⟩⟩
  have h13 : B ≤ overlapChart B ht0 := h.lt_left.le.trans h.left_le
  let : Algebra (B.val ⧸ extendedIdeal J B)
      ((overlapChart B ht0).val ⧸ extendedIdeal J (overlapChart B ht0)) :=
    (quotientMap J h13).toAlgebra
  have : IsLocalization.Away (Ideal.Quotient.mk (extendedIdeal J B) (b * (1 - b)))
      ((overlapChart B ht0).val ⧸ extendedIdeal J (overlapChart B ht0)) :=
    isLocalization_away_quotientMap J h13 (b * (1 - b))
      (IsAbsolutelyIntegrallyClosed.isLocalization_away_sup_integralClosureAdjoin ht0 b hb)
  have h0 : Ideal.Quotient.mk (extendedIdeal J B) (b * (1 - b)) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have heq : b * (1 - b) = -(b * (b - 1)) := by ring
    rw [heq]
    exact (extendedIdeal J B).neg_mem hmem
  have hunit0 : IsUnit (0 : (overlapChart B ht0).val ⧸ extendedIdeal J (overlapChart B ht0)) := by
    have hu := IsLocalization.Away.algebraMap_isUnit
      (S := (overlapChart B ht0).val ⧸ extendedIdeal J (overlapChart B ht0))
      (Ideal.Quotient.mk (extendedIdeal J B) (b * (1 - b)))
    rwa [h0, map_zero] at hu
  have : Subsingleton ((overlapChart B ht0).val ⧸ extendedIdeal J (overlapChart B ht0)) :=
    subsingleton_of_zero_eq_one (by
      obtain ⟨u, hu⟩ := hunit0.exists_right_inv
      simpa using hu)
  refine LocallyConstant.ext fun p ↦ ?_
  exact (p.isPrime.ne_top (Subsingleton.elim _ _)).elim

end aicSubrings

end AICSubringsPoset


section JointExistence

variable {D : Type*} [CommRing D] {K : Type*} [Field K] {γ : D →+* K}

/-- **Joint existence of a splitting and Mayer–Vietoris exactness.** Over an algebraically closed
field `K`, a pre-valuation ring `D` with `γ : D →+* K`, an ideal `J` of `D`, and a prime `ℓ`
invertible in `D`, every non-valuation `B ∈ aicSubrings γ` admits a splitting `B₁, B₂, B₃` on which
`locallyConstantFunctor J γ (ZMod ℓ)` is Mayer–Vietoris exact. -/
theorem aicSubrings.exists_isSplitting_isMayerVietorisExact [IsAlgClosed K] [PreValuationRing D]
    (J : Ideal D) {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : D)) (B : aicSubrings γ)
    (hB : ¬∀ x : K, x ∈ B.val ∨ x⁻¹ ∈ B.val) :
    ∃ (B₁ B₂ B₃ : aicSubrings γ) (h_split : aicSubrings.IsSplitting B B₁ B₂ B₃),
      IsMayerVietorisExact (aicSubrings.locallyConstantFunctor J γ (ZMod ℓ))
        h_split.lt_left.le h_split.lt_right.le h_split.left_le h_split.right_le := by
  obtain ⟨t, ht, ht_inv, h_case⟩ :=
    IsAbsolutelyIntegrallyClosed.exists_notMem_and_inv_notMem (S := B.val)
      (aicSubrings.extendedIdeal J B) hB
  have ht0 : t ≠ 0 := fun h0 ↦ ht (by rw [h0]; exact B.val.zero_mem)
  let B₁ : aicSubrings γ := aicSubrings.adjoinChart B t
  let B₂ : aicSubrings γ := aicSubrings.adjoinChart B t⁻¹
  let B₃ : aicSubrings γ := aicSubrings.overlapChart B ht0
  have h_split : aicSubrings.IsSplitting B B₁ B₂ B₃ :=
    aicSubrings.isSplitting_adjoinChart B ht ht_inv
  let t₁ : B₁.val := ⟨t, mem_integralClosureAdjoin B.val t⟩
  let t₂ : B₂.val := ⟨t⁻¹, mem_integralClosureAdjoin B.val t⁻¹⟩
  let : Algebra B.val B₁.val := (Subring.inclusion h_split.lt_left.le).toAlgebra
  let : Algebra B.val B₂.val := (Subring.inclusion h_split.lt_right.le).toAlgebra
  let : Algebra B.val B₃.val :=
    (Subring.inclusion (h_split.lt_left.le.trans h_split.left_le)).toAlgebra
  let : Algebra B₁.val B₃.val := (Subring.inclusion h_split.left_le).toAlgebra
  let : Algebra B₂.val B₃.val := (Subring.inclusion h_split.right_le).toAlgebra
  have : IsScalarTower B.val B₁.val B₃.val := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower B.val B₂.val B₃.val := IsScalarTower.of_algebraMap_eq' rfl
  have : IsLocalization.Away t₁ B₃.val :=
    isLocalization_away_sup_integralClosureAdjoin_left B.val ht0
  have : IsLocalization.Away t₂ B₃.val :=
    isLocalization_away_sup_integralClosureAdjoin_right B.val ht0
  have h_mul : algebraMap B₁.val B₃.val t₁ * algebraMap B₂.val B₃.val t₂ = 1 :=
    Subtype.ext (mul_inv_cancel₀ ht0)
  have h_cases : (∃ b : B.val, algebraMap B.val B₁.val b * (1 - t₁) = 1 ∧
        (algebraMap B.val B₂.val b - 1) * (t₂ - 1) = 1 ∧ IsLocalization.Away b B₁.val ∧
        (b * (b - 1) ∈ aicSubrings.extendedIdeal J B ∨
          ∀ r ∈ aicSubrings.extendedIdeal J B, ∃ ε : B.val, ε + r * ε ^ 2 = 1)) ∨
      IsLocalRing B.val := by
    refine h_case.imp_left fun ⟨b, hb, hb_case⟩ ↦ ?_
    have hb_sub : ((b : K) - 1) * (t⁻¹ - 1) = 1 := by
      have ht1 : 1 - t ≠ 0 := fun h ↦ by simp [h] at hb
      field_simp [ht0, ht1]
      linear_combination hb
    have h_away : IsLocalization.Away b B₁.val :=
      IsAbsolutelyIntegrallyClosed.isLocalization_away_integralClosureAdjoin b hb
    exact ⟨b, Subtype.ext hb, Subtype.ext hb_sub, h_away, hb_case⟩
  have h_ideal₁ : (aicSubrings.extendedIdeal J B).map (algebraMap B.val B₁.val) =
      aicSubrings.extendedIdeal J B₁ := aicSubrings.map_extendedIdeal J h_split.lt_left.le
  have h_ideal₂ : (aicSubrings.extendedIdeal J B).map (algebraMap B.val B₂.val) =
      aicSubrings.extendedIdeal J B₂ := aicSubrings.map_extendedIdeal J h_split.lt_right.le
  have h_ideal₃ : (aicSubrings.extendedIdeal J B).map (algebraMap B.val B₃.val) =
      aicSubrings.extendedIdeal J B₃ :=
    aicSubrings.map_extendedIdeal J (h_split.lt_left.le.trans h_split.left_le)
  have h_le₁ : aicSubrings.extendedIdeal J B₁ ≤
      (aicSubrings.extendedIdeal J B₃).comap (algebraMap B₁.val B₃.val) := by
    rw [← aicSubrings.map_extendedIdeal J h_split.left_le]
    exact Ideal.le_comap_map
  have h_le₂ : aicSubrings.extendedIdeal J B₂ ≤
      (aicSubrings.extendedIdeal J B₃).comap (algebraMap B₂.val B₃.val) := by
    rw [← aicSubrings.map_extendedIdeal J h_split.right_le]
    exact Ideal.le_comap_map
  have h_integral (x : B₃.val) :
      IsIntegral (Algebra.adjoin B.val {algebraMap B₁.val B₃.val t₁, algebraMap B₂.val B₃.val t₂})
        x :=
    isIntegral_adjoin_pair_of_le_sup (algebraMap B₁.val B₃.val t₁) (algebraMap B₂.val B₃.val t₂)
      le_rfl x
  have h_onto (x : B₁.val) (y : B₂.val)
      (hxy : algebraMap B₁.val B₃.val x = algebraMap B₂.val B₃.val y) :
      (x, y) ∈ Set.range (algebraMap B.val (B₁.val × B₂.val)) := by
    obtain ⟨a, ha₁, ha₂⟩ :=
      mem_range_inclusion_prod_of_inf_eq h_split.lt_left.le h_split.lt_right.le
        h_split.left_le h_split.right_le h_split.inf_eq x y hxy
    exact ⟨a, Prod.ext ha₁ ha₂⟩
  have h_qmap₁ : (aicSubrings.extendedIdeal J B₁).quotientMap (aicSubrings.extendedIdeal J B₃)
      (algebraMap B₁.val B₃.val) h_le₁ = aicSubrings.quotientMap J h_split.left_le := by
    ext ⟨x⟩; rfl
  have h_qmap₂ : (aicSubrings.extendedIdeal J B₂).quotientMap (aicSubrings.extendedIdeal J B₃)
      (algebraMap B₂.val B₃.val) h_le₂ = aicSubrings.quotientMap J h_split.right_le := by
    ext ⟨x⟩; rfl
  refine ⟨B₁, B₂, B₃, h_split, ?_, ?_, ?_⟩
  · intro f hf₁ hf₂
    exact h_split.eq_zero_of_map_eq_zero J f hf₁ hf₂
  · intro x y hxy
    obtain ⟨f, hf₁, hf₂⟩ := exists_locallyConstant_of_fibers (h_split.mem_range_comap_or J) x y
      fun c ↦ by
        obtain ⟨k, hk₁, hk₂⟩ := exists_eq_basicOpen_of_isClopen_of_preimage_eq
          (aicSubrings.extendedIdeal J B) t₁ t₂ h_mul h_integral h_onto
          (aicSubrings.exists_mem_extendedIdeal_dvd J B) h_ideal₁ h_ideal₂ h_ideal₃ h_le₁ h_le₂
          (x.isLocallyConstant.isClopen_fiber c) (y.isLocallyConstant.isClopen_fiber c)
          (by
            rw [h_qmap₁, h_qmap₂]
            exact Set.ext fun p ↦ (LocallyConstant.congr_fun hxy p).congr_left)
        refine ⟨(PrimeSpectrum.basicOpen (Ideal.Quotient.mk (aicSubrings.extendedIdeal J B) k) :
            Set _), (PrimeSpectrum.basicOpen _).isOpen, ?_, ?_⟩
        · exact Set.ext fun p ↦ by
            have hp := Set.ext_iff.mp hk₁ p
            simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe,
              PrimeSpectrum.mem_basicOpen, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap,
              aicSubrings.quotientMap_mk]
            simp only [Set.mem_ofPred_eq, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen,
              IsScalarTower.algebraMap_apply B.val B₁.val
                (B₁.val ⧸ aicSubrings.extendedIdeal J B₁),
              RingHom.algebraMap_toAlgebra, Ideal.Quotient.algebraMap_eq] at hp
            exact hp
        · exact Set.ext fun p ↦ by
            have hp := Set.ext_iff.mp hk₂ p
            simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe,
              PrimeSpectrum.mem_basicOpen, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap,
              aicSubrings.quotientMap_mk]
            simp only [Set.mem_ofPred_eq, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen,
              IsScalarTower.algebraMap_apply B.val B₂.val
                (B₂.val ⧸ aicSubrings.extendedIdeal J B₂),
              RingHom.algebraMap_toAlgebra, Ideal.Quotient.algebraMap_eq] at hp
            exact hp
    exact ⟨f, LocallyConstant.ext hf₁, LocallyConstant.ext hf₂⟩
  · intro z
    obtain ⟨a, b, hab⟩ := exists_eq_locallyConstant_sub_of_lineChart
      (aicSubrings.extendedIdeal J B) t₁ t₂ h_mul h_integral
      (aicSubrings.isUnit_natCast_of_isUnit hℓ B) h_cases
      (aicSubrings.exists_mem_extendedIdeal_dvd J B) h_ideal₁ h_ideal₂ h_ideal₃ h_le₁ h_le₂ z
    rw [h_qmap₁, h_qmap₂] at hab
    exact ⟨a, b, hab⟩

end JointExistence

end TauCeti
