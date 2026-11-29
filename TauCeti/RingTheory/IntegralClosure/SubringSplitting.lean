/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.Topology.ContinuousMap.LocallyConstant
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
public import TauCeti.RingTheory.Valuation.AbsolutelyIntegrallyClosed

import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Spectrum.Prime.Basic
import Mathlib.Tactic.LinearCombination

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
* the spectra `Spec (B₁ / J B₁)` and `Spec (B₂ / J B₂)` cover `Spec (B / J B)`
  (`TauCeti.aicSubrings.IsSplitting.mem_range_comap_or`);
* any locally constant function on `Spec (B / J B)` pulling back to `0` on both charts is `0`
  (`TauCeti.aicSubrings.IsSplitting.eq_zero_of_map_eq_zero`), and compatible locally constant
  functions on the two charts glue whenever compatible clopens descend
  (`TauCeti.aicSubrings.IsSplitting.exists_map_eq_and_map_eq`).

## Main definitions

* `TauCeti.aicSubrings`: the set of absolutely integrally closed subrings of `K` containing
  `γ.range`.
* `TauCeti.aicSubrings.quotientFunctor`: the functor `B ↦ B / J B` on `aicSubrings γ`.
* `TauCeti.integralClosureAdjoin`: the integral closure of `S[s]` in `K`.
* `TauCeti.IsMayerVietorisExact`: exactness of `0 → F a → F b₁ × F b₂ → F c → 0` for a functor
  `F : P ⥤ AddCommGrpCat` from a preorder.
* `TauCeti.aicSubrings.IsSplitting`: a splitting of `B` into strictly larger `B₁, B₂` generating
  `B₃` such that every valuation subring over `B` contains `B₁` or `B₂`.

## Main results

* `TauCeti.IsAbsolutelyIntegrallyClosed.isIntegrallyClosedIn`: every absolutely integrally closed
  subring of a field `K` is integrally closed in `K`.
* `TauCeti.IsAbsolutelyIntegrallyClosed.isLocalization_away` and
  `TauCeti.IsAbsolutelyIntegrallyClosed.isLocalization_away_integralClosureAdjoin`: recognizing
  `integralClosureAdjoin S t` as `Localization.Away b` when `b * (1 - t) = 1`.
* `TauCeti.IsAbsolutelyIntegrallyClosed.exists_notMem_and_inv_notMem`: dichotomy for a
  non-valuation absolutely integrally closed subring `S ⊆ K` and an ideal `I` of `S`.
* `TauCeti.exists_locallyConstant_of_fibers`: gluing locally constant functions along a two-chart
  cover from open fiber descent.
* `TauCeti.aicSubrings.exists_valuationSubring_mem_range_comap`: every prime of `B / J B` lifts to
  every intermediate `B' ≤ V` for a dominating valuation subring `V`.
* `TauCeti.aicSubrings.isSplitting_of_integralClosureAdjoin`,
  `TauCeti.aicSubrings.IsSplitting.inf_eq`, `TauCeti.aicSubrings.IsSplitting.mem_range_comap_or`,
  `TauCeti.aicSubrings.IsSplitting.eq_zero_of_map_eq_zero`,
  `TauCeti.aicSubrings.IsSplitting.exists_map_eq_and_map_eq`: splitting properties and spectral
  gluing.

## Provenance

Adapted from `New.Variety.absIntegrallyClosedSubrings`,
`New.Variety.absIntegrallyClosedSubrings.quotientFunctor`,
`New.Variety.IsAbsIntegrallyClosed.isLocalization_away`,
`New.Variety.IsAbsIntegrallyClosed.exists_notMem_and_inv_notMem`,
`New.Variety.integralClosureAdjoin`, `New.Variety.isIntegral_adjoin_pair_of_le_sup`,
`New.Variety.mem_range_algebraMap_prod_of_inf_eq`, `New.Variety.exists_locallyConstant_of_fibers`,
`New.Variety.IsMayerVietorisExact`,
`New.Variety.absIntegrallyClosedSubrings.exists_valuationSubring_mem_range_comap`, and
`New.Variety.absIntegrallyClosedSubrings.IsSplitting` in
`src/Lib/Cohomology/ProperBaseChange/SubringSplitting.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), expressed over
TauCeti's `TauCeti.IsAbsolutelyIntegrallyClosed` and generalized to arbitrary locally constant
target groups.
-/

@[expose] public section

namespace TauCeti

open CategoryTheory CommRingCat Ideal IsLocalRing IsLocalization LocalSubring Polynomial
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
theorem le_integralClosureAdjoin [IsAlgClosed K] (S : Subring K) (s : K) :
    S ≤ integralClosureAdjoin S s := by
  have : IsIntegrallyClosedIn (integralClosureAdjoin S s) K :=
    IsAbsolutelyIntegrallyClosed.isIntegrallyClosedIn _
  exact (integralClosureAdjoin_le_iff.mp le_rfl).1

/-- `s` belongs to `integralClosureAdjoin S s`. -/
theorem mem_integralClosureAdjoin [IsAlgClosed K] (S : Subring K) (s : K) :
    s ∈ integralClosureAdjoin S s := by
  have : IsIntegrallyClosedIn (integralClosureAdjoin S s) K :=
    IsAbsolutelyIntegrallyClosed.isIntegrallyClosedIn _
  exact (integralClosureAdjoin_le_iff.mp le_rfl).2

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

/-- If `S` is an absolutely integrally closed subring of an algebraically closed field `K` and
`b * (1 - t) = 1` for `b : S` and `t : K`, then `integralClosureAdjoin S t` is the localization of
`S` away from `b`. -/
theorem IsAbsolutelyIntegrallyClosed.isLocalization_away_integralClosureAdjoin [IsAlgClosed K]
    [IsAbsolutelyIntegrallyClosed S] {t : K} (b : S) (hb : (b : K) * (1 - t) = 1) :
    @IsLocalization.Away S _ b (integralClosureAdjoin S t) _
      (Subring.inclusion (le_integralClosureAdjoin S t)).toAlgebra := by
  refine IsAbsolutelyIntegrallyClosed.isLocalization_away (hST := le_integralClosureAdjoin S t) b
    (sub_mem (one_mem _) (mem_integralClosureAdjoin S t)) hb fun {U} hU hSU hmem ↦ ?_
  have : IsIntegrallyClosedIn U K := IsAbsolutelyIntegrallyClosed.isIntegrallyClosedIn U
  exact integralClosureAdjoin_le_iff.mpr ⟨hSU, by simpa using sub_mem (one_mem U) hmem⟩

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

/-- Compatible locally constant functions on `Spec (B₁ / J B₁)` and `Spec (B₂ / J B₂)` glue to
`Spec (B / J B)` whenever compatible clopens descend to an open subset of `Spec (B / J B)`. -/
theorem exists_map_eq_and_map_eq {Λ : Type*} (J : Ideal D) (h : IsSplitting B B₁ B₂ B₃)
    (hclopen : ∀ (X₁ : Set (PrimeSpectrum (B₁.val ⧸ extendedIdeal J B₁)))
      (X₂ : Set (PrimeSpectrum (B₂.val ⧸ extendedIdeal J B₂))),
      IsClopen X₁ → IsClopen X₂ →
      PrimeSpectrum.comap (quotientMap J h.left_le) ⁻¹' X₁ =
        PrimeSpectrum.comap (quotientMap J h.right_le) ⁻¹' X₂ →
      ∃ W : Set (PrimeSpectrum (B.val ⧸ extendedIdeal J B)), IsOpen W ∧
        X₁ = PrimeSpectrum.comap (quotientMap J h.lt_left.le) ⁻¹' W ∧
        X₂ = PrimeSpectrum.comap (quotientMap J h.lt_right.le) ⁻¹' W)
    (x : LocallyConstant (PrimeSpectrum (B₁.val ⧸ extendedIdeal J B₁)) Λ)
    (y : LocallyConstant (PrimeSpectrum (B₂.val ⧸ extendedIdeal J B₂)) Λ)
    (hxy : x.comap ⟨PrimeSpectrum.comap (quotientMap J h.left_le),
        PrimeSpectrum.continuous_comap _⟩ =
      y.comap ⟨PrimeSpectrum.comap (quotientMap J h.right_le),
        PrimeSpectrum.continuous_comap _⟩) :
    ∃ f : LocallyConstant (PrimeSpectrum (B.val ⧸ extendedIdeal J B)) Λ,
      f.comap ⟨PrimeSpectrum.comap (quotientMap J h.lt_left.le),
          PrimeSpectrum.continuous_comap _⟩ = x ∧
      f.comap ⟨PrimeSpectrum.comap (quotientMap J h.lt_right.le),
          PrimeSpectrum.continuous_comap _⟩ = y := by
  obtain ⟨f, hf₁, hf₂⟩ := exists_locallyConstant_of_fibers (h.mem_range_comap_or J) x y
    fun c ↦ hclopen _ _ (x.isLocallyConstant.isClopen_fiber c)
      (y.isLocallyConstant.isClopen_fiber c)
      (Set.ext fun p ↦ (LocallyConstant.congr_fun hxy p).congr_left)
  exact ⟨f, LocallyConstant.ext hf₁, LocallyConstant.ext hf₂⟩

end IsSplitting

/-- If `t ∈ K` satisfies `t ∉ B` and `t⁻¹ ∉ B`, then the integral closures `B₁` of `B[t]` and
`B₂` of `B[t⁻¹]`, together with `B₃ = B₁ ⊔ B₂`, form a splitting of `B`. -/
theorem isSplitting_of_integralClosureAdjoin [IsAlgClosed K] {B B₁ B₂ B₃ : aicSubrings γ}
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

end aicSubrings

end AICSubringsPoset

end TauCeti
