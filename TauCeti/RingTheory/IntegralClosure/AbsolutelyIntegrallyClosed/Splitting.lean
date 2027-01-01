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
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Topology.ContinuousMap.LocallyConstant
public import TauCeti.Algebra.Group.Submonoid.Defs
public import TauCeti.CategoryTheory.Preorder.MayerVietoris
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed

import Mathlib.RingTheory.Ideal.Prod
import Mathlib.RingTheory.Spectrum.Prime.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Field.LinearFractional
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed.LineCharts
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.RingTheory.Localization.Away.AdjoinInv
import TauCeti.RingTheory.Subring.Basic
import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.Topology.LocallyConstant.Fiber

/-!
# Splitting absolutely integrally closed subrings of an algebraically closed field

For a ring homomorphism `γ : D →+* K` into an algebraically closed field `K` and an ideal `J` of
`D`, this file develops the algebraic and spectral splitting machinery on the poset
`TauCeti.absolutelyIntegrallyClosedSubrings γ` of absolutely integrally closed subrings of `K`
containing the image of `γ`.

Given a subring `B ∈ absolutelyIntegrallyClosedSubrings γ` that is not a valuation ring of `K`,
replacing `B` by the integral closures `B₁ = integralClosure (Algebra.adjoin B.val {t}) K` and
`B₂ = integralClosure (Algebra.adjoin B.val {t⁻¹}) K` for a suitable `t ∈ K` with `t, t⁻¹ ∉ B`
produces a splitting (`TauCeti.absolutelyIntegrallyClosedSubrings.IsSplitting`): `B < B₁`,
`B < B₂`, `B₃ = B₁ ⊔ B₂`, and every valuation subring of `K` containing `B` contains `B₁` or `B₂`.
Consequently:

* `B₁ ⊓ B₂ = B` (`TauCeti.absolutelyIntegrallyClosedSubrings.IsSplitting.inf_eq`);
* the overlap `B₃ = integralClosure (Algebra.adjoin B.val {t, t⁻¹}) K = B₁ ⊔ B₂` is a localization
  of either chart away from `t` or `t⁻¹`
  (`TauCeti.absolutelyIntegrallyClosedSubrings.isLocalization_away_overlapChart`,
  `TauCeti.absolutelyIntegrallyClosedSubrings.isLocalization_away_inv_overlapChart`), and
  absolutely integrally closed (`TauCeti.IsAbsolutelyIntegrallyClosed.integralClosure`);
* the spectra `Spec (B₁ / J B₁)` and `Spec (B₂ / J B₂)` cover `Spec (B / J B)`
  (`TauCeti.absolutelyIntegrallyClosedSubrings.IsSplitting.mem_range_comap_or`);
* any locally constant function on `Spec (B / J B)` pulling back to `0` on both charts is `0`
  (`TauCeti.absolutelyIntegrallyClosedSubrings.IsSplitting.eq_zero_of_comap_eq_zero`);
* when `D` is a pre-valuation ring and `ℓ` is invertible in `D`, line-chart clopen descent
  and Kummer surjectivity give the joint existence of a splitting `B₁, B₂, B₃` and a
  Mayer–Vietoris exact sequence for
  `TauCeti.absolutelyIntegrallyClosedSubrings.locallyConstantFunctor J γ (ZMod ℓ)` across all
  branches of the splitting dichotomy
  (`TauCeti.absolutelyIntegrallyClosedSubrings.exists_isSplitting_isMayerVietorisExact`).

## Main definitions

* `TauCeti.absolutelyIntegrallyClosedSubrings`: the set of absolutely integrally closed subrings
  of `K` containing `γ.range`.
* `TauCeti.absolutelyIntegrallyClosedSubrings.quotientFunctor`: the functor `B ↦ B / J B` on
  `absolutelyIntegrallyClosedSubrings γ`.
* `TauCeti.absolutelyIntegrallyClosedSubrings.locallyConstantFunctor`: the functor
  `B ↦ LocallyConstant (Spec (B / J B)) Λ` on `absolutelyIntegrallyClosedSubrings γ`.
* `TauCeti.absolutelyIntegrallyClosedSubrings.IsSplitting`: a splitting of `B` into strictly
  larger `B₁, B₂` generating `B₃` such that every valuation subring over `B` contains `B₁` or `B₂`.
* `TauCeti.absolutelyIntegrallyClosedSubrings.adjoinChart`,
  `TauCeti.absolutelyIntegrallyClosedSubrings.overlapChart`: the constructed reciprocal-adjunction
  charts and their absolutely integrally closed overlap.

## Main results

* `TauCeti.absolutelyIntegrallyClosedSubrings.exists_valuationSubring_mem_range_comap`: every
  prime of `B / J B` lifts to every intermediate `B' ≤ V` for a dominating valuation subring `V`.
* `TauCeti.absolutelyIntegrallyClosedSubrings.isSplitting_adjoinChart`,
  `TauCeti.absolutelyIntegrallyClosedSubrings.isLocalization_away_adjoinChart_of_mul_one_sub`,
  `TauCeti.absolutelyIntegrallyClosedSubrings.isLocalization_away_overlapChart`,
  `TauCeti.absolutelyIntegrallyClosedSubrings.isLocalization_away_inv_overlapChart`,
  `TauCeti.absolutelyIntegrallyClosedSubrings.IsSplitting.inf_eq`,
  `TauCeti.absolutelyIntegrallyClosedSubrings.IsSplitting.mem_range_comap_or`,
  `TauCeti.absolutelyIntegrallyClosedSubrings.IsSplitting.eq_zero_of_comap_eq_zero`,
  `TauCeti.absolutelyIntegrallyClosedSubrings.exists_isSplitting_isMayerVietorisExact`:
  constructed splitting, chart localizations, spectral covering, gluing, Kummer surjectivity, and
  Mayer–Vietoris exactness.

## Provenance

Adapted from `New.Variety.absIntegrallyClosedSubrings`,
`New.Variety.absIntegrallyClosedSubrings.quotientFunctor`,
`New.Variety.IsMayerVietorisExact`,
`New.Variety.absIntegrallyClosedSubrings.exists_valuationSubring_mem_range_comap`,
`New.Variety.absIntegrallyClosedSubrings.IsSplitting`,
`New.Variety.IsAbsIntegrallyClosed.exists_notMem_and_inv_notMem`, and
`New.Variety.absIntegrallyClosedSubrings.exists_isSplitting_isMayerVietorisExact` in
`src/Lib/Cohomology/ProperBaseChange/SubringSplitting.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), expressed over
TauCeti's `TauCeti.IsAbsolutelyIntegrallyClosed` and Mathlib's
`Subring.eq_iInf_of_isIntegrallyClosedIn`. See
`TauCeti/RingTheory/IntegralClosure/AbsolutelyIntegrallyClosed/LineCharts.lean` for the line-chart,
Kummer, and Hensel sources.
-/

public section

namespace TauCeti

open CategoryTheory CommRingCat Ideal _root_.IsLocalRing IsLocalization Polynomial
  PrimeSpectrum _root_.Subring

/-! ### The poset of AIC subrings over `γ : D →+* K` and splittings -/

section AbsolutelyIntegrallyClosedSubringsPoset

variable {D : Type*} [CommRing D] {K : Type*} [Field K]

/-- The set of absolutely integrally closed subrings of `K` containing the image of `γ : D →+* K`.
-/
def absolutelyIntegrallyClosedSubrings (γ : D →+* K) : Set (Subring K) :=
  {B : Subring K | γ.range ≤ B ∧ IsAbsolutelyIntegrallyClosed B}

/-- Membership in `absolutelyIntegrallyClosedSubrings γ` means containing `γ.range` and being
absolutely integrally closed. -/
@[simp]
theorem mem_absolutelyIntegrallyClosedSubrings_iff {γ : D →+* K} {B : Subring K} :
    B ∈ absolutelyIntegrallyClosedSubrings γ ↔ γ.range ≤ B ∧ IsAbsolutelyIntegrallyClosed B :=
  (Iff.rfl)

namespace absolutelyIntegrallyClosedSubrings

variable {γ : D →+* K}

/-- Every member of `absolutelyIntegrallyClosedSubrings γ` contains `γ.range`. -/
theorem range_le (B : absolutelyIntegrallyClosedSubrings γ) : γ.range ≤ B.val :=
  (mem_absolutelyIntegrallyClosedSubrings_iff.mp B.property).1

/-- Every member of `absolutelyIntegrallyClosedSubrings γ` is absolutely integrally closed. -/
instance isAbsolutelyIntegrallyClosed (B : absolutelyIntegrallyClosedSubrings γ) :
    IsAbsolutelyIntegrallyClosed B.val :=
  (mem_absolutelyIntegrallyClosedSubrings_iff.mp B.property).2

/-- The corestriction of `γ : D →+* K` to a member `B` of `absolutelyIntegrallyClosedSubrings γ`. -/
def toRingHom (B : absolutelyIntegrallyClosedSubrings γ) : D →+* B.val :=
  γ.codRestrict B.val fun d ↦ range_le B ⟨d, rfl⟩

/-- Applying `toRingHom B` and coercing to `K` recovers `γ`. -/
@[simp]
theorem coe_toRingHom_apply (B : absolutelyIntegrallyClosedSubrings γ) (d : D) :
    (toRingHom B d : K) = γ d :=
  (rfl)

/-- The extended ideal `J B` of an ideal `J` of `D` along `toRingHom B : D →+* B`. -/
abbrev extendedIdeal (J : Ideal D) (B : absolutelyIntegrallyClosedSubrings γ) : Ideal B.val :=
  J.map (toRingHom B)

/-- Extending `J B` along the inclusion `B ≤ B'` produces `J B'`. -/
@[simp]
theorem map_extendedIdeal (J : Ideal D) {B B' : absolutelyIntegrallyClosedSubrings γ}
    (hle : B ≤ B') :
    (extendedIdeal J B).map (Subring.inclusion hle) = extendedIdeal J B' :=
  J.map_map (toRingHom B) (Subring.inclusion hle)

/-- `J B` is contained in the contraction of `J B'` along `Subring.inclusion hle`. -/
theorem extendedIdeal_le_comap (J : Ideal D) {B B' : absolutelyIntegrallyClosedSubrings γ}
    (hle : B ≤ B') :
    extendedIdeal J B ≤ (extendedIdeal J B').comap (Subring.inclusion hle) := by
  rw [← map_extendedIdeal J hle]
  exact Ideal.le_comap_map

/-- Over a pre-valuation ring `D`, any element in `(J B).map ψ` is divisible by `ψ i` for some
`i ∈ J B`. -/
theorem exists_mem_extendedIdeal_dvd [PreValuationRing D] (J : Ideal D)
    (B : absolutelyIntegrallyClosedSubrings γ)
    {E : Type*} [CommRing E] (ψ : B.val →+* E) {x : E} (hx : x ∈ (extendedIdeal J B).map ψ) :
    ∃ i ∈ extendedIdeal J B, ψ i ∣ x := by
  obtain ⟨d, hd, hdx⟩ := (Ideal.mem_map_iff_exists_dvd_of_dvd_total (ψ.comp (toRingHom B))
    fun a _ b _ ↦ (ValuationRing.dvd_total a b).imp (map_dvd _) (map_dvd _)).mp
      ((J.map_map (toRingHom B) ψ).le hx)
  exact ⟨toRingHom B d, Ideal.mem_map_of_mem _ hd, hdx⟩

private theorem quotientMap_inclusion_refl (J : Ideal D)
    (B : absolutelyIntegrallyClosedSubrings γ) :
    Ideal.quotientMap (extendedIdeal J B) (Subring.inclusion (le_refl B))
        (extendedIdeal_le_comap J (le_refl B)) = RingHom.id _ :=
  Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ by
    simp [Ideal.quotientMap_mk, Subring.inclusion_rfl])

private theorem quotientMap_inclusion_trans (J : Ideal D)
    {B B' B'' : absolutelyIntegrallyClosedSubrings γ} (h₁ : B ≤ B') (h₂ : B' ≤ B'') :
    Ideal.quotientMap (extendedIdeal J B'') (Subring.inclusion (h₁.trans h₂))
        (extendedIdeal_le_comap J (h₁.trans h₂)) =
      (Ideal.quotientMap (extendedIdeal J B'') (Subring.inclusion h₂)
          (extendedIdeal_le_comap J h₂)).comp
        (Ideal.quotientMap (extendedIdeal J B') (Subring.inclusion h₁)
          (extendedIdeal_le_comap J h₁)) := by
  refine Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ ?_)
  have hinc : Subring.inclusion (h₁.trans h₂) x =
      Subring.inclusion h₂ (Subring.inclusion h₁ x) :=
    Subtype.ext (by simp [Subring.coe_inclusion])
  simp [Ideal.quotientMap_mk, hinc]

/-- The functor `B ↦ B / J B` on `absolutelyIntegrallyClosedSubrings γ`, ordered by inclusion. -/
-- Exposed so `obj` is definitionally visible in `quotientFunctor_map` without `eqToHom` under
-- Lean's `module` system.
@[expose]
def quotientFunctor (J : Ideal D) (γ : D →+* K) :
    absolutelyIntegrallyClosedSubrings γ ⥤ CommRingCat where
  obj B := CommRingCat.of (B.val ⧸ extendedIdeal J B)
  map {B B'} l := CommRingCat.ofHom
    (Ideal.quotientMap (extendedIdeal J B') (Subring.inclusion l.le)
      (extendedIdeal_le_comap J l.le))
  map_id B := by
    apply CommRingCat.hom_ext
    exact quotientMap_inclusion_refl J B
  map_comp {B B' B''} f g := by
    apply CommRingCat.hom_ext
    exact quotientMap_inclusion_trans J f.le g.le

/-- On objects, `quotientFunctor J γ` sends `B` to `B / J B`. -/
@[simp]
theorem quotientFunctor_obj (J : Ideal D) (γ : D →+* K) (B : absolutelyIntegrallyClosedSubrings γ) :
    (quotientFunctor J γ).obj B = CommRingCat.of (B.val ⧸ extendedIdeal J B) :=
  (rfl)

/-- On morphisms, `quotientFunctor J γ` sends `B ≤ B'` to `Ideal.quotientMap`. -/
@[simp]
theorem quotientFunctor_map (J : Ideal D) (γ : D →+* K)
    {B B' : absolutelyIntegrallyClosedSubrings γ} (l : B ⟶ B') :
    (quotientFunctor J γ).map l =
      CommRingCat.ofHom (Ideal.quotientMap (extendedIdeal J B')
        (Subring.inclusion l.le) (extendedIdeal_le_comap J l.le)) :=
  (rfl)

/-- The morphism induced by `quotientFunctor J γ` on an inclusion `h : U ≤ V` sends the coset of
`x` to the coset of `Subring.inclusion h x`. -/
theorem quotientFunctor_map_mk (J : Ideal D) {U V : absolutelyIntegrallyClosedSubrings γ}
    (h : U ≤ V) (x : U.val) :
    ((quotientFunctor J γ).map (homOfLE h)) (Ideal.Quotient.mk (extendedIdeal J U) x) =
      Ideal.Quotient.mk (extendedIdeal J V) (Subring.inclusion h x) := by
  rw [quotientFunctor_map]
  exact (CommRingCat.ofHom_apply _ _).trans Ideal.quotientMap_mk

/-- Every prime `p` of `B / J B` lifts to `Spec (B' / J B')` for every
`B' ∈ absolutelyIntegrallyClosedSubrings γ` with `B ≤ B' ≤ V`, for a suitable valuation subring
`V` of `K` containing `B`. -/
theorem exists_valuationSubring_mem_range_comap (J : Ideal D)
    (B : absolutelyIntegrallyClosedSubrings γ)
    (p : PrimeSpectrum (B.val ⧸ extendedIdeal J B)) :
    ∃ V : ValuationSubring K, B.val ≤ V.toSubring ∧
      ∀ (B' : absolutelyIntegrallyClosedSubrings γ) (hle : B ≤ B'), B'.val ≤ V.toSubring →
        p ∈ Set.range (PrimeSpectrum.comap (Ideal.quotientMap (extendedIdeal J B')
          (Subring.inclusion hle) (extendedIdeal_le_comap J hle))) := by
  let q : PrimeSpectrum B.val := p.comap (Ideal.Quotient.mk (extendedIdeal J B))
  obtain ⟨V, hmem, hiff⟩ := B.val.subtype.exists_valuationSubring_mem_and_mem_nonunits_iff
    q.asIdeal (by simp [(RingHom.injective_iff_ker_eq_bot B.val.subtype).mp
      (Subring.subtype_injective _)])
  have hBV : B.val ≤ V.toSubring := fun x hx ↦ hmem ⟨x, hx⟩
  have hcentre (a : B.val) : (⟨a, hBV a.property⟩ : V) ∈ maximalIdeal V ↔ a ∈ q.asIdeal := by
    rw [← ValuationSubring.coe_mem_nonunits_iff]
    exact hiff a
  refine ⟨V, hBV, fun B' hle hB'V ↦ ?_⟩
  have hJ : extendedIdeal J B' ≤ (maximalIdeal V).comap (Subring.inclusion hB'V) := by
    refine Ideal.map_le_of_le_comap fun d hd ↦ ?_
    have hq : toRingHom B d ∈ q.asIdeal := by
      rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hd)]
      exact p.asIdeal.zero_mem
    exact (hcentre _).mpr hq
  let ψ : B'.val ⧸ extendedIdeal J B' →+* V ⧸ maximalIdeal V :=
    Ideal.Quotient.lift (extendedIdeal J B')
      ((Ideal.Quotient.mk (maximalIdeal V)).comp (Subring.inclusion hB'V))
      fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hJ hx)
  let : Field (V ⧸ maximalIdeal V) := Ideal.Quotient.field (maximalIdeal V)
  refine ⟨PrimeSpectrum.comap ψ ⟨⊥, (Ideal.bot_isMaximal (K := V ⧸ maximalIdeal V)).isPrime⟩, ?_⟩
  ext x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, Ideal.quotientMap_mk, ψ,
    Ideal.Quotient.lift_mk, RingHom.comp_apply, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
  exact (hcentre a).trans (by rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap])

/-- A **splitting** of `B ∈ absolutelyIntegrallyClosedSubrings γ` into strictly larger
`B₁, B₂ ∈ absolutelyIntegrallyClosedSubrings γ` generating `B₃`: every valuation subring of `K`
containing `B` contains `B₁` or `B₂`. -/
structure IsSplitting (B B₁ B₂ B₃ : absolutelyIntegrallyClosedSubrings γ) : Prop where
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

variable {B B₁ B₂ B₃ : absolutelyIntegrallyClosedSubrings γ}

/-- The left chart `B₁` is contained in `B₃`. -/
theorem left_le (h : IsSplitting B B₁ B₂ B₃) : B₁ ≤ B₃ :=
  Subtype.coe_le_coe.mp (le_sup_left.trans h.eq_sup.ge)

/-- The right chart `B₂` is contained in `B₃`. -/
theorem right_le (h : IsSplitting B B₁ B₂ B₃) : B₂ ≤ B₃ :=
  Subtype.coe_le_coe.mp (le_sup_right.trans h.eq_sup.ge)

/-- For a splitting `B` into `B₁` and `B₂`, the intersection `B₁ ⊓ B₂` equals `B`. -/
theorem inf_eq (h : IsSplitting B B₁ B₂ B₃) : B₁.val ⊓ B₂.val = B.val := by
  refine le_antisymm ?_ (le_inf h.lt_left.le h.lt_right.le)
  refine (le_iInf fun ⟨V, hBV⟩ ↦ ?_).trans Subring.eq_iInf_of_isIntegrallyClosedIn.ge
  exact (h.le_or_le V hBV).elim inf_le_of_left_le inf_le_of_right_le

/-- The spectra `Spec (B₁ / J B₁)` and `Spec (B₂ / J B₂)` cover `Spec (B / J B)`. -/
theorem mem_range_comap_or (J : Ideal D) (h : IsSplitting B B₁ B₂ B₃)
    (p : PrimeSpectrum (B.val ⧸ extendedIdeal J B)) :
    p ∈ Set.range (PrimeSpectrum.comap (Ideal.quotientMap (extendedIdeal J B₁)
        (Subring.inclusion h.lt_left.le) (extendedIdeal_le_comap J h.lt_left.le))) ∨
      p ∈ Set.range (PrimeSpectrum.comap (Ideal.quotientMap (extendedIdeal J B₂)
        (Subring.inclusion h.lt_right.le) (extendedIdeal_le_comap J h.lt_right.le))) := by
  obtain ⟨V, hBV, hrange⟩ := exists_valuationSubring_mem_range_comap J B p
  exact (h.le_or_le V hBV).imp (hrange B₁ h.lt_left.le) (hrange B₂ h.lt_right.le)

/-- A locally constant function on `Spec (B / J B)` whose pull-backs to `Spec (B₁ / J B₁)` and
`Spec (B₂ / J B₂)` both vanish is zero. -/
theorem eq_zero_of_comap_eq_zero {Λ : Type*} [Zero Λ] (J : Ideal D) (h : IsSplitting B B₁ B₂ B₃)
    (f : LocallyConstant (PrimeSpectrum (B.val ⧸ extendedIdeal J B)) Λ)
    (hf₁ : f.comap ⟨PrimeSpectrum.comap (Ideal.quotientMap (extendedIdeal J B₁)
        (Subring.inclusion h.lt_left.le) (extendedIdeal_le_comap J h.lt_left.le)),
      PrimeSpectrum.continuous_comap _⟩ = 0)
    (hf₂ : f.comap ⟨PrimeSpectrum.comap (Ideal.quotientMap (extendedIdeal J B₂)
        (Subring.inclusion h.lt_right.le) (extendedIdeal_le_comap J h.lt_right.le)),
      PrimeSpectrum.continuous_comap _⟩ = 0) :
    f = 0 := by
  refine LocallyConstant.ext fun p ↦ ?_
  obtain ⟨p₁, rfl⟩ | ⟨p₂, rfl⟩ := h.mem_range_comap_or J p
  · exact LocallyConstant.congr_fun hf₁ p₁
  · exact LocallyConstant.congr_fun hf₂ p₂

end IsSplitting

/-- The integral closure of `Algebra.adjoin B.val s` in `K` as an element of
`absolutelyIntegrallyClosedSubrings γ`. -/
private def adjoinSetChart [IsAlgClosed K] (B : absolutelyIntegrallyClosedSubrings γ) (s : Set K) :
    absolutelyIntegrallyClosedSubrings γ :=
  ⟨(_root_.integralClosure (Algebra.adjoin B.val s) K).toSubring,
    (range_le B).trans fun x hx ↦
      (_root_.integralClosure (Algebra.adjoin B.val s) K).algebraMap_mem
        (algebraMap B.val _ ⟨x, hx⟩),
    inferInstanceAs (IsAbsolutelyIntegrallyClosed
      (_root_.integralClosure (Algebra.adjoin B.val s) K))⟩

/-- The chart `integralClosure (Algebra.adjoin B.val {s}) K` as an element of
`absolutelyIntegrallyClosedSubrings γ`. -/
def adjoinChart [IsAlgClosed K] (B : absolutelyIntegrallyClosedSubrings γ) (s : K) :
    absolutelyIntegrallyClosedSubrings γ :=
  adjoinSetChart B {s}

/-- The underlying subring of `adjoinChart B s` is
`(_root_.integralClosure (Algebra.adjoin B.val {s}) K).toSubring`. -/
@[simp]
theorem adjoinChart_val [IsAlgClosed K] (B : absolutelyIntegrallyClosedSubrings γ) (s : K) :
    (adjoinChart B s).val = (_root_.integralClosure (Algebra.adjoin B.val {s}) K).toSubring :=
  (rfl)

/-- The canonical generator `s` as an element of `adjoinChart B s`. -/
def adjoinChartGen [IsAlgClosed K] (B : absolutelyIntegrallyClosedSubrings γ) (s : K) :
    (adjoinChart B s).val :=
  ⟨s, (_root_.integralClosure (Algebra.adjoin B.val {s}) K).algebraMap_mem
    ⟨s, Algebra.subset_adjoin rfl⟩⟩

/-- The value of `adjoinChartGen B s` in `K` is `s`. -/
@[simp]
theorem coe_adjoinChartGen [IsAlgClosed K] (B : absolutelyIntegrallyClosedSubrings γ) (s : K) :
    (adjoinChartGen B s : K) = s :=
  (rfl)

/-- Every subring `B` sits inside `adjoinChart B s`. -/
theorem le_adjoinChart [IsAlgClosed K] (B : absolutelyIntegrallyClosedSubrings γ) (s : K) :
    B ≤ adjoinChart B s :=
  fun x hx ↦ (_root_.integralClosure (Algebra.adjoin B.val {s}) K).algebraMap_mem
    (algebraMap B.val _ ⟨x, hx⟩)

/-- An integrally closed subring `U` of `K` contains `adjoinChart B s` if and only if it contains
`B` and `s`. -/
theorem adjoinChart_val_le_iff [IsAlgClosed K] (B : absolutelyIntegrallyClosedSubrings γ) (s : K)
    {U : Subring K} [IsIntegrallyClosedIn U K] :
    (adjoinChart B s).val ≤ U ↔ B.val ≤ U ∧ s ∈ U := by
  rw [adjoinChart_val, Subring.integralClosure_adjoin_toSubring_le_iff]
  simp [Algebra.algebraMap_ofSubsemiring_apply, IsMemLE.le_iff_mem_imp_mem]

/-- The overlap chart `integralClosure (Algebra.adjoin B.val {t, t⁻¹}) K` as an element of
`absolutelyIntegrallyClosedSubrings γ`. -/
def overlapChart [IsAlgClosed K] (B : absolutelyIntegrallyClosedSubrings γ) (t : K) :
    absolutelyIntegrallyClosedSubrings γ :=
  adjoinSetChart B {t, t⁻¹}

/-- The underlying subring of `overlapChart B t` is the integral closure of `B[t, t⁻¹]` in `K`. -/
@[simp]
theorem overlapChart_val [IsAlgClosed K] (B : absolutelyIntegrallyClosedSubrings γ) (t : K) :
    (overlapChart B t).val =
      (_root_.integralClosure (Algebra.adjoin B.val ({t, t⁻¹} : Set K)) K).toSubring :=
  (rfl)

/-- Every subring `B` sits inside `overlapChart B t`. -/
theorem le_overlapChart [IsAlgClosed K] (B : absolutelyIntegrallyClosedSubrings γ) (t : K) :
    B ≤ overlapChart B t :=
  fun x hx ↦ (_root_.integralClosure _ K).algebraMap_mem (algebraMap B.val _ ⟨x, hx⟩)

/-- The left chart `adjoinChart B t` sits inside `overlapChart B t`. -/
theorem adjoinChart_le_overlapChart [IsAlgClosed K] (B : absolutelyIntegrallyClosedSubrings γ)
    (t : K) :
    adjoinChart B t ≤ overlapChart B t :=
  (adjoinChart_val_le_iff B t).mpr
    ⟨le_overlapChart B t,
      (_root_.integralClosure _ K).algebraMap_mem
        (⟨t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ :
          Algebra.adjoin B.val ({t, t⁻¹} : Set K))⟩

/-- The right chart `adjoinChart B t⁻¹` sits inside `overlapChart B t`. -/
theorem adjoinChart_inv_le_overlapChart [IsAlgClosed K] (B : absolutelyIntegrallyClosedSubrings γ)
    (t : K) :
    adjoinChart B t⁻¹ ≤ overlapChart B t :=
  (adjoinChart_val_le_iff B t⁻¹).mpr
    ⟨le_overlapChart B t,
      (_root_.integralClosure _ K).algebraMap_mem
        (⟨t⁻¹, Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)⟩ :
          Algebra.adjoin B.val ({t, t⁻¹} : Set K))⟩

/-- The overlap chart `overlapChart B t` equals the join `adjoinChart B t ⊔ adjoinChart B t⁻¹`. -/
theorem overlapChart_val_eq_sup [IsAlgClosed K]
    (B : absolutelyIntegrallyClosedSubrings γ) (t : K) :
    (overlapChart B t).val = (adjoinChart B t).val ⊔ (adjoinChart B t⁻¹).val := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [overlapChart_val, inv_zero, Set.pair_eq_singleton, sup_idem, adjoinChart_val]
  refine le_antisymm ?_
    (sup_le (adjoinChart_le_overlapChart B t) (adjoinChart_inv_le_overlapChart B t))
  intro x hx
  rw [overlapChart_val] at hx
  obtain ⟨n, hn⟩ := (Units.mk0 t ht).exists_isIntegral_adjoin_pow_mul (R := B.val) hx
  have hxeq : x = (t ^ n * x) * (t⁻¹) ^ n := by
    rw [mul_comm (t ^ n) x, mul_assoc, ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one]
  rw [hxeq]
  exact mul_mem
    ((le_sup_left : (adjoinChart B t).val ≤ (adjoinChart B t).val ⊔ (adjoinChart B t⁻¹).val) hn)
    (pow_mem ((le_sup_right : (adjoinChart B t⁻¹).val ≤
        (adjoinChart B t).val ⊔ (adjoinChart B t⁻¹).val)
      (adjoinChartGen B t⁻¹).property) n)

/-- If `B ∈ absolutelyIntegrallyClosedSubrings γ` and `b * (1 - t) = 1` for `b : B.val` and
`t : K`, then `adjoinChart B t` is the localization of `B.val` away from `b`. -/
theorem isLocalization_away_adjoinChart_of_mul_one_sub [IsAlgClosed K]
    (B : absolutelyIntegrallyClosedSubrings γ) {t : K} (b : B.val) (hb : (b : K) * (1 - t) = 1) :
    @IsLocalization.Away B.val _ b (adjoinChart B t).val _
      (Subring.inclusion (le_adjoinChart B t)).toAlgebra := by
  let : Algebra B.val (adjoinChart B t).val := (Subring.inclusion (le_adjoinChart B t)).toAlgebra
  have hb_unit : IsUnit (B.val.subtype b) := isUnit_iff_exists_inv.mpr ⟨1 - t, hb⟩
  let φ : Localization.Away b →+* K := IsLocalization.Away.lift b hb_unit
  have hφ_alg : ∀ r : B.val, φ (algebraMap B.val (Localization.Away b) r) = r :=
    IsLocalization.Away.lift_eq b hb_unit
  have hφ_inv : φ (IsLocalization.Away.invSelf b) = 1 - t := by
    rw [eq_inv_of_mul_eq_one_right hb, ← hφ_alg]
    exact eq_inv_of_mul_eq_one_right (by rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one])
  have : IsAbsolutelyIntegrallyClosed (Localization.Away b) :=
    IsAbsolutelyIntegrallyClosed.of_isLocalization (Submonoid.powers b)
  have : IsAbsolutelyIntegrallyClosed φ.range :=
    IsAbsolutelyIntegrallyClosed.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have hle : (adjoinChart B t).val ≤ φ.range :=
    (adjoinChart_val_le_iff B t).mpr
      ⟨fun r hr ↦ ⟨_, hφ_alg ⟨r, hr⟩⟩,
        by simpa using φ.range.sub_mem φ.range.one_mem ⟨IsLocalization.Away.invSelf b, hφ_inv⟩⟩
  refine IsLocalization.Away.mk b
    (isUnit_iff_exists_inv.mpr ⟨⟨1 - t, sub_mem (one_mem _)
      ((_root_.integralClosure _ K).algebraMap_mem
        (⟨t, Algebra.self_mem_adjoin_singleton B.val t⟩ : Algebra.adjoin B.val {t}))⟩,
      Subtype.ext hb⟩)
    (fun z ↦ ?_)
    (fun x y hxy ↦ ⟨0, by rw [Subring.inclusion_injective (le_adjoinChart B t) hxy]⟩)
  obtain ⟨u, hu⟩ : ∃ u : Localization.Away b, φ u = z := hle z.property
  obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj b u
  refine ⟨n, r, Subtype.ext ?_⟩
  simp only [Subring.coe_mul, Subring.coe_pow, RingHom.algebraMap_toAlgebra, Subring.coe_inclusion]
  rw [← hu, ← hφ_alg b, ← map_pow, ← map_mul, hr, hφ_alg]

/-- `overlapChart B t` is the localization of `adjoinChart B t` away from `t` when `t ≠ 0`. -/
theorem isLocalization_away_overlapChart [IsAlgClosed K]
    (B : absolutelyIntegrallyClosedSubrings γ) {t : K} (ht0 : t ≠ 0) :
    letI : Algebra (adjoinChart B t).val (overlapChart B t).val :=
      (Subring.inclusion (adjoinChart_le_overlapChart B t)).toAlgebra
    IsLocalization.Away (adjoinChartGen B t) (overlapChart B t).val := by
  let u : Kˣ := Units.mk0 t ht0
  -- Generalize `t⁻¹` to a free variable `w` so `rintro _ rfl` can rewrite inside the dependent
  -- `Algebra` and `IsLocalization.Away` types.
  have hloc : ∀ (w : K) (_ : w = ((u⁻¹ : Kˣ) : K))
      (hle : (_root_.integralClosure (Algebra.adjoin B.val {(u : K)}) K).toSubring ≤
        (_root_.integralClosure (Algebra.adjoin B.val ({(u : K), w} : Set K)) K).toSubring),
      letI : Algebra (_root_.integralClosure (Algebra.adjoin B.val {(u : K)}) K)
          (_root_.integralClosure (Algebra.adjoin B.val ({(u : K), w} : Set K)) K) :=
        (Subring.inclusion hle).toAlgebra
      IsLocalization.Away (u.integralClosureAdjoinGen B.val)
        (_root_.integralClosure (Algebra.adjoin B.val ({(u : K), w} : Set K)) K) := by
    rintro _ rfl hle
    let : Algebra (_root_.integralClosure (Algebra.adjoin B.val {(u : K)}) K)
        (_root_.integralClosure (Algebra.adjoin B.val {(u : K), ((u⁻¹ : Kˣ) : K)}) K) :=
      (Subring.inclusion hle).toAlgebra
    have : IsScalarTower (_root_.integralClosure (Algebra.adjoin B.val {(u : K)}) K)
        (_root_.integralClosure (Algebra.adjoin B.val {(u : K), ((u⁻¹ : Kˣ) : K)}) K) K :=
      IsScalarTower.of_algebraMap_eq' rfl
    exact u.isLocalization_away_integralClosure_adjoin_insert_inv (R := B.val)
  have heq : u.integralClosureAdjoinGen B.val = adjoinChartGen B t :=
    Subtype.ext (by simp [u])
  rw [← heq]
  exact hloc t⁻¹ (by simp [u]) (adjoinChart_le_overlapChart B t)

/-- `overlapChart B t` is the localization of `adjoinChart B t⁻¹` away from `t⁻¹` when `t ≠ 0`. -/
theorem isLocalization_away_inv_overlapChart [IsAlgClosed K]
    (B : absolutelyIntegrallyClosedSubrings γ) {t : K} (ht0 : t ≠ 0) :
    letI : Algebra (adjoinChart B t⁻¹).val (overlapChart B t).val :=
      (Subring.inclusion (adjoinChart_inv_le_overlapChart B t)).toAlgebra
    IsLocalization.Away (adjoinChartGen B t⁻¹) (overlapChart B t).val := by
  have hov : overlapChart B t⁻¹ = overlapChart B t :=
    Subtype.ext (by simp [overlapChart, Set.pair_comm])
  have hloc : ∀ (B₃ : absolutelyIntegrallyClosedSubrings γ) (_ : B₃ = overlapChart B t⁻¹)
      (hle : (adjoinChart B t⁻¹).val ≤ B₃.val),
      letI : Algebra (adjoinChart B t⁻¹).val B₃.val := (Subring.inclusion hle).toAlgebra
      IsLocalization.Away (adjoinChartGen B t⁻¹) B₃.val := by
    rintro _ rfl _
    exact isLocalization_away_overlapChart B (inv_ne_zero ht0)
  exact hloc (overlapChart B t) hov.symm (adjoinChart_inv_le_overlapChart B t)

/-- An integrally closed subring `U` of `K` contains `overlapChart B t` if and only if it
contains `B`, `t`, and `t⁻¹`. -/
theorem overlapChart_val_le_iff [IsAlgClosed K] (B : absolutelyIntegrallyClosedSubrings γ) (t : K)
    {U : Subring K} [IsIntegrallyClosedIn U K] :
    (overlapChart B t).val ≤ U ↔ B.val ≤ U ∧ t ∈ U ∧ t⁻¹ ∈ U := by
  rw [overlapChart_val, Subring.integralClosure_adjoin_toSubring_le_iff]
  simp [Algebra.algebraMap_ofSubsemiring_apply, IsMemLE.le_iff_mem_imp_mem]

/-- Given `B ∈ absolutelyIntegrallyClosedSubrings γ` and `t ∈ K` with `t ∉ B` and `t⁻¹ ∉ B`,
the constructed reciprocal adjunction charts `adjoinChart B t`, `adjoinChart B t⁻¹`, and
`overlapChart B t` form a splitting of `B`. -/
theorem isSplitting_adjoinChart [IsAlgClosed K] (B : absolutelyIntegrallyClosedSubrings γ) {t : K}
    (ht : t ∉ B.val) (ht_inv : t⁻¹ ∉ B.val) :
    IsSplitting B (adjoinChart B t) (adjoinChart B t⁻¹) (overlapChart B t) := by
  have hlt : ∀ {s : K}, s ∉ B.val → B < adjoinChart B s := fun {s} hs ↦
    lt_iff_le_not_ge.mpr ⟨le_adjoinChart B s, fun hle ↦ hs (hle (adjoinChartGen B s).property)⟩
  refine ⟨hlt ht, hlt ht_inv, overlapChart_val_eq_sup B t, fun V hV ↦ ?_⟩
  have : IsIntegrallyClosedIn V.toSubring K := inferInstanceAs (IsIntegrallyClosedIn V K)
  rw [adjoinChart_val_le_iff, adjoinChart_val_le_iff]
  exact (V.mem_or_inv_mem t).imp (And.intro hV) (And.intro hV)

/-- The functor `B ↦ LocallyConstant (Spec (B / J B)) Λ` on
`absolutelyIntegrallyClosedSubrings γ`. -/
-- Exposed so `obj` and `map` are definitionally visible in `locallyConstantFunctor_obj` and
-- `locallyConstantFunctor_map_apply` without `eqToHom` under Lean's `module` system.
@[expose]
def locallyConstantFunctor (J : Ideal D) (γ : D →+* K) (Λ : Type*) [AddCommGroup Λ] :
    absolutelyIntegrallyClosedSubrings γ ⥤ AddCommGrpCat where
  obj B := AddCommGrpCat.of (LocallyConstant (PrimeSpectrum (B.val ⧸ extendedIdeal J B)) Λ)
  map {B B'} l := AddCommGrpCat.ofHom
    (LocallyConstant.comapAddMonoidHom
      ⟨PrimeSpectrum.comap (Ideal.quotientMap (extendedIdeal J B')
          (Subring.inclusion l.le) (extendedIdeal_le_comap J l.le)),
        PrimeSpectrum.continuous_comap _⟩)
  map_id B := by
    apply AddCommGrpCat.hom_ext
    ext f p : 2
    simp only [AddCommGrpCat.hom_ofHom, AddCommGrpCat.hom_id, AddMonoidHom.id_apply,
      LocallyConstant.comapAddMonoidHom_apply, LocallyConstant.coe_comap, ContinuousMap.coe_mk,
      Function.comp_apply, quotientMap_inclusion_refl, PrimeSpectrum.comap_id]
  map_comp {B B' B''} f g := by
    apply AddCommGrpCat.hom_ext
    ext h p : 2
    simp only [AddCommGrpCat.hom_ofHom, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply,
      LocallyConstant.comapAddMonoidHom_apply, LocallyConstant.coe_comap, ContinuousMap.coe_mk,
      Function.comp_apply, quotientMap_inclusion_trans J f.le g.le, PrimeSpectrum.comap_comp]

/-- On objects, `locallyConstantFunctor J γ Λ` sends `B` to
`LocallyConstant (PrimeSpectrum (B / J B)) Λ`. -/
@[simp]
theorem locallyConstantFunctor_obj (J : Ideal D) (γ : D →+* K) (Λ : Type*) [AddCommGroup Λ]
    (B : absolutelyIntegrallyClosedSubrings γ) :
    (locallyConstantFunctor J γ Λ).obj B =
      AddCommGrpCat.of (LocallyConstant (PrimeSpectrum (B.val ⧸ extendedIdeal J B)) Λ) :=
  (rfl)

/-- On morphisms, `locallyConstantFunctor J γ Λ` acts by `LocallyConstant.comap` along
`PrimeSpectrum.comap` of `Ideal.quotientMap`. -/
@[simp]
theorem locallyConstantFunctor_map_apply (J : Ideal D) (γ : D →+* K) (Λ : Type*) [AddCommGroup Λ]
    {B B' : absolutelyIntegrallyClosedSubrings γ} (l : B ⟶ B')
    (f : LocallyConstant (PrimeSpectrum (B.val ⧸ extendedIdeal J B)) Λ) :
    (locallyConstantFunctor J γ Λ).map l f =
      f.comap ⟨PrimeSpectrum.comap (Ideal.quotientMap (extendedIdeal J B')
          (Subring.inclusion l.le) (extendedIdeal_le_comap J l.le)),
        PrimeSpectrum.continuous_comap _⟩ :=
  (rfl)

end absolutelyIntegrallyClosedSubrings

end AbsolutelyIntegrallyClosedSubringsPoset

section JointExistence

variable {D : Type*} [CommRing D] {K : Type*} [Field K] {γ : D →+* K}

/-- Every element of `overlapChart B t` is integral over the subalgebra generated by `t` and
`t⁻¹` over `B`. -/
private theorem isIntegral_adjoin_pair_overlapChart [IsAlgClosed K]
    (B : absolutelyIntegrallyClosedSubrings γ) (t : K)
    {hB₃ : B.val ≤ (absolutelyIntegrallyClosedSubrings.overlapChart B t).val}
    (t₁' t₂' : (absolutelyIntegrallyClosedSubrings.overlapChart B t).val) (ht₁' : (t₁' : K) = t)
    (ht₂' : (t₂' : K) = t⁻¹) (z : (absolutelyIntegrallyClosedSubrings.overlapChart B t).val) :
    letI : Algebra B.val (absolutelyIntegrallyClosedSubrings.overlapChart B t).val :=
      (Subring.inclusion hB₃).toAlgebra
    IsIntegral (Algebra.adjoin B.val
      ({t₁', t₂'} : Set (absolutelyIntegrallyClosedSubrings.overlapChart B t).val))
      z := by
  let : Algebra B.val (absolutelyIntegrallyClosedSubrings.overlapChart B t).val :=
    (Subring.inclusion hB₃).toAlgebra
  have : IsScalarTower B.val (absolutelyIntegrallyClosedSubrings.overlapChart B t).val K :=
    IsScalarTower.of_algebraMap_eq' rfl
  let L : Subalgebra B.val (absolutelyIntegrallyClosedSubrings.overlapChart B t).val :=
    Algebra.adjoin B.val
      ({t₁', t₂'} : Set (absolutelyIntegrallyClosedSubrings.overlapChart B t).val)
  let ιK : (absolutelyIntegrallyClosedSubrings.overlapChart B t).val →ₐ[B.val] K :=
    IsScalarTower.toAlgHom B.val (absolutelyIntegrallyClosedSubrings.overlapChart B t).val K
  -- `ιK` is the canonical subring inclusion `overlapChart B t → K`.
  have hι (a : (absolutelyIntegrallyClosedSubrings.overlapChart B t).val) : ιK a = (a : K) := rfl
  have hmap : L.map ιK = Algebra.adjoin B.val ({t, t⁻¹} : Set K) := by
    rw [← Algebra.adjoin_image, Set.image_pair, hι, hι, ht₁', ht₂']
  have hz : IsIntegral (L.map ιK) (ιK z) := by
    have hmem : (z : K) ∈ _root_.integralClosure (Algebra.adjoin B.val ({t, t⁻¹} : Set K)) K :=
      z.property
    rw [mem_integralClosure_iff, ← hmap, ← hι z] at hmem
    exact hmem
  let e : L ≃ₐ[B.val] L.map ιK := L.equivMapOfInjective ιK (Subring.subtype_injective _)
  let : Algebra L (L.map ιK) := e.toRingHom.toAlgebra
  let : Algebra L K := (ιK.toRingHom.comp L.val.toRingHom).toAlgebra
  have := IsScalarTower.of_algebraMap_eq' (R := L) (S := L.map ιK) (A := K) rfl
  have : Algebra.IsIntegral L (L.map ιK) := Algebra.isIntegral_of_surjective e.surjective
  let ιKL : (absolutelyIntegrallyClosedSubrings.overlapChart B t).val →ₐ[L] K :=
    { toRingHom := ιK.toRingHom, commutes' := fun _ ↦ rfl }
  exact (isIntegral_algHom_iff ιKL (Subring.subtype_injective _)).mp
    (isIntegral_trans (A := L.map ιK) (ιK z) hz)

/-- The preimage of a basic open `basicOpen (mk k)` under `comap (quotientMap …)` is
`basicOpen (mk (inclusion k))`. -/
private theorem preimage_comap_quotientMap_basicOpen (J : Ideal D)
    {B B' : absolutelyIntegrallyClosedSubrings γ} (hle : B ≤ B') (k : B.val) :
    PrimeSpectrum.comap (Ideal.quotientMap
        (absolutelyIntegrallyClosedSubrings.extendedIdeal J B')
        (Subring.inclusion hle)
        (absolutelyIntegrallyClosedSubrings.extendedIdeal_le_comap J hle)) ⁻¹'
      (PrimeSpectrum.basicOpen
        (Ideal.Quotient.mk (absolutelyIntegrallyClosedSubrings.extendedIdeal J B) k) : Set _) =
    (PrimeSpectrum.basicOpen (Ideal.Quotient.mk
      (absolutelyIntegrallyClosedSubrings.extendedIdeal J B') (Subring.inclusion hle k)) :
      Set _) := by
  have hpre := congrArg SetLike.coe (PrimeSpectrum.comap_basicOpen
    (Ideal.quotientMap (absolutelyIntegrallyClosedSubrings.extendedIdeal J B')
      (Subring.inclusion hle) (absolutelyIntegrallyClosedSubrings.extendedIdeal_le_comap J hle))
    (Ideal.Quotient.mk (absolutelyIntegrallyClosedSubrings.extendedIdeal J B) k))
  simpa only [TopologicalSpace.Opens.coe_comap, ContinuousMap.coe_mk, Ideal.quotientMap_mk]
    using hpre

/-- Gluing locally constant functions along the reciprocal-adjunction charts of a splitting via
line-chart clopen descent. -/
private theorem exists_comap_eq_and_comap_eq_of_adjoinChart [PreValuationRing D]
    (J : Ideal D) {Λ : Type*} {B B₁ B₂ B₃ : absolutelyIntegrallyClosedSubrings γ}
    (h_split : absolutelyIntegrallyClosedSubrings.IsSplitting B B₁ B₂ B₃)
    [Algebra B.val B₁.val] [Algebra B.val B₂.val] [Algebra B.val B₃.val]
    [Algebra B₁.val B₃.val] [Algebra B₂.val B₃.val]
    [IsScalarTower B.val B₁.val B₃.val] [IsScalarTower B.val B₂.val B₃.val]
    (h_map₁ : algebraMap B.val B₁.val = Subring.inclusion h_split.lt_left.le)
    (h_map₂ : algebraMap B.val B₂.val = Subring.inclusion h_split.lt_right.le)
    (h_map₃ : algebraMap B.val B₃.val =
      Subring.inclusion (h_split.lt_left.le.trans h_split.left_le))
    (h_map₁₃ : algebraMap B₁.val B₃.val = Subring.inclusion h_split.left_le)
    (h_map₂₃ : algebraMap B₂.val B₃.val = Subring.inclusion h_split.right_le)
    (t₁ : B₁.val) (t₂ : B₂.val)
    [IsLocalization.Away t₁ B₃.val] [IsLocalization.Away t₂ B₃.val]
    (hts : algebraMap B₁.val B₃.val t₁ * algebraMap B₂.val B₃.val t₂ = 1)
    (hD : ∀ z : B₃.val, IsIntegral (Algebra.adjoin B.val
      {algebraMap B₁.val B₃.val t₁, algebraMap B₂.val B₃.val t₂}) z)
    (x : LocallyConstant
      (PrimeSpectrum (B₁.val ⧸ absolutelyIntegrallyClosedSubrings.extendedIdeal J B₁)) Λ)
    (y : LocallyConstant
      (PrimeSpectrum (B₂.val ⧸ absolutelyIntegrallyClosedSubrings.extendedIdeal J B₂)) Λ)
    (hxy :
      x.comap ⟨PrimeSpectrum.comap (Ideal.quotientMap _
          (Subring.inclusion h_split.left_le)
          (absolutelyIntegrallyClosedSubrings.extendedIdeal_le_comap J _)),
        PrimeSpectrum.continuous_comap _⟩ =
      y.comap ⟨PrimeSpectrum.comap (Ideal.quotientMap _
          (Subring.inclusion h_split.right_le)
          (absolutelyIntegrallyClosedSubrings.extendedIdeal_le_comap J _)),
        PrimeSpectrum.continuous_comap _⟩) :
    ∃ f : LocallyConstant
        (PrimeSpectrum (B.val ⧸ absolutelyIntegrallyClosedSubrings.extendedIdeal J B)) Λ,
      f.comap ⟨PrimeSpectrum.comap (Ideal.quotientMap _
          (Subring.inclusion h_split.lt_left.le)
          (absolutelyIntegrallyClosedSubrings.extendedIdeal_le_comap J _)),
        PrimeSpectrum.continuous_comap _⟩ = x ∧
      f.comap ⟨PrimeSpectrum.comap (Ideal.quotientMap _
          (Subring.inclusion h_split.lt_right.le)
          (absolutelyIntegrallyClosedSubrings.extendedIdeal_le_comap J _)),
        PrimeSpectrum.continuous_comap _⟩ = y := by
  have h_onto (u : B₁.val) (v : B₂.val)
      (huv : algebraMap B₁.val B₃.val u = algebraMap B₂.val B₃.val v) :
      (u, v) ∈ Set.range (algebraMap B.val (B₁.val × B₂.val)) := by
    rw [h_map₁₃, h_map₂₃] at huv
    obtain ⟨a, ha₁, ha₂⟩ := Subring.exists_inclusion_eq_and_inclusion_eq
      h_split.lt_left.le h_split.lt_right.le h_split.inf_eq.le u v (congrArg Subtype.val huv)
    exact ⟨a, Prod.ext (by simpa [h_map₁] using ha₁) (by simpa [h_map₂] using ha₂)⟩
  obtain ⟨f, hf₁, hf₂⟩ :=
    LocallyConstant.exists_apply_eq_and_apply_eq_of_fibers (h_split.mem_range_comap_or J) x y
    fun c ↦ by
      obtain ⟨k, hk₁, hk₂⟩ := exists_eq_basicOpen_of_isClopen_of_preimage_eq
        (absolutelyIntegrallyClosedSubrings.extendedIdeal J B) t₁ t₂ hts hD
        h_onto
        (fun x hx y hy ↦ by
          have hxy' : (x, y) ∈ (absolutelyIntegrallyClosedSubrings.extendedIdeal J B).map
              ((algebraMap B.val B₃.val).prod (algebraMap B.val B₃.val)) := by
            apply (Ideal.ideal_prod_eq _).ge
            rw [Ideal.mem_prod,
              (absolutelyIntegrallyClosedSubrings.extendedIdeal J B).map_map,
              (absolutelyIntegrallyClosedSubrings.extendedIdeal J B).map_map,
              RingHom.fst_comp_prod, RingHom.snd_comp_prod]
            exact ⟨hx, hy⟩
          obtain ⟨i, hi, ⟨α, β⟩, hdiv⟩ :=
            absolutelyIntegrallyClosedSubrings.exists_mem_extendedIdeal_dvd J B _ hxy'
          obtain ⟨hα, hβ⟩ := Prod.mk.inj hdiv
          exact ⟨i, hi, ⟨α, hα⟩, ⟨β, hβ⟩⟩)
        (h_map₁ ▸ absolutelyIntegrallyClosedSubrings.map_extendedIdeal J h_split.lt_left.le)
        (h_map₂ ▸ absolutelyIntegrallyClosedSubrings.map_extendedIdeal J h_split.lt_right.le)
        (h_map₃ ▸ absolutelyIntegrallyClosedSubrings.map_extendedIdeal J
          (h_split.lt_left.le.trans h_split.left_le))
        (h_map₁₃ ▸ absolutelyIntegrallyClosedSubrings.extendedIdeal_le_comap J h_split.left_le)
        (h_map₂₃ ▸ absolutelyIntegrallyClosedSubrings.extendedIdeal_le_comap J h_split.right_le)
        (x.isLocallyConstant.isClopen_fiber c) (y.isLocallyConstant.isClopen_fiber c)
        (by
          simp only [h_map₁₃, h_map₂₃]
          exact Set.ext fun p ↦ (LocallyConstant.congr_fun hxy p).congr_left)
      refine ⟨(PrimeSpectrum.basicOpen
          (Ideal.Quotient.mk (absolutelyIntegrallyClosedSubrings.extendedIdeal J B) k) :
          Set _), (PrimeSpectrum.basicOpen _).isOpen, ?_, ?_⟩
      · rw [preimage_comap_quotientMap_basicOpen J h_split.lt_left.le k, ← h_map₁]
        exact hk₁
      · rw [preimage_comap_quotientMap_basicOpen J h_split.lt_right.le k, ← h_map₂]
        exact hk₂
  exact ⟨f, LocallyConstant.ext hf₁, LocallyConstant.ext hf₂⟩

/-- **Splitting dichotomy for an absolutely integrally closed subring.** If `S` is an absolutely
integrally closed subring of a field `K` that is not a valuation ring (`¬∀ x : K, x ∈ S ∨ x⁻¹ ∈ S`)
and `I` is an ideal of `S`, then there exists `t : K` with `t ∉ S` and `t⁻¹ ∉ S` such that either
`S` is local, or some `b : S` satisfies `(b : K) * (1 - t) = 1` and either `b * (b - 1) ∈ I` or
every `r ∈ I` admits `ε : S` with `ε + r * ε ^ 2 = 1`. -/
private theorem exists_notMem_and_inv_notMem_of_isAbsolutelyIntegrallyClosed {K : Type*} [Field K]
    (S : Subring K) [hS : TauCeti.IsAbsolutelyIntegrallyClosed S] (I : Ideal S)
    (hnot : ¬∀ x : K, x ∈ S ∨ x⁻¹ ∈ S) :
    ∃ t : K, t ∉ S ∧ t⁻¹ ∉ S ∧
      ((∃ b : S, (b : K) * (1 - t) = 1 ∧
          (b * (b - 1) ∈ I ∨ ∀ r ∈ I, ∃ ε : S, ε + r * ε ^ 2 = 1)) ∨
        IsLocalRing S) := by
  by_contra hnone
  have hunit : ∀ b : S, (b * (b - 1) ∈ I ∨ ∀ r ∈ I, ∃ ε : S, ε + r * ε ^ 2 = 1) →
      IsUnit b ∨ IsUnit (1 - b) := fun b hb ↦ by
    by_contra h
    push Not at h
    obtain ⟨t, ht, ht_inv, hmul⟩ := Subring.exists_notMem_and_inv_notMem_of_not_isUnit b h.1 h.2
    exact hnone ⟨t, ht, ht_inv, Or.inl ⟨b, hmul, hb⟩⟩
  have hsolve : ∀ r ∈ I, ∃ ε : S, ε + r * ε ^ 2 = 1 := fun r hr ↦ by
    nontriviality S
    let p : Polynomial S := Polynomial.X ^ 2 - Polynomial.X - Polynomial.C r
    have hp_monic : p.Monic := by dsimp only [p]; monicity!
    have hp_deg : 0 < p.natDegree := by
      have : p.natDegree = 2 := by dsimp only [p]; compute_degree!
      omega
    obtain ⟨ρ, hρ⟩ := hS.exists_root p hp_monic hp_deg
    have hprod : ρ * (ρ - 1) = r := by
      have h0 : ρ ^ 2 - ρ - r = 0 := by simpa [p, Polynomial.IsRoot] using hρ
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

/-- Translate the splitting dichotomy branch for `t ∉ B, t⁻¹ ∉ B` into the line-chart hypothesis
on `adjoinChart B t` and `adjoinChart B t⁻¹`. -/
private theorem lineChart_cases_of_dichotomy [IsAlgClosed K] (J : Ideal D)
    (B : absolutelyIntegrallyClosedSubrings γ) {t : K} (ht : t ∉ B.val) (ht_inv : t⁻¹ ∉ B.val)
    (t₁ : (absolutelyIntegrallyClosedSubrings.adjoinChart B t).val) (ht₁ : (t₁ : K) = t)
    (t₂ : (absolutelyIntegrallyClosedSubrings.adjoinChart B t⁻¹).val) (ht₂ : (t₂ : K) = t⁻¹)
    (h_case : (∃ b : B.val, (b : K) * (1 - t) = 1 ∧
        (b * (b - 1) ∈ absolutelyIntegrallyClosedSubrings.extendedIdeal J B ∨
          ∀ r ∈ absolutelyIntegrallyClosedSubrings.extendedIdeal J B,
            ∃ ε : B.val, ε + r * ε ^ 2 = 1)) ∨
      IsLocalRing B.val) :
    let h_split := absolutelyIntegrallyClosedSubrings.isSplitting_adjoinChart B ht ht_inv
    letI : Algebra B.val (absolutelyIntegrallyClosedSubrings.adjoinChart B t).val :=
      (Subring.inclusion h_split.lt_left.le).toAlgebra
    letI : Algebra B.val (absolutelyIntegrallyClosedSubrings.adjoinChart B t⁻¹).val :=
      (Subring.inclusion h_split.lt_right.le).toAlgebra
    (∃ b : B.val, algebraMap B.val _ b * (1 - t₁) = 1 ∧
        (algebraMap B.val _ b - 1) * (t₂ - 1) = 1 ∧
        IsLocalization.Away b (absolutelyIntegrallyClosedSubrings.adjoinChart B t).val ∧
        (b * (b - 1) ∈ absolutelyIntegrallyClosedSubrings.extendedIdeal J B ∨
          ∀ r ∈ absolutelyIntegrallyClosedSubrings.extendedIdeal J B,
            ∃ ε : B.val, ε + r * ε ^ 2 = 1)) ∨
      IsLocalRing B.val := by
  intro h_split
  let : Algebra B.val (absolutelyIntegrallyClosedSubrings.adjoinChart B t).val :=
    (Subring.inclusion h_split.lt_left.le).toAlgebra
  let : Algebra B.val (absolutelyIntegrallyClosedSubrings.adjoinChart B t⁻¹).val :=
    (Subring.inclusion h_split.lt_right.le).toAlgebra
  have ht0 : t ≠ 0 := TauCeti.ne_zero_of_notMem ht
  exact h_case.imp_left fun ⟨b, hb, hb_case⟩ ↦
    ⟨b, Subtype.ext (by
        simpa [RingHom.algebraMap_toAlgebra, Subring.coe_inclusion, ht₁] using hb),
      Subtype.ext (by
        have hmul : (1 - (b : K)) * (1 - t⁻¹) = 1 :=
          TauCeti.one_sub_mul_one_sub_inv_eq_one ht0 hb
        simp only [Subring.coe_mul, AddSubgroupClass.coe_sub, OneMemClass.coe_one,
          RingHom.algebraMap_toAlgebra, Subring.coe_inclusion, ht₂]
        linear_combination hmul),
      absolutelyIntegrallyClosedSubrings.isLocalization_away_adjoinChart_of_mul_one_sub B b hb,
      hb_case⟩

/-- Given `t ∉ B, t⁻¹ ∉ B` satisfying the splitting dichotomy, the reciprocal-adjunction charts
`adjoinChart B t`, `adjoinChart B t⁻¹`, `overlapChart B t` satisfy Mayer–Vietoris exactness for
`locallyConstantFunctor J γ (ZMod ℓ)`. -/
private theorem isMayerVietorisExact_adjoinChart [IsAlgClosed K] [PreValuationRing D] (J : Ideal D)
    {ℓ : ℕ} (hℓ : IsUnit (ℓ : D)) (B : absolutelyIntegrallyClosedSubrings γ) {t : K}
    (ht : t ∉ B.val) (ht_inv : t⁻¹ ∉ B.val)
    (h_case : (∃ b : B.val, (b : K) * (1 - t) = 1 ∧
        (b * (b - 1) ∈ absolutelyIntegrallyClosedSubrings.extendedIdeal J B ∨
          ∀ r ∈ absolutelyIntegrallyClosedSubrings.extendedIdeal J B,
            ∃ ε : B.val, ε + r * ε ^ 2 = 1)) ∨
      IsLocalRing B.val) :
    let h_split := absolutelyIntegrallyClosedSubrings.isSplitting_adjoinChart B ht ht_inv
    (absolutelyIntegrallyClosedSubrings.locallyConstantFunctor J γ (ZMod ℓ)).IsMayerVietorisExact
      h_split.lt_left.le h_split.lt_right.le h_split.left_le h_split.right_le := by
  -- Phase 1: equip the three charts with inclusion algebras, away localizations, and integrality.
  intro h_split
  have ht0 : t ≠ 0 := TauCeti.ne_zero_of_notMem ht
  let B₁ := absolutelyIntegrallyClosedSubrings.adjoinChart B t
  let B₂ := absolutelyIntegrallyClosedSubrings.adjoinChart B t⁻¹
  let B₃ := absolutelyIntegrallyClosedSubrings.overlapChart B t
  let t₁ : B₁.val := absolutelyIntegrallyClosedSubrings.adjoinChartGen B t
  let t₂ : B₂.val := absolutelyIntegrallyClosedSubrings.adjoinChartGen B t⁻¹
  let : Algebra B.val B₁.val := (Subring.inclusion h_split.lt_left.le).toAlgebra
  let : Algebra B.val B₂.val := (Subring.inclusion h_split.lt_right.le).toAlgebra
  let : Algebra B.val B₃.val :=
    (Subring.inclusion (h_split.lt_left.le.trans h_split.left_le)).toAlgebra
  let : Algebra B₁.val B₃.val := (Subring.inclusion h_split.left_le).toAlgebra
  let : Algebra B₂.val B₃.val := (Subring.inclusion h_split.right_le).toAlgebra
  have : IsScalarTower B.val B₁.val B₃.val := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower B.val B₂.val B₃.val := IsScalarTower.of_algebraMap_eq' rfl
  have : IsLocalization.Away t₁ B₃.val :=
    absolutelyIntegrallyClosedSubrings.isLocalization_away_overlapChart B ht0
  have : IsLocalization.Away t₂ B₃.val :=
    absolutelyIntegrallyClosedSubrings.isLocalization_away_inv_overlapChart B ht0
  have hts : algebraMap B₁.val B₃.val t₁ * algebraMap B₂.val B₃.val t₂ = 1 :=
    Subtype.ext (by simp [RingHom.algebraMap_toAlgebra, Subring.coe_inclusion, t₁, t₂,
      mul_inv_cancel₀ ht0])
  have hD : ∀ z : B₃.val,
      IsIntegral (Algebra.adjoin B.val {algebraMap B₁.val B₃.val t₁, algebraMap B₂.val B₃.val t₂})
        z :=
    fun z ↦ isIntegral_adjoin_pair_overlapChart B t (algebraMap B₁.val B₃.val t₁)
      (algebraMap B₂.val B₃.val t₂) rfl rfl z
  -- Phase 2: assemble left injectivity, middle gluing, and right Kummer surjectivity.
  refine ⟨fun f hf₁ hf₂ ↦ h_split.eq_zero_of_comap_eq_zero J f hf₁ hf₂,
    fun x y hxy ↦ exists_comap_eq_and_comap_eq_of_adjoinChart J h_split
      rfl rfl rfl rfl rfl t₁ t₂ hts hD x y hxy,
    fun z ↦ by
      have hℓB : IsUnit (ℓ : B.val) := by
        simpa using hℓ.map (absolutelyIntegrallyClosedSubrings.toRingHom B)
      have hI : ∀ x ∈ (absolutelyIntegrallyClosedSubrings.extendedIdeal J B).map
          (algebraMap B.val B₃.val),
          ∃ i ∈ absolutelyIntegrallyClosedSubrings.extendedIdeal J B,
            algebraMap B.val B₃.val i ∣ x :=
        fun _ hx ↦ absolutelyIntegrallyClosedSubrings.exists_mem_extendedIdeal_dvd J B _ hx
      have hJ := absolutelyIntegrallyClosedSubrings.map_extendedIdeal J h_split.lt_left.le
      have hL := absolutelyIntegrallyClosedSubrings.map_extendedIdeal J h_split.lt_right.le
      have hK := absolutelyIntegrallyClosedSubrings.map_extendedIdeal J
        (h_split.lt_left.le.trans h_split.left_le)
      have hJK := absolutelyIntegrallyClosedSubrings.extendedIdeal_le_comap J h_split.left_le
      have hLK := absolutelyIntegrallyClosedSubrings.extendedIdeal_le_comap J h_split.right_le
      obtain ⟨b, hb, hb_sub, h_away, hb_case⟩ | h_local :=
        lineChart_cases_of_dichotomy J B ht ht_inv t₁ rfl t₂ rfl h_case
      · exact exists_locallyConstant_eq_comap_sub_comap_of_away
          (absolutelyIntegrallyClosedSubrings.extendedIdeal J B) t₁ t₂ hℓB hb hb_sub hb_case
          hI hJ hL hK hJK hLK z
      · exact exists_locallyConstant_eq_comap_sub_comap_of_isLocalRing
          (absolutelyIntegrallyClosedSubrings.extendedIdeal J B) t₁ t₂ hts hD hℓB
          hI hJ hL hK hJK hLK z⟩

/-- **Joint existence of a splitting and Mayer–Vietoris exactness.** Over an algebraically closed
field `K`, a pre-valuation ring `D` with `γ : D →+* K`, an ideal `J` of `D`, and a natural number
`ℓ` invertible in `D`, every non-valuation `B ∈ absolutelyIntegrallyClosedSubrings γ` admits a
splitting `B₁, B₂, B₃` on which `locallyConstantFunctor J γ (ZMod ℓ)` is Mayer–Vietoris exact. -/
theorem absolutelyIntegrallyClosedSubrings.exists_isSplitting_isMayerVietorisExact [IsAlgClosed K]
    [PreValuationRing D] (J : Ideal D) {ℓ : ℕ} (hℓ : IsUnit (ℓ : D))
    (B : absolutelyIntegrallyClosedSubrings γ) (hB : ¬∀ x : K, x ∈ B.val ∨ x⁻¹ ∈ B.val) :
    ∃ (B₁ B₂ B₃ : absolutelyIntegrallyClosedSubrings γ)
      (h_split : absolutelyIntegrallyClosedSubrings.IsSplitting B B₁ B₂ B₃),
      (absolutelyIntegrallyClosedSubrings.locallyConstantFunctor J γ (ZMod ℓ)).IsMayerVietorisExact
        h_split.lt_left.le h_split.lt_right.le h_split.left_le h_split.right_le := by
  obtain ⟨t, ht, ht_inv, h_case⟩ :=
    exists_notMem_and_inv_notMem_of_isAbsolutelyIntegrallyClosed B.val
      (absolutelyIntegrallyClosedSubrings.extendedIdeal J B) hB
  exact ⟨absolutelyIntegrallyClosedSubrings.adjoinChart B t,
    absolutelyIntegrallyClosedSubrings.adjoinChart B t⁻¹,
    absolutelyIntegrallyClosedSubrings.overlapChart B t,
    absolutelyIntegrallyClosedSubrings.isSplitting_adjoinChart B ht ht_inv,
    isMayerVietorisExact_adjoinChart J hℓ B ht ht_inv h_case⟩

end JointExistence

end TauCeti
