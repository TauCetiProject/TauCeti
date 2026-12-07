/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.Tactic.TFAE
import TauCeti.RingTheory.FractionalIdeal.Inverse

/-!
# Prüfer domains

A Prüfer domain is an integral domain `R` in which every nonzero finitely generated ideal is
invertible, as a fractional ideal of the fraction field of `R`. This file defines the class and
proves the first characterizations: by ideals with two generators, by localizations, and the
comparison with Dedekind domains. Fields, principal ideal domains, Bézout domains, valuation rings
and Dedekind domains are Prüfer domains.

## Main definitions

* `TauCeti.IsPruferDomain R`: every nonzero finitely generated ideal of `R` is a unit in
  `FractionalIdeal R⁰ (FractionRing R)`.

## Main statements

* `TauCeti.isPruferDomain_iff`: the definition for an arbitrary fraction field `K` of `R`.
* `TauCeti.IsPruferDomain.coeIdeal_mul_inv`: `I * I⁻¹ = 1` for a nonzero finitely generated
  ideal `I`.
* `TauCeti.IsPruferDomain.of_isBezout`, `TauCeti.IsPruferDomain.of_isDedekindDomain`: Bézout
  domains and Dedekind domains are Prüfer domains.
* `TauCeti.IsPruferDomain.valuationRing_localizationAtPrime`: the localizations of a Prüfer
  domain at prime ideals are valuation rings.
* `TauCeti.isPruferDomain_iff_span_pair`: it suffices that every nonzero ideal with two
  generators is invertible.
* `TauCeti.isPruferDomain_tfae_valuationRing_localization`: `R` is a Prüfer domain exactly when
  its localization at every prime ideal is a valuation ring, exactly when its localization at
  every maximal ideal is a valuation ring.
* `TauCeti.isDedekindDomain_iff_isPruferDomain_and_isNoetherianRing`: the Dedekind domains are
  the Noetherian Prüfer domains.

## References

* F. Gotti, *Ideal theory and Prüfer domains: Prüfer domains I*, lecture notes, MIT,
  [author's page](https://math.mit.edu/~fgotti/docs/Courses/B.%20Ideal%20Theory/14.%20Prufer%20Domains%20I/Prufer%20Domain%20I.pdf):
  Definition 1, Propositions 5 and 6.
-/

public section

open scoped nonZeroDivisors

namespace TauCeti

/-- A Prüfer domain is an integral domain in which every nonzero finitely generated ideal `I` is
invertible: its image in the fractional ideals of `FractionRing R` is a unit. -/
class IsPruferDomain (R : Type*) [CommRing R] [IsDomain R] : Prop where
  /-- Every nonzero finitely generated ideal is an invertible fractional ideal. -/
  isUnit_coeIdeal : ∀ I : Ideal R, I.FG → I ≠ ⊥ →
    IsUnit (I : FractionalIdeal R⁰ (FractionRing R))

variable {R : Type*} [CommRing R] [IsDomain R]

section FractionField

variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

variable (R K) in
/-- The definition of a Prüfer domain, for an arbitrary fraction field `K` of `R`. -/
theorem isPruferDomain_iff :
    IsPruferDomain R ↔ ∀ I : Ideal R, I.FG → I ≠ ⊥ → IsUnit (I : FractionalIdeal R⁰ K) := by
  have (I : Ideal R) : IsUnit (I : FractionalIdeal R⁰ K) ↔
      IsUnit (I : FractionalIdeal R⁰ (FractionRing R)) := by
    rw [← FractionalIdeal.canonicalEquiv_coeIdeal R⁰ K (FractionRing R) I]
    exact (isUnit_map_iff (FractionalIdeal.canonicalEquiv R⁰ K (FractionRing R)) _).symm
  simp only [this]
  exact ⟨fun h => h.isUnit_coeIdeal, fun h => ⟨h⟩⟩

variable (K) in
/-- In a Prüfer domain, a nonzero finitely generated ideal `I` satisfies `I * I⁻¹ = 1` as a
fractional ideal of any fraction field `K`. -/
theorem IsPruferDomain.coeIdeal_mul_inv [IsPruferDomain R] {I : Ideal R} (hI : I.FG)
    (h0 : I ≠ ⊥) : (I : FractionalIdeal R⁰ K) * (I : FractionalIdeal R⁰ K)⁻¹ = 1 :=
  (FractionalIdeal.mul_inv_cancel_iff_isUnit K).2 ((isPruferDomain_iff R K).1 ‹_› I hI h0)

end FractionField

/-- A Bézout domain is a Prüfer domain. -/
instance (priority := 100) IsPruferDomain.of_isBezout [IsBezout R] : IsPruferDomain R where
  isUnit_coeIdeal I hI h0 := by
    obtain ⟨x, rfl⟩ := (IsBezout.isPrincipal_of_FG I hI).principal
    have hx : x ≠ 0 := by
      rintro rfl
      simp at h0
    exact (FractionalIdeal.mul_inv_cancel_iff_isUnit _).1
      (FractionalIdeal.coeIdeal_span_singleton_mul_inv _ hx)

/-- A Dedekind domain is a Prüfer domain. -/
instance (priority := 100) IsPruferDomain.of_isDedekindDomain {A : Type*} [CommRing A]
    [IsDedekindDomain A] : IsPruferDomain A where
  isUnit_coeIdeal _ _ h0 := (FractionalIdeal.mul_inv_cancel_iff_isUnit _).1
    ((isDedekindDomain_iff_mul_inv_cancel (K := FractionRing A)).1 ‹_› _
      (FractionalIdeal.coeIdeal_ne_zero.2 h0))

/-- The Dedekind domains are the Noetherian Prüfer domains. -/
theorem isDedekindDomain_iff_isPruferDomain_and_isNoetherianRing :
    IsDedekindDomain R ↔ IsPruferDomain R ∧ IsNoetherianRing R := by
  refine ⟨fun _ => ⟨inferInstance, inferInstance⟩, fun ⟨hP, _⟩ => ?_⟩
  refine (isDedekindDomain_iff_mul_inv_cancel (K := FractionRing R)).2 fun I hI => ?_
  obtain ⟨a, J, ha, rfl⟩ := FractionalIdeal.exists_eq_spanSingleton_mul I
  have hJ : J ≠ ⊥ := by
    rintro rfl
    simp at hI
  have ha' : algebraMap R (FractionRing R) a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R _)).2 ha
  rw [FractionalIdeal.mul_inv_cancel_iff_isUnit]
  exact ((FractionalIdeal.mul_inv_cancel_iff_isUnit _).1
    (FractionalIdeal.spanSingleton_mul_inv _ (inv_ne_zero ha'))).mul
      (hP.isUnit_coeIdeal J (IsNoetherian.noetherian J) hJ)

section Local

/-- If `x * β = γ` in the fraction field with `β ∉ P`, then `x` lies in `R_P`. -/
private theorem isInteger_localization_of_mul_eq {P : Ideal R} [P.IsPrime] {x : FractionRing R}
    {β γ : R} (hβ : β ∉ P) (h : x * algebraMap R _ β = algebraMap R _ γ) :
    IsLocalization.IsInteger (Localization.AtPrime P) x := by
  refine ⟨IsLocalization.mk' _ γ (⟨β, hβ⟩ : P.primeCompl), ?_⟩
  have hβ0 : algebraMap R (FractionRing R) β ≠ 0 := by
    refine (map_ne_zero_iff _ (IsFractionRing.injective R _)).2 ?_
    rintro rfl
    exact hβ P.zero_mem
  apply mul_right_cancel₀ hβ0
  rw [h, IsScalarTower.algebraMap_apply R (Localization.AtPrime P) (FractionRing R) β,
    ← map_mul, IsLocalization.mk'_spec, ← IsScalarTower.algebraMap_apply]

/-- If the ideal `(a, b)` is invertible, then `1 = a u + b v` for some `u` and `v` in its
inverse. -/
private theorem exists_mul_add_mul_eq_one_of_isUnit {a b : R}
    (h : IsUnit ((Ideal.span {a, b} : Ideal R) : FractionalIdeal R⁰ (FractionRing R))) :
    ∃ u ∈ ((Ideal.span {a, b} : Ideal R) : FractionalIdeal R⁰ (FractionRing R))⁻¹,
      ∃ v ∈ ((Ideal.span {a, b} : Ideal R) : FractionalIdeal R⁰ (FractionRing R))⁻¹,
        algebraMap R _ a * u + algebraMap R _ b * v = 1 := by
  have h1 := (FractionalIdeal.mul_inv_cancel_iff_isUnit (FractionRing R)).2 h ▸
    FractionalIdeal.one_mem_one (S := R⁰) (P := FractionRing R)
  generalize ((Ideal.span {a, b} : Ideal R) : FractionalIdeal R⁰ (FractionRing R))⁻¹ = J at h1 ⊢
  rw [Ideal.span_insert, FractionalIdeal.coeIdeal_sup, FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.coeIdeal_span_singleton, add_mul, FractionalIdeal.mem_add] at h1
  obtain ⟨y, hy, z, hz, hyz⟩ := h1
  obtain ⟨u, hu, rfl⟩ := FractionalIdeal.mem_singleton_mul.1 hy
  obtain ⟨v, hv, rfl⟩ := FractionalIdeal.mem_singleton_mul.1 hz
  exact ⟨u, hu, v, hv, hyz⟩

/-- If every nonzero ideal `(a, b)` of `R` is invertible, then the localization of `R` at every
prime ideal is a valuation ring. -/
private theorem valuationRing_localization_of_isUnit_span_pair
    (h : ∀ a b : R, Ideal.span {a, b} ≠ ⊥ →
      IsUnit ((Ideal.span {a, b} : Ideal R) : FractionalIdeal R⁰ (FractionRing R)))
    (P : Ideal R) [P.IsPrime] : ValuationRing (Localization.AtPrime P) := by
  rw [ValuationRing.iff_isInteger_or_isInteger (Localization.AtPrime P) (FractionRing R)]
  intro x
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  by_cases ha : a = 0
  · subst ha
    left
    simpa using IsLocalization.isInteger_zero
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hI : Ideal.span {a, b} ≠ ⊥ := by
    rw [Ne, Ideal.span_eq_bot]
    push Not
    exact ⟨b, by simp, hb0⟩
  have hfa : algebraMap R (FractionRing R) a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R _)).2 ha
  have hfb : algebraMap R (FractionRing R) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R _)).2 hb0
  obtain ⟨u, hu, v, hv, huv⟩ := exists_mul_add_mul_eq_one_of_isUnit (h a b hI)
  have hint {w : FractionRing R}
      (hw : w ∈ ((Ideal.span {a, b} : Ideal R) : FractionalIdeal R⁰ (FractionRing R))⁻¹) {c : R}
      (hc : c ∈ Ideal.span {a, b}) : ∃ r : R, algebraMap R _ r = w * algebraMap R _ c :=
    (FractionalIdeal.mem_one_iff R⁰).1 <| FractionalIdeal.mul_mem_one_of_mem_inv hw
      ((FractionalIdeal.mem_coeIdeal _).2 ⟨c, hc, rfl⟩)
  have hamem : a ∈ Ideal.span {a, b} := Ideal.subset_span (by simp)
  have hbmem : b ∈ Ideal.span {a, b} := Ideal.subset_span (by simp)
  obtain ⟨α, hα⟩ := hint hu hamem
  obtain ⟨β, hβ⟩ := hint hv hbmem
  obtain ⟨γ, hγ⟩ := hint hv hamem
  obtain ⟨δ, hδ⟩ := hint hu hbmem
  have hαβ : α + β = 1 := IsFractionRing.injective R (FractionRing R) <| by
    rw [map_add, hα, hβ, map_one, ← huv]
    ring
  by_cases hβP : β ∈ P
  · have hαP : α ∉ P := fun hαP =>
      ‹P.IsPrime›.ne_top ((Ideal.eq_top_iff_one P).2 (hαβ ▸ P.add_mem hαP hβP))
    right
    refine isInteger_localization_of_mul_eq hαP (γ := δ) ?_
    rw [hα, hδ]
    field_simp
  · left
    refine isInteger_localization_of_mul_eq hβP (γ := γ) ?_
    rw [hβ, hγ]
    field_simp

/-- In a Prüfer domain, the localization at every prime ideal is a valuation ring. -/
instance IsPruferDomain.valuationRing_localizationAtPrime [IsPruferDomain R] (P : Ideal R)
    [P.IsPrime] : ValuationRing (Localization.AtPrime P) :=
  valuationRing_localization_of_isUnit_span_pair
    (fun _ _ h => IsPruferDomain.isUnit_coeIdeal _ (Submodule.fg_span (Set.toFinite _)) h) P

omit [IsDomain R] in
/-- If `a₁ ∣ s₁ * x` for all `x ∈ I₁`, `a₂ ∣ s₂ * x` for all `x ∈ I₂` and `a₁ ∣ t * a₂`, then
`a₁ ∣ s₁ * s₂ * t * x` for all `x ∈ I₁ ⊔ I₂`. -/
private theorem dvd_mul_of_mem_sup {I₁ I₂ : Ideal R} {a₁ a₂ s₁ s₂ t : R}
    (h₁ : ∀ x ∈ I₁, a₁ ∣ s₁ * x) (h₂ : ∀ x ∈ I₂, a₂ ∣ s₂ * x) (ht : a₁ ∣ t * a₂) :
    ∀ x ∈ I₁ ⊔ I₂, a₁ ∣ s₁ * s₂ * t * x := by
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  rw [mul_add]
  refine dvd_add ((h₁ y hy).trans ⟨s₂ * t, by ring⟩) ?_
  obtain ⟨d, hd⟩ := h₂ z hz
  obtain ⟨e, he⟩ := ht
  exact ⟨s₁ * e * d, by linear_combination (s₁ * t) * hd + (s₁ * d) * he⟩

/-- If `R_P` is a valuation ring, then a finitely generated ideal `I` has an element `a` and some
`s ∉ P` with `a ∣ s * x` for every `x ∈ I`: the ideal `I R_P` is generated by `a`. -/
private theorem exists_dvd_mul_of_fg {P : Ideal R} [P.IsPrime]
    [ValuationRing (Localization.AtPrime P)] {I : Ideal R} (hI : I.FG) :
    ∃ a ∈ I, ∃ s ∉ P, ∀ x ∈ I, a ∣ s * x := by
  have hP1 : (1 : R) ∉ P := fun h => ‹P.IsPrime›.ne_top ((Ideal.eq_top_iff_one P).2 h)
  induction I, hI using Submodule.fg_induction with
  | singleton x =>
    refine ⟨x, Submodule.mem_span_singleton_self x, 1, hP1, fun y hy => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact ⟨c, by rw [smul_eq_mul]; ring⟩
  | sup I₁ I₂ _ _ h₁ h₂ =>
    obtain ⟨a₁, ha₁, s₁, hs₁, h₁⟩ := h₁
    obtain ⟨a₂, ha₂, s₂, hs₂, h₂⟩ := h₂
    rcases ValuationRing.dvd_total (algebraMap R (Localization.AtPrime P) a₁)
      (algebraMap R _ a₂) with h | h
    · obtain ⟨t, ht, hdvd⟩ :=
        (IsLocalization.toLocalizationMap P.primeCompl (Localization.AtPrime P)).map_dvd_map.1 h
      exact ⟨a₁, Submodule.mem_sup_left ha₁, s₁ * s₂ * t,
        P.primeCompl.mul_mem (P.primeCompl.mul_mem hs₁ hs₂) ht, dvd_mul_of_mem_sup h₁ h₂ hdvd⟩
    · obtain ⟨t, ht, hdvd⟩ :=
        (IsLocalization.toLocalizationMap P.primeCompl (Localization.AtPrime P)).map_dvd_map.1 h
      refine ⟨a₂, Submodule.mem_sup_right ha₂, s₂ * s₁ * t,
        P.primeCompl.mul_mem (P.primeCompl.mul_mem hs₂ hs₁) ht, ?_⟩
      rw [sup_comm]
      exact dvd_mul_of_mem_sup h₂ h₁ hdvd

/-- If the localization of `R` at every maximal ideal is a valuation ring, then `R` is a Prüfer
domain. -/
private theorem isPruferDomain_of_valuationRing_localization
    (h : ∀ (P : Ideal R) [P.IsMaximal], ValuationRing (Localization P.primeCompl)) :
    IsPruferDomain R where
  isUnit_coeIdeal I hI h0 := FractionalIdeal.isUnit_of_forall_isMaximal fun M hM => by
    -- `Localization.AtPrime M` is the reducible abbreviation of `Localization M.primeCompl`.
    have := h M
    obtain ⟨a, ha, s, hs, hdvd⟩ := exists_dvd_mul_of_fg (P := M) hI
    have hs0 : s ≠ 0 := by
      rintro rfl
      exact hs M.zero_mem
    have ha0 : a ≠ 0 := by
      rintro rfl
      refine h0 (eq_bot_iff.2 fun x hx => ?_)
      exact (Ideal.mem_bot).2 ((mul_eq_zero.1 (zero_dvd_iff.1 (hdvd x hx))).resolve_left hs0)
    have hfa : algebraMap R (FractionRing R) a ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R _)).2 ha0
    refine ⟨s, hs, ?_⟩
    have hx : algebraMap R (FractionRing R) s / algebraMap R _ a ∈
        (I : FractionalIdeal R⁰ (FractionRing R))⁻¹ := by
      rw [FractionalIdeal.inv_eq,
        FractionalIdeal.mem_div_iff_of_ne_zero (FractionalIdeal.coeIdeal_ne_zero.2 h0)]
      intro y hy
      obtain ⟨c, hc, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hy
      obtain ⟨r, hr⟩ := hdvd c hc
      refine (FractionalIdeal.mem_one_iff R⁰).2 ⟨r, ?_⟩
      rw [div_mul_eq_mul_div, ← map_mul, hr, map_mul]
      field_simp
    rw [← mul_div_cancel₀ (algebraMap R (FractionRing R) s) hfa]
    exact FractionalIdeal.mul_mem_mul ((FractionalIdeal.mem_coeIdeal _).2 ⟨a, ha, rfl⟩) hx

variable (R)

/-- A domain is a Prüfer domain exactly when its localization at every prime ideal is a
valuation ring, exactly when its localization at every maximal ideal is a valuation ring. The
third condition is the hypothesis of
`Module.Flat.flat_iff_torsion_eq_bot_of_valuationRing_localization_isMaximal`. -/
theorem isPruferDomain_tfae_valuationRing_localization :
    List.TFAE
      [IsPruferDomain R,
        ∀ (P : Ideal R) [P.IsPrime], ValuationRing (Localization.AtPrime P),
        ∀ (P : Ideal R) [P.IsMaximal], ValuationRing (Localization P.primeCompl)] := by
  tfae_have 1 → 2 := fun _ _ _ => inferInstance
  -- `Localization.AtPrime P` is the reducible abbreviation of `Localization P.primeCompl`.
  tfae_have 2 → 3 := fun h P _ => h P
  tfae_have 3 → 1 := isPruferDomain_of_valuationRing_localization
  tfae_finish

/-- A domain is a Prüfer domain exactly when every nonzero ideal with two generators is
invertible. -/
theorem isPruferDomain_iff_span_pair :
    IsPruferDomain R ↔ ∀ a b : R, Ideal.span {a, b} ≠ ⊥ →
      IsUnit ((Ideal.span {a, b} : Ideal R) : FractionalIdeal R⁰ (FractionRing R)) :=
  ⟨fun _ _ _ h => IsPruferDomain.isUnit_coeIdeal _ (Submodule.fg_span (Set.toFinite _)) h,
    fun h => isPruferDomain_of_valuationRing_localization fun P _ =>
      valuationRing_localization_of_isUnit_span_pair h P⟩

end Local

end TauCeti
