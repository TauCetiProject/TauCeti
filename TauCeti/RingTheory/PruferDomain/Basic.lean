/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
import TauCeti.RingTheory.FractionalIdeal.Inverse
import TauCeti.RingTheory.FractionalIdeal.SpanFinset
import TauCeti.RingTheory.Localization.Defs
import TauCeti.RingTheory.Localization.Ideal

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

* `TauCeti.isPruferDomain_iff`: the definition for an arbitrary fraction ring `K` of `R`.
* `TauCeti.IsPruferDomain.coeIdeal_mul_inv`: `I * I⁻¹ = 1` for a nonzero finitely generated
  ideal `I`.
* `TauCeti.IsPruferDomain.isUnit_of_fg`: every nonzero finitely generated fractional ideal is
  invertible.
* `TauCeti.IsPruferDomain.of_isBezout`, `TauCeti.IsPruferDomain.of_isDedekindDomain`: Bézout
  domains and Dedekind domains are Prüfer domains.
* `Ideal.valuationRing_localizationAtPrime`, `Ideal.valuationRing_of_isLocalizationAtPrime`: the
  localizations of a Prüfer domain at prime ideals are valuation rings.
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
* The Dedekind case (`TauCeti.IsPruferDomain.of_isDedekindDomain` and
  `TauCeti.isDedekindDomain_iff_isPruferDomain_and_isNoetherianRing`) rests on Mathlib's
  characterization `isDedekindDomain_iff_mul_inv_cancel` of Dedekind domains by invertibility of
  nonzero fractional ideals; the converse reduces a fractional ideal to an ideal by
  `FractionalIdeal.exists_eq_spanSingleton_mul`, as in Mathlib's proof of
  `isDedekindDomain_iff_isDedekindDomainInv`.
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

variable (R) in
/-- The definition of a Prüfer domain, for an arbitrary fraction ring `K` of `R`. -/
theorem isPruferDomain_iff (K : Type*) [CommRing K] [Algebra R K] [IsFractionRing R K] :
    IsPruferDomain R ↔ ∀ I : Ideal R, I.FG → I ≠ ⊥ → IsUnit (I : FractionalIdeal R⁰ K) := by
  have (I : Ideal R) : IsUnit (I : FractionalIdeal R⁰ K) ↔
      IsUnit (I : FractionalIdeal R⁰ (FractionRing R)) := by
    rw [← FractionalIdeal.canonicalEquiv_coeIdeal R⁰ K (FractionRing R) I]
    exact (isUnit_map_iff (FractionalIdeal.canonicalEquiv R⁰ K (FractionRing R)) _).symm
  simp only [this]
  exact ⟨fun h => h.isUnit_coeIdeal, fun h => ⟨h⟩⟩

section FractionField

variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

variable (K) in
/-- In a Prüfer domain, a nonzero finitely generated ideal `I` satisfies `I * I⁻¹ = 1` as a
fractional ideal of any fraction field `K`. -/
theorem IsPruferDomain.coeIdeal_mul_inv [IsPruferDomain R] {I : Ideal R} (hI : I.FG)
    (h0 : I ≠ ⊥) : (I : FractionalIdeal R⁰ K) * (I : FractionalIdeal R⁰ K)⁻¹ = 1 :=
  (FractionalIdeal.mul_inv_cancel_iff_isUnit K).2 ((isPruferDomain_iff R K).1 ‹_› I hI h0)

/-- In a Prüfer domain, every nonzero finitely generated fractional ideal is invertible. -/
theorem IsPruferDomain.isUnit_of_fg [IsPruferDomain R] {I : FractionalIdeal R⁰ K}
    (hI : (I : Submodule R K).FG) (h0 : I ≠ 0) : IsUnit I := by
  obtain ⟨a, J, ha, rfl⟩ := FractionalIdeal.exists_eq_spanSingleton_mul I
  have ha' : algebraMap R K a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 ha
  -- `J = a * I` is finitely generated, as the image of `J` in `K` is.
  have hJ : (J : FractionalIdeal R⁰ K) = FractionalIdeal.spanSingleton R⁰ (algebraMap R K a) *
      (FractionalIdeal.spanSingleton R⁰ (algebraMap R K a)⁻¹ * J) := by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha', map_one, one_mul]
  have hJfg : J.FG := by
    refine (IsLocalization.coeSubmodule_fg K (IsFractionRing.injective R K) J).1 ?_
    rw [← FractionalIdeal.coeToSubmodule_coeIdeal, hJ, FractionalIdeal.coeToSubmodule_mul,
      FractionalIdeal.coeToSubmodule_spanSingleton]
    exact (Submodule.fg_span_singleton _).mul hI
  have hJ0 : J ≠ ⊥ := by
    rintro rfl
    simp at h0
  exact ((FractionalIdeal.mul_inv_cancel_iff_isUnit _).1
    (FractionalIdeal.spanSingleton_mul_inv _ (inv_ne_zero ha'))).mul
      ((isPruferDomain_iff R K).1 ‹_› J hJfg hJ0)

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
  refine ⟨fun _ => ⟨inferInstance, inferInstance⟩, fun ⟨_, _⟩ => ?_⟩
  refine (isDedekindDomain_iff_mul_inv_cancel (K := FractionRing R)).2 fun I hI => ?_
  rw [FractionalIdeal.mul_inv_cancel_iff_isUnit]
  -- Over a Noetherian ring every fractional ideal is finitely generated.
  have := FractionalIdeal.isNoetherian I
  exact IsPruferDomain.isUnit_of_fg ((Submodule.fg_top _).1 (IsNoetherian.noetherian ⊤)) hI

section Local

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
  have hspan := FractionalIdeal.spanFinset_univ_algebraMap_pair (K := FractionRing R) a b
  obtain ⟨w, hw, huv⟩ := FractionalIdeal.exists_mem_inv_mul_add_mul_eq_one (hspan ▸ h a b hI)
  rw [hspan] at hw
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at huv
  have hint {w : FractionRing R}
      (hw : w ∈ ((Ideal.span {a, b} : Ideal R) : FractionalIdeal R⁰ (FractionRing R))⁻¹) {c : R}
      (hc : c ∈ Ideal.span {a, b}) : ∃ r : R, algebraMap R _ r = w * algebraMap R _ c :=
    (FractionalIdeal.mem_one_iff R⁰).1 <| FractionalIdeal.mul_mem_one_of_mem_inv hw
      ((FractionalIdeal.mem_coeIdeal _).2 ⟨c, hc, rfl⟩)
  have hamem : a ∈ Ideal.span {a, b} := Ideal.subset_span (by simp)
  have hbmem : b ∈ Ideal.span {a, b} := Ideal.subset_span (by simp)
  obtain ⟨α, hα⟩ := hint (hw 0) hamem
  obtain ⟨β, hβ⟩ := hint (hw 1) hbmem
  obtain ⟨γ, hγ⟩ := hint (hw 1) hamem
  obtain ⟨δ, hδ⟩ := hint (hw 0) hbmem
  have hαβ : α + β = 1 := IsFractionRing.injective R (FractionRing R) <| by
    rw [map_add, hα, hβ, map_one, ← huv]
  by_cases hβP : β ∈ P
  · have hαP : α ∉ P := fun hαP =>
      ‹P.IsPrime›.ne_top ((Ideal.eq_top_iff_one P).2 (hαβ ▸ P.add_mem hαP hβP))
    right
    refine IsLocalization.isInteger_of_mul_algebraMap_eq P.primeCompl _
      (P.mem_primeCompl_iff.2 hαP) (γ := δ) ?_
    rw [hα, hδ]
    field_simp
  · left
    refine IsLocalization.isInteger_of_mul_algebraMap_eq P.primeCompl _
      (P.mem_primeCompl_iff.2 hβP) (γ := γ) ?_
    rw [hβ, hγ]
    field_simp

/-- In a Prüfer domain, the localization at every prime ideal is a valuation ring. -/
instance _root_.Ideal.valuationRing_localizationAtPrime [IsPruferDomain R] (P : Ideal R)
    [P.IsPrime] : ValuationRing (Localization.AtPrime P) :=
  valuationRing_localization_of_isUnit_span_pair
    (fun _ _ h => IsPruferDomain.isUnit_coeIdeal _ (Submodule.fg_span (Set.toFinite _)) h) P

/-- In a Prüfer domain, every localization `S` of `R` at a prime ideal `P` is a valuation ring. -/
theorem _root_.Ideal.valuationRing_of_isLocalizationAtPrime [IsPruferDomain R] (P : Ideal R)
    [P.IsPrime] (S : Type*) [CommRing S] [IsDomain S] [Algebra R S]
    [IsLocalization.AtPrime S P] : ValuationRing S :=
  Function.Surjective.valuationRing
    (IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) S).toRingHom
    (IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) S).surjective

/-- If the localization of `R` at every maximal ideal is a valuation ring, then `R` is a Prüfer
domain. -/
private theorem isPruferDomain_of_valuationRing_localization
    (h : ∀ (P : Ideal R) [P.IsMaximal], ValuationRing (Localization P.primeCompl)) :
    IsPruferDomain R where
  isUnit_coeIdeal I hI h0 :=
    FractionalIdeal.isUnit_of_forall_isMaximal_exists_notMem_mem_mul_inv fun M hM => by
      -- `Localization.AtPrime M` is the reducible abbreviation of `Localization M.primeCompl`.
      have := h M
      -- `I R_M` is principal, generated by the image of some `a ∈ I`, and some `s ∉ M`
      -- multiplies `I` into `(a)`.
      obtain ⟨g, hg⟩ := (IsBezout.isPrincipal_of_FG _
        (hI.map (algebraMap R (Localization.AtPrime M)))).principal
      obtain ⟨a, ha, hspan⟩ := I.exists_mem_map_eq_span_singleton M.primeCompl hg
      obtain ⟨s, hs, hle⟩ :=
        Ideal.exists_notMem_smul_le_span_singleton_of_map_le (P := M) _ hI hspan.le
      have hdvd (x : R) (hx : x ∈ I) : a ∣ s * x :=
        Ideal.mem_span_singleton.1 (hle (Submodule.smul_mem_pointwise_smul x s I hx))
      have hs0 : s ≠ 0 := by
        rintro rfl
        exact hs M.zero_mem
      have ha0 : a ≠ 0 := by
        rintro rfl
        refine h0 (eq_bot_iff.2 fun x hx => ?_)
        exact (Ideal.mem_bot).2 ((mul_eq_zero.1 (zero_dvd_iff.1 (hdvd x hx))).resolve_left hs0)
      exact ⟨s, hs, FractionalIdeal.algebraMap_mem_coeIdeal_mul_inv_of_dvd ha ha0 hdvd⟩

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
