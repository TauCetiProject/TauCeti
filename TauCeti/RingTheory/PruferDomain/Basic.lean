/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FractionalIdeal.Inverse
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
import TauCeti.RingTheory.FractionalIdeal.Inverse
import TauCeti.RingTheory.FractionalIdeal.Operations
import TauCeti.RingTheory.Localization.Ideal
import TauCeti.RingTheory.Valuation.ValuationRing.Localization

/-!
# Prüfer domains

A Prüfer domain is an integral domain `R` in which every nonzero finitely generated ideal is
invertible, as a fractional ideal of the fraction field of `R`. This file defines the class and
proves the first characterizations: by ideals with two generators and by localizations. Fields,
principal ideal domains, Bézout domains and valuation rings are Prüfer domains. The comparison
with Dedekind domains is in `TauCeti/RingTheory/PruferDomain/Dedekind.lean`.

## Main definitions

* `TauCeti.IsPruferDomain R`: every nonzero finitely generated ideal of `R` is a unit in
  `FractionalIdeal R⁰ (FractionRing R)`.

## Main statements

* `TauCeti.isPruferDomain_iff`: the definition for an arbitrary fraction ring `K` of `R`.
* `TauCeti.IsPruferDomain.coeIdeal_mul_inv`: `I * I⁻¹ = 1` for a nonzero finitely generated
  ideal `I`.
* `TauCeti.IsPruferDomain.isUnit_of_fg`: every nonzero finitely generated fractional ideal is
  invertible.
* `TauCeti.IsPruferDomain.of_isBezout`: Bézout domains are Prüfer domains.
* `Ideal.valuationRing_localizationAtPrime`, `Ideal.valuationRing_of_isLocalizationAtPrime`: the
  localizations of a Prüfer domain at prime ideals are valuation rings.
* `TauCeti.IsPruferDomain.of_valuationRing_localization`: if the localization at every maximal
  ideal is a valuation ring, then `R` is a Prüfer domain.
* `TauCeti.isPruferDomain_iff_isUnit_span_pair`: it suffices that every nonzero ideal with two
  generators is invertible.
* `TauCeti.isPruferDomain_tfae_valuationRing_localization`: `R` is a Prüfer domain exactly when
  its localization at every prime ideal is a valuation ring, exactly when its localization at
  every maximal ideal is a valuation ring.

## References

* F. Gotti, *Ideal theory and Prüfer domains: Prüfer domains I*, lecture notes, MIT,
  [author's page](https://math.mit.edu/~fgotti/docs/Courses/B.%20Ideal%20Theory/14.%20Prufer%20Domains%20I/Prufer%20Domain%20I.pdf):
  Definition 1, Propositions 5 and 6.
* `TauCeti.IsPruferDomain.isUnit_of_fg` reduces a fractional ideal to its integral numerator
  `FractionalIdeal.num` by `FractionalIdeal.equivNumOfIsLocalization`, as in Mathlib's
  `FractionalIdeal.fg_of_isNoetherianRing`.
* The step from ideals with two generators to valuation rings is
  `ValuationRing.localization_of_isUnit_span_pair` in
  `TauCeti/RingTheory/Valuation/ValuationRing/Localization.lean`.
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

/-- In a Prüfer domain, a nonzero finitely generated ideal `I` satisfies `I * I⁻¹ = 1` as a
fractional ideal of any fraction field `K`. -/
theorem IsPruferDomain.coeIdeal_mul_inv (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    [IsPruferDomain R] {I : Ideal R} (hI : I.FG) (h0 : I ≠ ⊥) :
    (I : FractionalIdeal R⁰ K) * (I : FractionalIdeal R⁰ K)⁻¹ = 1 :=
  (FractionalIdeal.mul_inv_cancel_iff_isUnit K).2 ((isPruferDomain_iff R K).1 ‹_› I hI h0)

/-- In a Prüfer domain, every nonzero finitely generated fractional ideal is invertible. -/
theorem IsPruferDomain.isUnit_of_fg {K : Type*} [CommRing K] [Algebra R K] [IsFractionRing R K]
    [IsPruferDomain R] {I : FractionalIdeal R⁰ K} (hI : (I : Submodule R K).FG) (h0 : I ≠ 0) :
    IsUnit I := by
  -- `I` is isomorphic to its integral numerator `I.num`, which is invertible exactly when `I` is.
  have hnum : I.num.FG := by
    have : Module.Finite R I := Module.Finite.iff_fg.2 hI
    -- `Ideal.FG` unfolds to `Submodule.FG` of the ideal as an `R`-submodule of `R`.
    exact Module.Finite.iff_fg.1 (.equiv I.equivNumOfIsLocalization)
  refine FractionalIdeal.isUnit_num_iff.1
    ((isPruferDomain_iff R K).1 ‹_› _ hnum fun hnum0 => h0 ?_)
  -- `(I.den) * I = I.num` and the principal fractional ideal `(I.den)` is a unit. Mathlib's
  -- `FractionalIdeal.num_eq_zero_iff` needs `[Field K]`.
  have h := FractionalIdeal.den_mul_self_eq_num' R⁰ K I
  rw [hnum0, FractionalIdeal.coeIdeal_bot] at h
  exact ((IsLocalization.map_units K I.den).map
    (FractionalIdeal.spanSingleton R⁰)).mul_right_eq_zero.1 h

/-- A Bézout domain is a Prüfer domain. -/
instance (priority := 100) IsPruferDomain.of_isBezout [IsBezout R] : IsPruferDomain R where
  isUnit_coeIdeal I hI h0 := by
    obtain ⟨x, rfl⟩ := (IsBezout.isPrincipal_of_FG I hI).principal
    have hx : x ≠ 0 := by
      rintro rfl
      simp at h0
    exact (FractionalIdeal.mul_inv_cancel_iff_isUnit _).1
      (FractionalIdeal.coeIdeal_span_singleton_mul_inv _ hx)

section Local

/-- In a Prüfer domain, the localization at every prime ideal is a valuation ring. -/
instance _root_.Ideal.valuationRing_localizationAtPrime [IsPruferDomain R] (P : Ideal R)
    [P.IsPrime] : ValuationRing (Localization.AtPrime P) :=
  ValuationRing.localization_of_isUnit_span_pair (K := FractionRing R)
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
theorem IsPruferDomain.of_valuationRing_localization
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
  tfae_have 3 → 1 := IsPruferDomain.of_valuationRing_localization
  tfae_finish

/-- A domain is a Prüfer domain exactly when every nonzero ideal with two generators is
invertible. -/
theorem isPruferDomain_iff_isUnit_span_pair :
    IsPruferDomain R ↔ ∀ a b : R, Ideal.span {a, b} ≠ ⊥ →
      IsUnit ((Ideal.span {a, b} : Ideal R) : FractionalIdeal R⁰ (FractionRing R)) :=
  ⟨fun _ _ _ h => IsPruferDomain.isUnit_coeIdeal _ (Submodule.fg_span (Set.toFinite _)) h,
    fun h => IsPruferDomain.of_valuationRing_localization fun P _ =>
      ValuationRing.localization_of_isUnit_span_pair h P⟩

end Local

end TauCeti
