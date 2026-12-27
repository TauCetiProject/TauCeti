/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.RingTheory.Localization.EventuallyOne
public import TauCeti.RingTheory.KrullDimension.LocalRing
import TauCeti.RingTheory.Henselian.Product
import TauCeti.RingTheory.Henselian.Quotient

/-!
# Ultraproducts of valuation domains

The localization at `Submonoid.eventuallyOne` represents the ultraproduct of a family of rings.
These rings describe the individual fibres of the spectrum of a product over the space
of ultrafilters. Total divisibility, the domain property and the henselian property of local rings
pass to these fibres. Absolute integral closedness already follows from the product and
localization instances for `TauCeti.IsAbsolutelyIntegrallyClosed` in
`TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed`.

The rank bound behaves differently. For exponents tending to infinity along the ultrafilter,
the corresponding powers of a nonzero nonunit give an element dividing no fixed power
of the original element. This forces the dimension of the ultraproduct to exceed one,
even when the factors are rank-one valuation rings.

## References

* B. Bhatt and A. Mathew, *The arc-topology*, Remark 3.16, Construction 3.17 and Lemma 3.27.
-/

public section

open Filter

namespace Localization

variable {ι : Type*} {U : Ultrafilter ι} {B : ι → Type*}

/-- An ultraproduct of domains is a domain, including for commutative semirings. -/
instance isDomain_eventuallyOne [∀ i, CommSemiring (B i)] [∀ i, IsDomain (B i)] :
    IsDomain (Localization (Submonoid.eventuallyOne (U : Filter ι) B)) := by
  let L := Localization (Submonoid.eventuallyOne (U : Filter ι) B)
  have surj := IsLocalization.eventuallyOne_algebraMap_surjective (U : Filter ι) B L
  have : IsLeftCancelMulZero L := by
    constructor
    intro x hx y z h
    obtain ⟨a, rfl⟩ := surj x
    obtain ⟨b, rfl⟩ := surj y
    obtain ⟨c, rfl⟩ := surj z
    simp only [← map_mul, IsLocalization.eventuallyOne_algebraMap_eq_iff (l := (U : Filter ι)),
      Pi.mul_apply, mul_eq_mul_left_iff, U.eventually_or] at h
    exact (IsLocalization.eventuallyOne_algebraMap_eq_iff (l := (U : Filter ι))).mpr
      (h.resolve_right fun ha ↦ hx
        ((IsLocalization.eventuallyOne_algebraMap_eq_zero_iff (l := (U : Filter ι))).mpr ha))
  exact (isDomain_iff_cancelMulZero_and_nontrivial L).mpr
    ⟨IsLeftCancelMulZero.to_isCancelMulZero, inferInstance⟩

/-- An ultraproduct of local semirings is local. -/
instance isLocalRing_eventuallyOne [∀ i, CommSemiring (B i)] [∀ i, IsLocalRing (B i)] :
    IsLocalRing (Localization (Submonoid.eventuallyOne (U : Filter ι) B)) := by
  refine IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add fun x y h ↦ ?_
  have surj := IsLocalization.eventuallyOne_algebraMap_surjective (U : Filter ι) B
    (Localization (Submonoid.eventuallyOne (U : Filter ι) B))
  obtain ⟨a, rfl⟩ := surj x
  obtain ⟨b, rfl⟩ := surj y
  rw [← map_add, IsLocalization.eventuallyOne_isUnit_algebraMap_iff (l := (U : Filter ι))] at h
  simp only [IsLocalization.eventuallyOne_isUnit_algebraMap_iff (l := (U : Filter ι)),
    ← U.eventually_or]
  exact h.mono fun _ hi ↦ IsLocalRing.isUnit_or_isUnit_of_isUnit_add hi

/-- An ultraproduct of henselian local rings is a henselian local ring. The product of the pairs
`(B i, maximalIdeal (B i))` is a henselian pair, and its image in the ultraproduct is the pair
given by the maximal ideal. -/
instance henselianLocalRing_eventuallyOne [∀ i, CommRing (B i)] [∀ i, HenselianLocalRing (B i)] :
    HenselianLocalRing (Localization (Submonoid.eventuallyOne (U : Filter ι) B)) := by
  classical
  let L := Localization (Submonoid.eventuallyOne (U : Filter ι) B)
  let I : Ideal (∀ i, B i) := Ideal.pi fun i ↦ IsLocalRing.maximalIdeal (B i)
  have surj := IsLocalization.eventuallyOne_algebraMap_surjective (U : Filter ι) B L
  have hI : I.map (algebraMap (∀ i, B i) L) = IsLocalRing.maximalIdeal L := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_) fun x hx ↦ ?_
    · rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        IsLocalization.eventuallyOne_isUnit_algebraMap_iff (l := (U : Filter ι))]
      intro h
      obtain ⟨i, hi⟩ := h.exists
      exact (IsLocalRing.mem_maximalIdeal _).mp (ha i) hi
    · obtain ⟨a, rfl⟩ := surj x
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        IsLocalization.eventuallyOne_isUnit_algebraMap_iff (l := (U : Filter ι)),
        ← Ultrafilter.eventually_not] at hx
      -- Replace the coordinates of `a` that are units by zero; this does not change the image.
      let b : ∀ i, B i := fun i ↦ if IsUnit (a i) then 0 else a i
      have hb : b ∈ I := fun i ↦ by
        by_cases hi : IsUnit (a i) <;> simp [b, hi]
      have hab : algebraMap (∀ i, B i) L a = algebraMap (∀ i, B i) L b :=
        (IsLocalization.eventuallyOne_algebraMap_eq_iff (l := (U : Filter ι))).mpr
          (hx.mono fun i hi ↦ by simp [b, hi])
      exact hab ▸ Ideal.mem_map_of_mem _ hb
  have : HenselianRing L (IsLocalRing.maximalIdeal L) :=
    hI ▸ (algebraMap (∀ i, B i) L).henselianRing_of_surjective surj I
  exact TauCeti.HenselianRing.henselianLocalRing L

/-- Total divisibility passes to ultraproducts even in the presence of zero divisors. -/
instance preValuationRing_eventuallyOne [∀ i, CommSemiring (B i)]
    [∀ i, PreValuationRing (B i)] :
    PreValuationRing (Localization (Submonoid.eventuallyOne (U : Filter ι) B)) := by
  refine PreValuationRing.iff_dvd_total.mpr ⟨fun x y ↦ ?_⟩
  have surj := IsLocalization.eventuallyOne_algebraMap_surjective (U : Filter ι) B
    (Localization (Submonoid.eventuallyOne (U : Filter ι) B))
  obtain ⟨a, rfl⟩ := surj x
  obtain ⟨b, rfl⟩ := surj y
  simp only [IsLocalization.eventuallyOne_algebraMap_dvd_iff (l := (U : Filter ι)),
    ← U.eventually_or]
  exact Eventually.of_forall fun i ↦ ValuationRing.dvd_total (a i) (b i)

/-- The ultraproduct of a family of valuation domains is a valuation domain. -/
instance valuationRing_eventuallyOne [∀ i, CommRing (B i)] [∀ i, IsDomain (B i)]
    [∀ i, ValuationRing (B i)] :
    ValuationRing (Localization (Submonoid.eventuallyOne (U : Filter ι) B)) where

/-- An ultraproduct of local domains with eventually nonzero nonunits has dimension
greater than one whenever a family of natural numbers tends to infinity along the
ultrafilter. In particular one can take the identity family for a free ultrafilter on ℕ. -/
theorem one_lt_ringKrullDim_eventuallyOne [∀ i, CommRing (B i)] [∀ i, IsDomain (B i)]
    [∀ i, IsLocalRing (B i)] {e : ι → ℕ} (he : Tendsto e (U : Filter ι) atTop)
    (a : ∀ i, B i) (ha : ∀ᶠ i in (U : Filter ι), a i ≠ 0 ∧ ¬ IsUnit (a i)) :
    1 < ringKrullDim (Localization (Submonoid.eventuallyOne (U : Filter ι) B)) := by
  let L := Localization (Submonoid.eventuallyOne (U : Filter ι) B)
  let f := algebraMap (∀ i, B i) L
  let b : ∀ i, B i := fun i ↦ a i ^ e i
  have hb : f b ≠ 0 := by
    intro h
    obtain ⟨i, hi, hi'⟩ := (ha.and
      ((IsLocalization.eventuallyOne_algebraMap_eq_zero_iff (l := (U : Filter ι))).mp h)).exists
    exact pow_ne_zero _ hi.1 hi'
  have hndvd (n : ℕ) : ¬ f b ∣ f a ^ n := by
    rw [← map_pow, IsLocalization.eventuallyOne_algebraMap_dvd_iff (l := (U : Filter ι))]
    intro h
    obtain ⟨i, hi, hlt, hdvd⟩ := (ha.and ((he.eventually (eventually_gt_atTop n)).and h)).exists
    exact hlt.not_ge ((pow_dvd_pow_iff hi.1 hi.2).mp hdvd)
  have ham : f a ∈ IsLocalRing.maximalIdeal L := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      IsLocalization.eventuallyOne_isUnit_algebraMap_iff (l := (U : Filter ι))]
    intro h
    obtain ⟨i, hi, hu⟩ := (ha.and h).exists
    exact hi.2 hu
  have hbm : f b ∈ IsLocalRing.maximalIdeal L := by
    simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_dvd_one] using hndvd 0
  by_contra! hdim
  rw [← TauCeti.radical_span_singleton_eq_maximalIdeal_of_ringKrullDim_le_one hdim hbm hb] at ham
  obtain ⟨n, hn⟩ := ham
  exact hndvd n (Ideal.mem_span_singleton.mp hn)

end Localization
