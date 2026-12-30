/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.LocalizationTopology.Away
public import TauCeti.RingTheory.Huber.NoetherianType.Tate
public import TauCeti.RingTheory.Huber.Pair
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.RingTheory.PowerSeries.Ideal

/-!
# Tate pairs from principal adic rings

Let `R` be a commutative noetherian ring, complete for the `x`-adic topology, with `x` a
nonzerodivisor and `R/(x)` reduced. On `R[1/x]` use the uniformity given by the subgroups
`xⁿ R` at zero. The image of `R` is open and bounded. Reducedness of the quotient gives
integral closedness of this image.

## Main results

* `TauCeti.Huber.exists_pair_away` gives a complete Hausdorff strongly noetherian Tate
  pair with this image as its plus ring.
* `TauCeti.Huber.exists_pair_intPowerSeries` applies this to the coefficient pair
  `(ℤ⟦X⟧[1/X], ℤ⟦X⟧)`.

## References

* K. Kedlaya and R. Liu, *Relative p-adic Hodge theory: Foundations*, §2.6,
  Definition 2.6.1 and Lemma 2.6.2, for the use of the coefficient pair.
* AI assistance: OpenAI Codex (gpt-6.2-sol, medium).
-/

public section

namespace TauCeti.Huber

open scoped nonZeroDivisors

/-- In the away uniformity, a localization at a nonzerodivisor of a noetherian ring
complete at that element is a complete Hausdorff strongly noetherian Tate ring.
If the quotient by the element is reduced, the image of the ring is a plus ring. -/
theorem exists_pair_away {R : Type*} [CommRing R] [IsNoetherianRing R]
    (x : R) (A : Type*) [CommRing A] [Algebra R A] [IsLocalization.Away x A]
    (hx : x ∈ R⁰) [IsAdicComplete (Ideal.span {x}) R] [IsReduced (R ⧸ Ideal.span {x})] :
    letI := awayUniformSpace x A
    letI := isTopologicalRing_awayTopology (π := x) (A := A)
    letI := nonarchimedeanRing_awayTopology (π := x) (A := A)
    ∃ _ : IsTateRing A, ∃ P : Pair A, P.plus = (algebraMap R A).range ∧
      CompleteSpace A ∧ T2Space A ∧ IsStronglyNoetherian A := by
  let _ := awayUniformSpace x A
  have := isTopologicalRing_awayTopology (π := x) (A := A)
  have := isUniformAddGroup_awayUniformSpace (π := x) (A := A)
  have h := hasBasis_nhds_zero_awayTopology (π := x) (A := A)
  have := isTateRing_of_hasBasis h
  have hopen := isOpen_range_algebraMap_of_hasBasis h
  have hb := isBounded_range_algebraMap_of_hasBasis h
  have hc : IsIntegrallyClosedIn R A := IsIntegrallyClosedIn.of_isLocalization_away hx
  let f := algebraMap R A
  let e := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ he ↦ (isIntegrallyClosedIn_iff.mp hc).1 (congrArg Subtype.val he),
      f.rangeRestrict_surjective⟩
  have hplus : IsRingOfIntegralElements f.range :=
    ⟨hopen, IsIntegrallyClosedIn.of_ringEquiv hc e (RingEquiv.refl A) (fun _ ↦ rfl),
      fun _ ha ↦ mem_powerBoundedSubring.mpr (hb.isPowerBounded_of_mem ha)⟩
  let D := PairOfDefinition.ofIsPseudoUniformizer f.range hopen hb
    (isPseudoUniformizer_algebraMap_of_hasBasis h) ⟨x, rfl⟩
  have hD : D.ringOfDefinition = f.range :=
    PairOfDefinition.ofIsPseudoUniformizer_ringOfDefinition ..
  have : IsNoetherianRing D.ringOfDefinition := hD.symm ▸ isNoetherianRing_range f
  exact ⟨inferInstance, ⟨f.range, hplus⟩, rfl, completeSpace_of_hasBasis h hx,
    t2Space_of_hasBasis h hx, D.isStronglyNoetherian⟩

/-- The integer Laurent series coefficient pair in the away uniformity at `X`. -/
theorem exists_pair_intPowerSeries :
    let A := Localization.Away (PowerSeries.X : PowerSeries ℤ)
    letI := awayUniformSpace (PowerSeries.X : PowerSeries ℤ) A
    letI := isTopologicalRing_awayTopology (π := (PowerSeries.X : PowerSeries ℤ)) (A := A)
    letI := nonarchimedeanRing_awayTopology (π := (PowerSeries.X : PowerSeries ℤ)) (A := A)
    ∃ _ : IsTateRing A, ∃ P : Pair A, P.plus = (algebraMap (PowerSeries ℤ) A).range ∧
      CompleteSpace A ∧ T2Space A ∧ IsStronglyNoetherian A := by
  have := isReduced_of_injective (PowerSeries.quotientSpanXAlgEquiv ℤ ℤ)
    (PowerSeries.quotientSpanXAlgEquiv ℤ ℤ).injective
  exact exists_pair_away (PowerSeries.X : PowerSeries ℤ) (Localization.Away PowerSeries.X)
    (mem_nonZeroDivisors_of_ne_zero PowerSeries.X_ne_zero)

end TauCeti.Huber
