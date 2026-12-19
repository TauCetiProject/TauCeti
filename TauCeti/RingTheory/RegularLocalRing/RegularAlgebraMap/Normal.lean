/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.RegularLocalRing.RegularAlgebraMap.Localization
public import TauCeti.RingTheory.RegularLocalRing.GRing
public import TauCeti.RingTheory.SerreCondition.Normal

import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.Depth.Flat
import TauCeti.RingTheory.Ideal.GoingDown
import TauCeti.RingTheory.Localization.Normal
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Normality along regular ring maps

A regular map with Noetherian target preserves normality: if every local ring of the source
is an integrally closed domain, the same holds for the target. Here normality is expressed using
the local rings, so the target need not be a domain. In particular, the completion of a normal
Noetherian local G-ring is a normal domain. This is the completion input in resolution criteria
for normal surfaces.

The ascent uses Serre's criterion. Regular maps preserve `(R_n)` by flatness and regularity of
their fibres. For `(S_2)`, over a source point of height at most one both local rings are regular;
over a source point of larger height, the depth formula for a flat local map gives target depth
at least two.

## Main results

* `TauCeti.Excellence.RegularAlgebraMap.satisfiesSerreR`: regular maps with Noetherian target
  preserve `(R_n)`.
* `TauCeti.Excellence.RegularAlgebraMap.forall_isDomain_and_isIntegrallyClosed`: regular maps
  with Noetherian target preserve normality.
* `TauCeti.Excellence.IsGRing.isDomain_and_isIntegrallyClosed_adicCompletion`: the completion of
  a normal local G-ring is a normal domain.

## References

* [Stacks Project, Lemma 15.43.2](https://stacks.math.columbia.edu/tag/0BFK).
* [Stacks Project, Lemma 55.8.2](https://stacks.math.columbia.edu/tag/0C2T), for the use of normal
  completed local rings in constructing regular models.
-/

public section

open IsLocalRing

universe u

namespace TauCeti.Excellence.RegularAlgebraMap

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]

/-- A regular ring map with Noetherian target preserves Serre's condition `(R_n)`: regularity
at primes of height at most `n`. -/
theorem satisfiesSerreR (h : RegularAlgebraMap R B) [IsNoetherianRing B] {n : ℕ}
    (hR : Ring.SatisfiesSerreR n R) : Ring.SatisfiesSerreR n B := by
  have := h.flat
  refine Ring.satisfiesSerreR_iff.mpr fun q _ hq ↦ ?_
  let := Localization.AtPrime.algebraOfLiesOver (q.under R) q
  have := h.localization_atPrime q
  have : IsRegularLocalRing (Localization.AtPrime (q.under R)) :=
    Ring.satisfiesSerreR_iff.mp hR _
      ((Ideal.height_under_le_height_of_hasGoingDown q).trans hq)
  have : IsRegularRing (Localization.AtPrime q) :=
    RegularAlgebraMap.isRegularRing (R := Localization.AtPrime (q.under R))
  exact _root_.IsRegularLocalRing.of_isRegularRing_of_isLocalRing _

/-- A regular local homomorphism with Noetherian target preserves normal local domains. The
source is automatically Noetherian, since a flat local homomorphism is faithfully flat. -/
theorem isDomain_and_isIntegrallyClosed (h : RegularAlgebraMap R B) [IsLocalRing R]
    [IsLocalRing B] [IsLocalHom (algebraMap R B)] [IsNoetherianRing B]
    [IsDomain R] [IsIntegrallyClosed R] : IsDomain B ∧ IsIntegrallyClosed B := by
  have := h.flat
  have : Module.FaithfullyFlat R B := .of_flat_of_isLocalHom
  have : IsNoetherianRing R := .of_faithfullyFlat B
  have hR := TauCeti.forall_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed R
  have hR₁ := TauCeti.satisfiesSerreR_one_of_forall_isIntegrallyClosed hR
  have hS₂ : Module.SatisfiesSerreS 2 B B := Module.satisfiesSerreS_self_iff.mpr fun q _ ↦ by
    let A := Localization.AtPrime (q.under R)
    let S := Localization.AtPrime q
    let := Localization.AtPrime.algebraOfLiesOver (q.under R) q
    have hloc : RegularAlgebraMap A S := h.localization_atPrime q
    have := hloc.flat
    obtain ⟨_, _⟩ := hR (q.under R)
    by_cases hp : (q.under R).height ≤ 1
    · -- Above a regular point of the base, the target is regular as well.
      have : IsRegularLocalRing A := Ring.satisfiesSerreR_iff.mp hR₁ _ hp
      have : IsRegularRing S := RegularAlgebraMap.isRegularRing (R := A)
      have : IsRegularLocalRing S := .of_isRegularRing_of_isLocalRing _
      exact (min_le_right _ _).trans TauCeti.IsRegularLocalRing.depth_eq_ringKrullDim.ge
    · -- Otherwise source depth is at least two, and flatness cannot decrease it.
      have hdim : 2 ≤ ringKrullDim A := by
        rw [IsLocalization.AtPrime.ringKrullDim_eq_height (q.under R)]
        have hht : (2 : ℕ∞) ≤ (q.under R).height :=
          by simpa only [one_add_one_eq_two] using Order.add_one_le_of_lt (not_le.mp hp)
        exact WithBot.coe_le_coe.mpr hht
      have hdepth : 2 ≤ depth (ModuleCat.of A A) := two_le_depth_of_isIntegrallyClosed hdim
      have hle : depth (ModuleCat.of A A) ≤ depth (ModuleCat.of S S) := by
        rw [depth_eq_add_of_flat (R := A) (S := S)]
        exact le_self_add
      exact (min_le_left _ _).trans (WithBot.coe_le_coe.mpr (hdepth.trans hle))
  have hB := forall_isDomain_and_isIntegrallyClosed_iff_satisfiesSerreR_one_and_satisfiesSerreS_two
    |>.mpr ⟨h.satisfiesSerreR hR₁, hS₂⟩
  obtain ⟨_, _⟩ := hB (maximalIdeal B)
  -- A local ring is its own localization at the maximal ideal.
  let e := (IsLocalization.atUnits B (maximalIdeal B).primeCompl
    (S := Localization.AtPrime (maximalIdeal B)) fun _ hx ↦ notMem_maximalIdeal.mp hx).toRingEquiv
  exact ⟨e.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv e.symm⟩

/-- A regular ring map with Noetherian target preserves normality, expressed as the condition
that every localization at a prime is an integrally closed domain. The source need not be
Noetherian, and neither ring need be a domain. -/
theorem forall_isDomain_and_isIntegrallyClosed (h : RegularAlgebraMap R B) [IsNoetherianRing B]
    (hR : ∀ (p : Ideal R) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p)) :
    ∀ (q : Ideal B) [q.IsPrime],
      IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  intro q _
  let := Localization.AtPrime.algebraOfLiesOver (q.under R) q
  obtain ⟨_, _⟩ := hR (q.under R)
  exact (h.localization_atPrime q).isDomain_and_isIntegrallyClosed

end TauCeti.Excellence.RegularAlgebraMap

namespace TauCeti.Excellence.IsGRing

/-- The completion of a normal local G-ring is a normal domain. In particular, this applies to
normal excellent local rings; neither a dimension bound nor regularity of the local ring is
required. -/
theorem isDomain_and_isIntegrallyClosed_adicCompletion (R : Type u) [CommRing R] [IsLocalRing R]
    [IsGRing R] [IsDomain R] [IsIntegrallyClosed R] :
    IsDomain (AdicCompletion (maximalIdeal R) R) ∧
      IsIntegrallyClosed (AdicCompletion (maximalIdeal R) R) := by
  -- The G-ring condition is stated for `R_𝔪`; identify it with the local ring `R`.
  let e := (IsLocalization.atUnits R (maximalIdeal R).primeCompl
    (S := Localization.AtPrime (maximalIdeal R))
    fun _ hx ↦ notMem_maximalIdeal.mp hx).toRingEquiv.symm
  have : RegularAlgebraMap R (AdicCompletion (maximalIdeal R) R) :=
    e.regularAlgebraMap_adicCompletion (map_ringEquiv_maximalIdeal e)
  exact RegularAlgebraMap.isDomain_and_isIntegrallyClosed (R := R) inferInstance

end TauCeti.Excellence.IsGRing
