/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Pair.Polydisc
public import TauCeti.RingTheory.Huber.Restricted.Gauss.Norm

/-!
# The plus ring of the closed unit polydisc over a complete field

The relative polydisc over the field with its ring of integers has the maximal plus ring.
This identifies its spectrum with the one used for affinoid coordinate charts. The
comparison uses the coefficientwise description of the Gauss unit ball on restricted series.
-/

public section

namespace TauCeti.Huber.Pair

/-- Over a complete nonarchimedean field the relative integral polydisc algebra
is the full power-bounded subring of the completed Tate algebra. -/
theorem polydiscPlus_powerBounded {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (n : ℕ) :
    (powerBounded K).polydiscPlus n =
      powerBoundedSubring (restrictedMvPowerSeriesCompletion n K) := by
  let e := restrictedMvPowerSeriesCompletionEquiv n K
  have he := (uniformContinuous_restrictedMvPowerSeriesCompletionEquiv (k := n) (A := K)).continuous
  have he' := (uniformContinuous_restrictedMvPowerSeriesCompletionEquiv_symm
    (k := n) (A := K)).continuous
  have hinj : Function.Injective (Subring.map e.toRingHom) :=
    Function.LeftInverse.injective (g := Subring.comap e.toRingHom)
      (Subring.comap_map_eq_self_of_injective e.injective)
  apply hinj
  rw [RingEquiv.toRingHom_eq_coe, map_polydiscPlus_equiv, powerBounded_plus,
    weightedSubring_powerBoundedSubring_eq, map_powerBoundedSubring e he he']

end TauCeti.Huber.Pair
