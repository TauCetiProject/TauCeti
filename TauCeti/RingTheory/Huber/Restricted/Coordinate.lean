/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Restricted.TateAlgebra
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Pair.Polydisc
import TauCeti.Algebra.Squarefree
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.CoordinateIdeal

/-!
# Coordinate products in the completed Tate algebra

The Gauss comparison transfers primality of coordinate ideals from restricted series
to the completed Huber algebra. Distinct variables do not divide one another, so their
product is squarefree over a complete nonarchimedean field. In particular the union of
the corresponding coordinate hyperplanes has a reduced defining equation.
-/

public section

namespace TauCeti.Huber.Pair

open _root_.MvPowerSeries

variable {n : ℕ}

/-- Each variable in the completed Tate algebra over a complete ultrametric normed
domain is prime. -/
theorem prime_polydiscVar {R : Type*} [NormedCommRing R] [IsDomain R]
    [IsUltrametricDist R] [CompleteSpace R] (i : Fin n) : Prime (polydiscVar n R i) := by
  have h := TauCeti.MvPowerSeries.map_span_X_image_isPrime (R := R)
    (s := {i}) (c := fun _ ↦ 1) (fun _ _ ↦ one_ne_zero)
  simp only [Set.image_singleton, Ideal.map_span, RingHom.coe_coe,
    TauCeti.MvPowerSeries.polynomialToRestricted_X] at h
  rw [← MulEquiv.prime_iff (restrictedMvPowerSeriesCompletionGaussEquiv (R := R) (n := n)),
    polydiscVar,
    restrictedMvPowerSeriesCompletionGaussEquiv_coe, restrictedMvPowerSeriesGaussEquiv_weightedX]
  exact (Ideal.span_singleton_prime (by
    intro he
    exact (nonZeroDivisors.ne_zero X_mem_nonZeroDivisors) (congrArg Subtype.val he))).mp h

/-- A product of distinct coordinate variables in a completed Tate algebra is squarefree. -/
theorem squarefree_prod_polydiscVar_of_injective {K ι : Type*} [NormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {f : ι → Fin n} (hf : Function.Injective f)
    (s : Finset ι) : Squarefree (∏ i ∈ s, polydiscVar n K (f i)) := by
  refine Finset.squarefree_prod_iff.mpr ⟨fun i _ j _ hij ↦ ?_,
    fun i _ ↦ (prime_polydiscVar (f i)).squarefree⟩
  exact (prime_polydiscVar (f i)).irreducible.isRelPrime_iff_not_dvd.mpr
    (polydiscVar_dvd_polydiscVar.not.mpr (hf.ne hij))

end TauCeti.Huber.Pair
