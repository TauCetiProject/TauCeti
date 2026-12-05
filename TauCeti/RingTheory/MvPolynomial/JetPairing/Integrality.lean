/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import TauCeti.Analysis.Normed.Ring.Ultra
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Basic
import TauCeti.Data.Finsupp.Weight

/-!
# Integral jets and change of scale

To test integrality of constant-coefficient differential operators on a formal series, it
suffices to put the series in a set closed under partial differentiation whose constant
terms are integral. This criterion does not require the coefficients of the series itself to
be integral. A uniform rescaling of the variables then costs only the corresponding power
of the norm of the scale, when the differential operator is homogeneous.

The two steps correspond to `New.norm_jet_le_one_of_pderiv_mem` and `New.jet_rescale` in
`New/Derivatives/Vacuum/JetIntegrality.lean` and `New/Derivatives/Vacuum/Scale.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh/src), respectively.
-/

public section

namespace MvPolynomial

variable {σ R : Type*}

/-- A polynomial differential operator over `O` has its jet in `O` on a set of series
stable under partial differentiation with constant terms in `O`. -/
theorem jetPairing_map_mem_of_mapsTo_pderiv [CommSemiring R] {O : Subsemiring R}
    (p : MvPolynomial σ O) {s : Set (MvPowerSeries σ R)}
    (hderiv : ∀ i, Set.MapsTo (MvPowerSeries.pderiv i) s s)
    (hconst : Set.MapsTo MvPowerSeries.constantCoeff s O)
    {f : MvPowerSeries σ R} (hf : f ∈ s) : jetPairing (map O.subtype p) f ∈ O := by
  induction p using MvPolynomial.induction_on generalizing f with
  | C a =>
    rw [map_C, jetPairing_C]
    exact O.mul_mem a.property (hconst hf)
  | add p q hp hq =>
    simpa only [map_add, LinearMap.add_apply] using O.add_mem (hp hf) (hq hf)
  | mul_X p i hp =>
    rw [map_mul, map_X, jetPairing_mul_X]
    exact hp (hderiv i hf)

/-- A homogeneous operator of degree `n` extracts a factor `a ^ n` from rescaling all
variables of the formal series by `a`. The identity also holds for `a = 0`. -/
theorem IsHomogeneous.jetPairing_rescale_const [CommSemiring R] {p : MvPolynomial σ R} {n : ℕ}
    (hp : p.IsHomogeneous n) (a : R) (f : MvPowerSeries σ R) :
    jetPairing p (MvPowerSeries.rescale (fun _ ↦ a) f) = a ^ n * jetPairing p f := by
  rw [jetPairing_eq_sum, jetPairing_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdegree : Finsupp.degree d = n := by
    by_contra hne
    exact (mem_support_iff.mp hd) (hp.coeff_eq_zero hne)
  rw [MvPowerSeries.coeff_rescale, Finsupp.prod_pow_eq_pow_degree, hdegree]
  ac_rfl

/-- For a homogeneous differential operator with coefficients in the closed unit ball,
rescaling the variables of a series in `s` by `a` bounds the new jet by `‖a‖ ^ n`, provided
`s` is stable under partial differentiation and has integral constant terms. -/
theorem IsHomogeneous.norm_jetPairing_rescale_le_of_mapsTo_pderiv
    [SeminormedCommRing R] [NormOneClass R] [IsUltrametricDist R]
    {p : MvPolynomial σ (Subring.unitClosedBall R)} {n : ℕ} (hp : p.IsHomogeneous n)
    (a : R) {s : Set (MvPowerSeries σ R)}
    (hderiv : ∀ i, Set.MapsTo (MvPowerSeries.pderiv i) s s)
    (hconst : ∀ f ∈ s, ‖MvPowerSeries.constantCoeff f‖ ≤ 1)
    {f : MvPowerSeries σ R} (hf : f ∈ s) :
    ‖jetPairing (map (Subring.unitClosedBall R).subtype p)
        (MvPowerSeries.rescale (fun _ ↦ a) f)‖ ≤ ‖a‖ ^ n := by
  let O := Subring.unitClosedBall R
  have hjet : jetPairing (map O.subtype p) f ∈ O :=
    jetPairing_map_mem_of_mapsTo_pderiv (O := O.toSubsemiring) p hderiv
      (fun g hg ↦ Subring.mem_unitClosedBall.mpr (hconst g hg)) hf
  rw [(hp.map O.subtype).jetPairing_rescale_const]
  calc
    _ ≤ ‖a ^ n‖ * ‖jetPairing (map O.subtype p) f‖ := norm_mul_le _ _
    _ ≤ ‖a‖ ^ n := by
      rw [← mul_one (‖a‖ ^ n)]
      exact mul_le_mul (norm_pow_le a n) (Subring.mem_unitClosedBall.mp hjet)
        (norm_nonneg _) (by positivity)

end MvPolynomial
