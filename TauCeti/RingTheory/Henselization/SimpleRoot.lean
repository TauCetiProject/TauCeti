/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import TauCeti.RingTheory.Henselization.Local
import TauCeti.RingTheory.Henselization.Residue

/-!
# Approximate simple roots from the henselization

The henselization induces an isomorphism on residue fields. Thus testing for vanishing
and for a unit derivative at a residue class can be done over the original local ring.

* `TauCeti.Henselization.exists_eval_mem_maximalIdeal_and_isUnit_eval_derivative`:
  an approximate simple root over the henselization of a local ring gives one over the
  original local ring.
-/

public section

open IsLocalRing Polynomial

namespace TauCeti.Henselization

/-- Given a polynomial `p` over a commutative local ring `R` and an element `η` of its henselization
where `p` takes a value in the maximal ideal and its derivative is a unit, there is a point
`x` over `R` satisfying the same two conditions. -/
theorem exists_eval_mem_maximalIdeal_and_isUnit_eval_derivative
    {R : Type*} [CommRing R] [IsLocalRing R] {η : algebra (maximalIdeal R)} (p : R[X])
    (hp : aeval η p ∈ maximalIdeal (algebra (maximalIdeal R)))
    (hd : IsUnit (aeval η (derivative p))) :
    ∃ x : R, p.eval x ∈ maximalIdeal R ∧ IsUnit ((derivative p).eval x) := by
  let H := algebra (maximalIdeal R)
  obtain ⟨x, hx⟩ := exists_sub_algebraMap_mem_map_of_reducedMap_surjective
    (maximalIdeal R) (quotient_bijective (maximalIdeal R)).2 η
  have hx' : η - algebraMap R H x ∈ maximalIdeal H := by
    rwa [maximalIdeal_eq_extended]
  have hcong (q : R[X]) :
      aeval η q - algebraMap R H (q.eval x) ∈ maximalIdeal H := by
    have h := Ideal.mem_of_dvd (maximalIdeal H)
      (Polynomial.sub_dvd_eval_sub η (algebraMap R H x) (q.map (algebraMap R H))) hx'
    rwa [eval_map, eval_map, eval₂_at_apply] at h
  refine ⟨x, ?_, ?_⟩
  · have h : algebraMap R H (p.eval x) ∈ maximalIdeal H := by
      simpa only [sub_sub_cancel] using (maximalIdeal H).sub_mem hp (hcong p)
    rw [mem_maximalIdeal] at h ⊢
    exact (map_mem_nonunits_iff (algebraMap R H) _).mp h
  · have heq : residue H (aeval η (derivative p)) =
        residue H (algebraMap R H ((derivative p).eval x)) := by
      rw [IsLocalRing.residue]
      exact Ideal.Quotient.eq.mpr (hcong (derivative p))
    apply (isUnit_map_iff (algebraMap R H) _).mp
    apply (isUnit_map_iff (residue H) _).mp
    exact heq ▸ IsUnit.map (residue H) hd

end TauCeti.Henselization
