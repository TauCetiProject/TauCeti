/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.PowerSeries.DFinite.Basic

/-!
# The rational function span of the derivatives

The Laurent series field lets us divide by a nonzero polynomial even when its constant
coefficient vanishes. Thus the polynomial multiples in
`PowerSeries.isDFinite_iff_exists_smul_iterate_mem_span` give an ordinary spanning set
over the rational functions. Conversely, Mathlib's `LinearIndependent.iff_fractionRing`
clears denominators in any dependence of the derivatives.

See R. P. Stanley, *Enumerative Combinatorics*, vol. 2, 2nd ed., Proposition 6.4.1.
-/

public section

open scoped LaurentSeries RatFunc Polynomial

namespace PowerSeries

/-- A formal power series over a field is D-finite exactly when its iterated derivatives,
including the series itself, span a finite-dimensional space over the rational functions
inside the Laurent series field. -/
theorem isDFinite_iff_finiteDimensional_span {K : Type*} [Field K] {f : K⟦X⟧} :
    IsDFinite K f ↔ FiniteDimensional (RatFunc K)
      (Submodule.span (RatFunc K) (Set.range fun i : ℕ ↦ ((d⁄dX)^[i] f : K⸨X⸩))) := by
  have : IsScalarTower K[X] K⟦X⟧ K⸨X⸩ := IsScalarTower.of_algebraMap_eq fun p ↦ by
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) K⸨X⸩, algebraMap_apply']
    simpa using (RatFunc.coe_coe p).symm
  -- The underlying map of this linear map is the canonical Laurent series inclusion.
  let e := (IsScalarTower.toAlgHom K[X] K⟦X⟧ K⸨X⸩).toLinearMap
  constructor
  · intro hf
    obtain ⟨s, hs⟩ := isDFinite_iff_exists_smul_iterate_mem_span.mp hf
    let V := Submodule.span (RatFunc K) (e '' (s : Set K⟦X⟧))
    have : FiniteDimensional (RatFunc K) V :=
      FiniteDimensional.span_of_finite _ (s.finite_toSet.image e)
    refine Submodule.finiteDimensional_of_le (S₂ := V) (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    obtain ⟨r, hr, hmem⟩ := hs i
    have hr' := (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr hr
    apply (V.smul_mem_iff hr').mp
    rw [IsScalarTower.algebraMap_smul]
    have h := Submodule.apply_mem_span_image_of_mem_span e hmem
    rw [map_smul] at h
    exact Submodule.span_subset_span K[X] (RatFunc K) _ h
  · intro hfin
    refine isDFinite_iff_not_linearIndependent.mpr fun h ↦ ?_
    have he : Function.Injective e := IsFractionRing.injective K⟦X⟧ K⸨X⸩
    have hK : LinearIndependent (RatFunc K) (fun i : ℕ ↦ ((d⁄dX)^[i] f : K⸨X⸩)) :=
      (LinearIndependent.iff_fractionRing K[X] (RatFunc K)).mp
        (h.map' e (LinearMap.ker_eq_bot.mpr he))
    have : Finite ℕ := (linearIndependent_span hK).finite
    exact not_finite ℕ

end PowerSeries
