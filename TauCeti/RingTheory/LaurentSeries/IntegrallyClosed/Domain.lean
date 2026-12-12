/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.IntegrallyClosed
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Integral closure of a domain in its Laurent series

An integral Laurent series over a domain equals its constant coefficient. The field case applied
to the fraction field detects the vanishing of all other coefficients.
-/

public section

open scoped LaurentSeries
open HahnSeries

universe u

namespace TauCeti.LaurentSeries

/-- A domain is integrally closed in its Laurent series ring, by comparison with Laurent
series over its fraction field. -/
instance (priority := 100) instIsIntegrallyClosedIn (R : Type u) [CommRing R] [IsDomain R] :
    IsIntegrallyClosedIn R R⸨X⸩ := by
  let K := FractionRing R
  let ι := algebraMap R K
  let φ : R⸨X⸩ →+* K⸨X⸩ := mapRingHom ι
  have hc (D : Type u) [CommRing D] (x : D) : algebraMap D D⸨X⸩ x = C x := by
    rw [algebraMap_eq_C_comp, RingHom.comp_apply, Algebra.algebraMap_self_apply]
  have hφ : (algebraMap K K⸨X⸩).comp ι = φ.comp (algebraMap R R⸨X⸩) := by
    apply RingHom.ext
    intro r
    simp only [RingHom.comp_apply, hc, φ, mapRingHom_apply, map_C]
  refine isIntegrallyClosedIn_iff.mpr ⟨?_, fun {f} hf ↦ ?_⟩
  · intro a b h
    exact C_injective (Γ := ℤ) (by simpa only [hc] using h)
  obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp (hf.map_of_comp_eq ι φ hφ)
  have ha₀ : a = ι (f.coeff 0) := by
    simpa only [hc, C_apply, coeff_single_same, φ, coeff_mapRingHom] using
      congrArg (fun s : K⸨X⸩ ↦ s.coeff 0) ha
  refine ⟨f.coeff 0, mapRingHom_injective (IsFractionRing.injective R K) ?_⟩
  calc
    φ (algebraMap R R⸨X⸩ (f.coeff 0)) = algebraMap K K⸨X⸩ (ι (f.coeff 0)) :=
      DFunLike.congr_fun hφ.symm _
    _ = φ f := ha₀ ▸ ha

end TauCeti.LaurentSeries
