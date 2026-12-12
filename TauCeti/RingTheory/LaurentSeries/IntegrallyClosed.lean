/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.Basic
public import TauCeti.RingTheory.LaurentSeries.Basic
public import TauCeti.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.RootsOfUnity.IntegrallyClosed

/-!
# Constants are integrally closed in Laurent series

For an integral domain `R`, every Laurent series integral over `R` is the constant series
given by its degree-zero coefficient. The instance `TauCeti.LaurentSeries.isIntegrallyClosedIn`
lets `TauCeti.rootsOfUnityMulEquiv` identify the roots of unity of `R⸨X⸩` with those of `R`.

For a field `K` this identifies the automorphisms of a ramified extension
`K⸨X⸩ ⊆ K⸨u⸩`, `u ^ d = X`, with rescalings `u ↦ η u` by roots of unity `η ∈ K`.
-/

public section

open scoped LaurentSeries PowerSeries
open HahnSeries

namespace TauCeti.LaurentSeries

private theorem isIntegrallyClosedIn_of_field (K : Type*) [Field K] :
    IsIntegrallyClosedIn K K⸨X⸩ := by
  refine isIntegrallyClosedIn_iff.mpr ⟨(algebraMap K K⸨X⸩).injective, fun {f} hf ↦ ?_⟩
  -- `f` is integral over `K⟦X⟧`, hence a power series `p`, which is again integral over `K`.
  obtain ⟨p, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hf.tower_top (A := K⟦X⟧))
  obtain ⟨c, rfl⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp
    ((isIntegral_algHom_iff (IsScalarTower.toAlgHom K K⟦X⟧ K⸨X⸩)
      (IsFractionRing.injective K⟦X⟧ K⸨X⸩)).mp hf)
  exact ⟨c, (IsScalarTower.algebraMap_apply K K⟦X⟧ K⸨X⸩ c).symm⟩

/-- A domain `R` is integrally closed in its Laurent series ring. Every series integral over
`R` is the constant series given by its coefficient of degree zero. -/
instance isIntegrallyClosedIn (R : Type*) [CommRing R] [IsDomain R] :
    IsIntegrallyClosedIn R R⸨X⸩ := by
  let K := FractionRing R
  let _ : IsIntegrallyClosedIn K K⸨X⸩ := isIntegrallyClosedIn_of_field K
  let ι := algebraMap R K
  let φ : R⸨X⸩ →+* K⸨X⸩ := mapRingHom ι
  have hφ : (algebraMap K K⸨X⸩).comp ι = φ.comp (algebraMap R R⸨X⸩) := by
    apply RingHom.ext
    intro r
    simp only [RingHom.comp_apply, algebraMap_apply_eq_C, φ, mapRingHom_apply, map_C]
  refine isIntegrallyClosedIn_iff.mpr ⟨?_, fun {f} hf ↦ ?_⟩
  · intro a b h
    exact C_injective (Γ := ℤ) (by simpa only [algebraMap_apply_eq_C] using h)
  obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp (hf.map_of_comp_eq ι φ hφ)
  have ha₀ : a = ι (f.coeff 0) := by
    simpa only [algebraMap_apply_eq_C, C_apply, coeff_single_same, φ, coeff_mapRingHom] using
      congrArg (fun s : K⸨X⸩ ↦ s.coeff 0) ha
  refine ⟨f.coeff 0, mapRingHom_injective (IsFractionRing.injective R K) ?_⟩
  calc
    φ (algebraMap R R⸨X⸩ (f.coeff 0)) = algebraMap K K⸨X⸩ (ι (f.coeff 0)) :=
      DFunLike.congr_fun hφ.symm _
    _ = φ f := ha₀ ▸ ha

/-- If `R` is integrally closed in `R⸨X⸩`, each `d`-th root of unity in `R⸨X⸩` is the image
of a `d`-th root of unity in `R`. In particular this applies to every integral domain. -/
theorem exists_rootsOfUnity_algebraMap_eq {R : Type*} [CommRing R]
    [IsIntegrallyClosedIn R R⸨X⸩] {d : ℕ} [NeZero d] {w : R⸨X⸩} (hw : w ^ d = 1) :
    ∃ η : rootsOfUnity d R, algebraMap R R⸨X⸩ ((η : Rˣ) : R) = w := by
  let x := rootsOfUnity.mkOfPowEq w hw
  refine ⟨(TauCeti.rootsOfUnityMulEquiv R R⸨X⸩ d).symm x, ?_⟩
  rw [TauCeti.algebraMap_rootsOfUnityMulEquiv_symm_apply, rootsOfUnity.coe_mkOfPowEq]

end TauCeti.LaurentSeries
