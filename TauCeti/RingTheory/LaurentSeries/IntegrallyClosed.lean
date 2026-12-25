/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Basic
public import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Integral elements of Laurent series

For an integral domain `R`, every Laurent series integral over `R` is the constant series
given by its degree-zero coefficient. The instance `TauCeti.LaurentSeries.isIntegrallyClosedIn`
lets `TauCeti.rootsOfUnityMulEquiv` identify the roots of unity of `R⸨X⸩` with those of `R`.

For a field `K` this identifies the automorphisms of a ramified extension
`K⸨X⸩ ⊆ K⸨u⸩`, `u ^ d = X`, with rescalings `u ↦ η u` by roots of unity `η ∈ K`.

Over an arbitrary commutative ring `R`, a Laurent series is integral over the power series `R⟦X⟧`
exactly when its coefficients in negative degrees are nilpotent, and exactly when it is the sum of
a power series and a nilpotent. So `R⟦X⟧` is integrally closed in `R⸨X⸩` if `R` is reduced.

## Main results

* `TauCeti.LaurentSeries.isIntegrallyClosedIn`: a domain is integrally closed in its Laurent series.
* `TauCeti.LaurentSeries.isIntegral_iff_forall_isNilpotent_coeff` and
  `TauCeti.LaurentSeries.isIntegral_iff_exists_isNilpotent_sub`: the Laurent series integral over
  the power series.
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
    simp only [algebraMap_eq_C_comp, RingHom.comp_apply, Algebra.algebraMap_self_apply,
      φ, mapRingHom_apply, map_C]
  refine isIntegrallyClosedIn_iff.mpr ⟨?_, fun {f} hf ↦ ?_⟩
  · intro a b h
    apply C_injective (Γ := ℤ)
    simpa only [algebraMap_eq_C_comp, RingHom.comp_apply, Algebra.algebraMap_self_apply] using h
  obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp (hf.map_of_comp_eq ι φ hφ)
  have ha₀ : a = ι (f.coeff 0) := by
    simpa only [algebraMap_eq_C_comp, RingHom.comp_apply, Algebra.algebraMap_self_apply,
      C_apply, coeff_single_same, φ, coeff_mapRingHom] using
      congrArg (fun s : K⸨X⸩ ↦ s.coeff 0) ha
  refine ⟨f.coeff 0, mapRingHom_injective (IsFractionRing.injective R K) ?_⟩
  calc
    φ (algebraMap R R⸨X⸩ (f.coeff 0)) = algebraMap K K⸨X⸩ (ι (f.coeff 0)) :=
      DFunLike.congr_fun hφ.symm _
    _ = φ f := ha₀ ▸ ha

variable {R : Type*} [CommRing R]

/-- The coefficients in negative degrees of a Laurent series that is integral over the power series
are nilpotent. -/
theorem isNilpotent_coeff_of_isIntegral {f : R⸨X⸩} (hf : IsIntegral R⟦X⟧ f)
    {n : ℤ} (hn : n < 0) : IsNilpotent (f.coeff n) := by
  refine nilpotent_iff_mem_prime.2 fun p hp ↦ ?_
  -- Over the fraction field `K` of `R ⧸ p` the power series are integrally closed.
  let K := FractionRing (R ⧸ p)
  let ι : R →+* K := (algebraMap (R ⧸ p) K).comp (Ideal.Quotient.mk p)
  have hι : (algebraMap K⟦X⟧ K⸨X⸩).comp (PowerSeries.map ι) =
      (mapRingHom ι).comp (algebraMap R⟦X⟧ R⸨X⸩) :=
    RingHom.ext fun g ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, _root_.LaurentSeries.coe_algebraMap,
        _root_.LaurentSeries.coe_algebraMap, mapRingHom_apply, map_ofPowerSeries]
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hf.map_of_comp_eq _ _ hι)
  have h : ι (f.coeff n) = 0 := by
    rw [← coeff_mapRingHom, ← hg, _root_.LaurentSeries.coe_algebraMap]
    exact mem_range_ofPowerSeries_iff.1 (Set.mem_range_self g) n hn
  exact Ideal.Quotient.eq_zero_iff_mem.1
    ((map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ p) K)).1 h)

/-- A Laurent series whose coefficients in negative degrees are nilpotent is a power series up to a
nilpotent: its polar part is a finite sum of nilpotent monomials. -/
theorem exists_isNilpotent_sub_of_forall_isNilpotent_coeff {f : R⸨X⸩}
    (hf : ∀ n < 0, IsNilpotent (f.coeff n)) : ∃ g : R⟦X⟧, IsNilpotent (f - g) := by
  let P : R⸨X⸩ := ∑ n ∈ Finset.Ico f.order 0, single n (f.coeff n)
  have hP : IsNilpotent P := isNilpotent_sum fun n hn ↦ by
    obtain ⟨m, hm⟩ := hf n (Finset.mem_Ico.1 hn).2
    exact ⟨m, by rw [single_pow, hm, single_eq_zero]⟩
  obtain ⟨g, hg⟩ : f - P ∈ Set.range (ofPowerSeries ℤ R) := by
    refine mem_range_ofPowerSeries_iff.2 fun n hn ↦ ?_
    have h : P.coeff n = if n ∈ Finset.Ico f.order 0 then f.coeff n else 0 := by
      simp only [P, coeff_sum, coeff_single]
      convert Finset.sum_ite_eq _ n f.coeff
    rw [coeff_sub, h]
    split_ifs with hmem
    · exact sub_self _
    · rw [sub_zero, coeff_eq_zero_of_lt_order (by simpa [hn] using hmem)]
  exact ⟨g, by rwa [hg, sub_sub_cancel]⟩

/-- A Laurent series is integral over the power series exactly when it is a power series up to a
nilpotent. -/
theorem isIntegral_iff_exists_isNilpotent_sub {f : R⸨X⸩} :
    IsIntegral R⟦X⟧ f ↔ ∃ g : R⟦X⟧, IsNilpotent (f - g) := by
  refine ⟨fun hf ↦ exists_isNilpotent_sub_of_forall_isNilpotent_coeff fun n hn ↦
    isNilpotent_coeff_of_isIntegral hf hn, fun ⟨g, hg⟩ ↦ ?_⟩
  obtain ⟨m, hm⟩ := hg
  have h : IsIntegral R⟦X⟧ (f - g) :=
    .of_pow m.succ_pos (by rw [pow_succ, hm, zero_mul]; exact isIntegral_zero)
  simpa using h.add (isIntegral_algebraMap (R := R⟦X⟧) (A := R⸨X⸩) (x := g))

/-- A Laurent series is integral over the power series exactly when its coefficients in negative
degrees are nilpotent. -/
theorem isIntegral_iff_forall_isNilpotent_coeff {f : R⸨X⸩} :
    IsIntegral R⟦X⟧ f ↔ ∀ n < 0, IsNilpotent (f.coeff n) :=
  ⟨fun hf _ hn ↦ isNilpotent_coeff_of_isIntegral hf hn, fun hf ↦
    isIntegral_iff_exists_isNilpotent_sub.2 (exists_isNilpotent_sub_of_forall_isNilpotent_coeff hf)⟩

end TauCeti.LaurentSeries
