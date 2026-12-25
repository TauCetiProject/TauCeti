/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Unramified.Basic
public import TauCeti.RingTheory.LaurentSeries.Basic
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.Algebra.Ring.Hom
import TauCeti.RingTheory.HahnSeries.Ideal
import TauCeti.RingTheory.LaurentSeries.IntegrallyClosed
import TauCeti.RingTheory.LaurentSeries.Rescale
import TauCeti.RingTheory.PowerSeries.CyclotomicSeries
import TauCeti.RingTheory.Unramified.AdicCompletion
import TauCeti.RingTheory.Unramified.Epi

/-!
# Unramified algebras over power series subrings of Laurent series

Let `R` be a commutative ring, not necessarily reduced, and let `T` be a finite, formally unramified
`S`-algebra, for instance a finite étale one or a quotient of `S`. A ring homomorphism
`f : T → R⸨X⸩` that carries `S` into `R⟦X⟧` carries `T` into `R⟦X⟧`. The theorem states finiteness
in the equivalent form that `T` is integral and of finite type.

If `R` is a domain this only needs integrality, because the power series over a field are integrally
closed. In general an integral element of `R⸨X⸩` is a power series up to a nilpotent. So the values
of `f` are power series up to nilpotents, and hence power series, because an unramified algebra of
finite type whose elements are scalars up to nilpotents is a quotient of its base ring
(`RingHom.map_mem_of_formallyUnramified_of_forall_exists_isNilpotent_sub`). Finiteness of `T` alone
does not suffice: if `R` has characteristic two and `ε ≠ 0` satisfies `ε ^ 2 = 0`, then `1 + ε X⁻¹`
is a root of `Y ^ 2 - 1`, but it is not a power series.

Similarly, if `T` is a formally unramified `S`-algebra and `f : T → R⸨X⸩` takes constant values on
`S`, then it takes constant values on `T`. No finiteness is needed here. After adjoining a variable
`Y` to the coefficients, `f` and its composite with the rescaling `X ↦ (1 + Y) X` agree on `S` and
modulo `Y`, so they are equal. Hence `(1 + Y) ^ n a = a` for the coefficient `a` of degree `n` of a
value of `f`, and `a = 0` if `n ≠ 0`.

## Main results

* `RingHom.map_mem_range_ofPowerSeries_of_formallyUnramified`: the first statement.
* `RingHom.map_mem_range_C_of_formallyUnramified`: the second statement.
-/

public section

open scoped LaurentSeries PowerSeries

namespace RingHom

variable {S T R : Type*} [CommRing S] [CommRing T] [Algebra S T] [CommRing R]

/-- Let `T` be an integral, formally unramified `S`-algebra of finite type. A ring homomorphism from
`T` to the Laurent series over any commutative ring that takes power series values on `S` takes
power series values on `T`. -/
theorem map_mem_range_ofPowerSeries_of_formallyUnramified [Algebra.FormallyUnramified S T]
    [Algebra.FiniteType S T] [Algebra.IsIntegral S T] (f : T →+* R⸨X⸩)
    (hf : ∀ s, f (algebraMap S T s) ∈ (HahnSeries.ofPowerSeries ℤ R).range) (t : T) :
    f t ∈ (HahnSeries.ofPowerSeries ℤ R).range := by
  refine f.map_mem_of_formallyUnramified_of_forall_exists_isNilpotent_sub _ hf (fun t ↦ ?_) t
  -- The value `f t` is integral over the power series, since `t` is integral over `S`.
  let φ := (f.comp (algebraMap S T)).codRestrictOfInjective _ HahnSeries.ofPowerSeries_injective hf
  have hφ : (algebraMap R⟦X⟧ R⸨X⸩).comp φ = f.comp (algebraMap S T) := RingHom.ext fun s ↦ by
    rw [comp_apply, LaurentSeries.coe_algebraMap]
    exact codRestrictOfInjective_comp_apply _ _ HahnSeries.ofPowerSeries_injective hf s
  obtain ⟨g, hg⟩ := TauCeti.LaurentSeries.isIntegral_iff_exists_isNilpotent_sub.1
    ((Algebra.IsIntegral.isIntegral (R := S) t).map_of_comp_eq φ f hφ)
  exact ⟨g, ⟨g, rfl⟩, hg⟩

/-- Let `T` be a formally unramified `S`-algebra. A ring homomorphism from `T` to the Laurent series
over any commutative ring that takes constant values on `S` takes constant values on `T`. In
contrast to `RingHom.map_mem_range_ofPowerSeries_of_formallyUnramified`, no finiteness is needed. -/
theorem map_mem_range_C_of_formallyUnramified [Algebra.FormallyUnramified S T] (f : T →+* R⸨X⸩)
    (hf : ∀ s, f (algebraMap S T s) ∈ (HahnSeries.C : R →+* R⸨X⸩).range) (t : T) :
    f t ∈ (HahnSeries.C : R →+* R⸨X⸩).range := by
  obtain ⟨u, hu⟩ : IsUnit (1 + PowerSeries.X : R⟦X⟧) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by simp)
  have hu₀ : Units.map ((PowerSeries.constantCoeff : R⟦X⟧ →+* R) : R⟦X⟧ →* R) u = 1 :=
    Units.ext (by simp [hu])
  let g : T →+* R⟦X⟧⸨X⸩ := (HahnSeries.mapRingHom PowerSeries.C).comp f
  -- Rescaling by `u` fixes `g`: it does so on `S`, whose values are constant, and modulo `Y`.
  have h : (TauCeti.LaurentSeries.rescale u).toRingEquiv.toRingHom.comp g = g := by
    refine Algebra.FormallyUnramified.ringHom_ext (R := S)
      (K := (Ideal.span {PowerSeries.X}).map HahnSeries.C) (RingHom.ext fun s ↦ ?_) fun t ↦ ?_
    · obtain ⟨r, hr⟩ := hf s
      simp [g, ← hr, HahnSeries.C_apply]
    · rw [Ideal.Quotient.eq, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton,
        HahnSeries.C_dvd_iff_dvd_coeff]
      intro n
      rw [PowerSeries.X_dvd_iff, ← HahnSeries.coeff_mapRingHom, map_sub]
      simp [TauCeti.LaurentSeries.mapRingHom_rescale, hu₀]
  refine ⟨(f t).coeff 0, HahnSeries.ext <| funext fun n ↦ ?_⟩
  obtain rfl | hn := eq_or_ne n 0
  · rw [HahnSeries.C_apply, HahnSeries.coeff_single_same]
  rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hn]
  -- So `u ^ n` fixes the coefficient `a` of degree `n`, and hence so does `u ^ m` for `m = |n|`.
  have hfix : ((u ^ n : R⟦X⟧ˣ) : R⟦X⟧) * PowerSeries.C ((f t).coeff n) =
      PowerSeries.C ((f t).coeff n) := by
    simpa [g] using congrArg (HahnSeries.coeff · n) (RingHom.congr_fun h t)
  obtain ⟨m, hm, hfix⟩ : ∃ m : ℕ, m ≠ 0 ∧
      (u : R⟦X⟧) ^ m * PowerSeries.C ((f t).coeff n) = PowerSeries.C ((f t).coeff n) := by
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact ⟨m, by simpa using hn, by simpa using hfix⟩
    · refine ⟨m, by simpa using hn, ?_⟩
      conv_lhs => rw [← hfix]
      rw [← mul_assoc, zpow_neg, zpow_natCast, ← Units.val_pow_eq_pow_val, Units.mul_inv, one_mul]
  -- The coefficient of `Y ^ m` in `(1 + Y) ^ m a = a` is `a = 0`.
  simpa [hu, PowerSeries.coeff_mul_C, PowerSeries.coeff_C, hm, PowerSeries.coeff_one_add_X_pow]
    using (congrArg (PowerSeries.coeff m) hfix).symm

end RingHom
