/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralIdeal

/-!
# Idelic generators of integral ideals

Let `R` be a Dedekind domain with fraction field `K` and `Ô = ∏_v 𝒪_v` its integral finite adeles.
A nonzero ideal `N` of `R` becomes principal in `Ô`: if `t` is an integral finite idele with
`toIntegralIdeal t = N`, then `NÔ = tÔ`, and for a finite adele `y` we have `c y ∈ Ô` for all
`c ∈ N` exactly when `t y ∈ Ô`. The idele `t` can be chosen to be `1` at the places not dividing
`N`; its order at every place `v` is the multiplicity of `v` in `N`. Together with the reduction
`Ô → R ⧸ N`, whose kernel is `NÔ`, this describes `Ô ⧸ tÔ` as `R ⧸ N`.

## Main declarations

* `IsDedekindDomain.FiniteAdeleRing.exists_toFractionalIdeal_eq_and_apply_eq_one`: an invertible
  fractional ideal is represented by a finite idele that is `1` at the places where the ideal
  has multiplicity zero.
* `IsDedekindDomain.FiniteAdeleRing.completedIdeal_toIntegralIdeal`: `NÔ = tÔ` when `t` defines
  `N`.
* `IsDedekindDomain.FiniteAdeleRing.forall_algebraMap_mul_mem_integralAdeles_iff`: `N y ⊆ Ô`
  exactly when `t y ∈ Ô`.
* `IsDedekindDomain.FiniteAdeleRing.integralAdelesToQuotient`: the reduction `Ô → R ⧸ N`
  extending `R → R ⧸ N`, with kernel `NÔ`.
* `IsDedekindDomain.FiniteAdeleRing.exists_idelicGenerator`: the idelic generator of `N`, with
  all of the above properties.

## References

* Ported from `New.exists_idele_v_eq_exp_neg_multiplicity`,
  `New.forall_smul_mem_Ô_iff_of_map_eq_span`, `New.mem_span_integralIdele_iff` and
  `New.exists_reduction_and_idele_generator` in `src/Lib/Adelic/Adeles/LocalFactors.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean), restated for a general Dedekind domain on
  `toIntegralIdeal`, `completedIdeal` and `quotientEquivQuotientCompletedIdeal`.
-/

public section
noncomputable section

open IsDedekindDomain HeightOneSpectrum
open scoped nonZeroDivisors

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Every invertible fractional ideal `I` is represented by a finite idele `t` with `t_v = 1` at
every place `v` where `I` has multiplicity zero. -/
theorem exists_toFractionalIdeal_eq_and_apply_eq_one (I : (FractionalIdeal R⁰ K)ˣ) :
    ∃ t : 𝔸ᶠ[R, K]ˣ, toFractionalIdeal t = I ∧
      ∀ v : HeightOneSpectrum R, FractionalIdeal.count K v (I : FractionalIdeal R⁰ K) = 0 →
        (t : 𝔸ᶠ[R, K]) v = 1 := by
  classical
  obtain ⟨x, rfl⟩ := toFractionalIdeal_surjective I
  -- Replace the coordinates of `x` by `1` where its order vanishes.
  let b : 𝔸ᶠ[R, K] := ⟨fun v ↦ if adicOrd x v = 0 then 1 else (x : 𝔸ᶠ[R, K]) v, by
    filter_upwards [(x : 𝔸ᶠ[R, K]).property] with v hv
    split_ifs
    exacts [one_mem _, hv]⟩
  have hb (v : HeightOneSpectrum R) :
      b v = if adicOrd x v = 0 then 1 else (x : 𝔸ᶠ[R, K]) v := rfl
  have hval (v : HeightOneSpectrum R) :
      Valued.v (b v) = Valued.v ((x : 𝔸ᶠ[R, K]) v) := by
    rw [hb]
    split_ifs with h
    · rw [map_one, (adicOrd_eq_zero_iff.mp h)]
    · rfl
  have hunit : IsUnit b := isUnit_iff.mpr
    ⟨fun v h ↦ valued_coe_units_apply_ne_zero x v (by rw [← hval, h, map_zero]),
      by filter_upwards [(isUnit_iff.mp x.isUnit).2] with v hv; rw [hval, hv]⟩
  refine ⟨hunit.unit, ?_, fun v hv ↦ ?_⟩
  · rw [toFractionalIdeal_apply, toFractionalIdeal_apply]
    refine finprod_congr fun v ↦ ?_
    rw [adicOrd_def, adicOrd_def, IsUnit.unit_spec, hval]
  · rw [count_coe_toFractionalIdeal] at hv
    simp only [IsUnit.unit_spec, hb, hv, ↓reduceIte]

/-- The multiplicity of a place `v` in a nonzero integral ideal `N` is zero exactly when `N` is
not contained in `v`. -/
theorem count_coeIdeal_eq_zero_iff {N : Ideal R} (hN : N ≠ ⊥) (v : HeightOneSpectrum R) :
    FractionalIdeal.count K v (N : FractionalIdeal R⁰ K) = 0 ↔ ¬N ≤ v.asIdeal := by
  classical
  rw [FractionalIdeal.count_coeIdeal K v hN, Nat.cast_eq_zero, ← Ideal.dvd_iff_le,
    ← Associates.count_ne_zero_iff_dvd hN v.irreducible, not_not]

/-- Every nonzero integral ideal `N` is defined by an integral finite idele `t` with `t_v = 1` at
the places `v` not dividing `N`. -/
theorem exists_toIntegralIdeal_eq_and_apply_eq_one (N : (Ideal R)⁰) :
    ∃ t : integralFiniteIdeles R K, toIntegralIdeal t = N ∧
      ∀ v : HeightOneSpectrum R, ¬(N : Ideal R) ≤ v.asIdeal →
        ((t : 𝔸ᶠ[R, K]ˣ) : 𝔸ᶠ[R, K]) v = 1 := by
  obtain ⟨t, ht, ht1⟩ := exists_toFractionalIdeal_eq_and_apply_eq_one (FractionalIdeal.mk0 K N)
  have hint : t ∈ integralFiniteIdeles R K := by
    rw [mem_integralFiniteIdeles, ← toFractionalIdeal_le_one_iff, ht, FractionalIdeal.coe_mk0]
    exact FractionalIdeal.coeIdeal_le_one
  refine ⟨⟨t, hint⟩, Subtype.ext (FractionalIdeal.coeIdeal_injective (K := K) ?_), fun v hv ↦ ?_⟩
  · dsimp only
    rw [coe_toIntegralIdeal, ht, FractionalIdeal.coe_mk0]
  · refine ht1 v ?_
    rw [FractionalIdeal.coe_mk0]
    exact (count_coeIdeal_eq_zero_iff (nonZeroDivisors.coe_ne_zero N) v).mpr hv

/-- **Idelic generator of an ideal.** If the integral finite idele `t` defines the nonzero ideal
`N` of `R`, then `NÔ = tÔ` in the integral finite adeles `Ô`. -/
theorem completedIdeal_toIntegralIdeal (t : integralFiniteIdeles R K) :
    completedIdeal K (toIntegralIdeal t : Ideal R) =
      Ideal.span {(⟨(t : 𝔸ᶠ[R, K]ˣ), mem_integralFiniteIdeles.mp t.property⟩ :
        integralAdeles R K)} := by
  have hN : (toIntegralIdeal t : Ideal R) ≠ ⊥ := nonZeroDivisors.coe_ne_zero _
  have ht : toFractionalIdeal (t : 𝔸ᶠ[R, K]ˣ) =
      FractionalIdeal.mk0 K ⟨_, mem_nonZeroDivisors_of_ne_zero hN⟩ :=
    Units.ext (by rw [FractionalIdeal.coe_mk0, coe_toIntegralIdeal])
  ext x
  rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal hN, mem_finiteAdelicIdeal_iff _ ht,
    Ideal.mem_span_singleton]
  refine ⟨fun hx ↦ ⟨⟨_, hx⟩, Subtype.ext ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · simp [← mul_assoc]
  · rw [hc, Subalgebra.coe_mul, ← mul_assoc, Units.inv_mul, one_mul]
    exact c.property

/-- If the integral finite idele `t` defines the nonzero ideal `N` of `R`, then for a finite adele
`y`, `c y` is integral for every `c ∈ N` exactly when `t y` is integral. -/
theorem forall_algebraMap_mul_mem_integralAdeles_iff (t : integralFiniteIdeles R K)
    (y : 𝔸ᶠ[R, K]) :
    (∀ c ∈ (toIntegralIdeal t : Ideal R), algebraMap R 𝔸ᶠ[R, K] c * y ∈ integralAdeles R K) ↔
      ((t : 𝔸ᶠ[R, K]ˣ) : 𝔸ᶠ[R, K]) * y ∈ integralAdeles R K := by
  -- The `c ∈ Ô` with `c y ∈ Ô` form an ideal `J`; it contains `N` iff it contains `NÔ = tÔ`.
  let J : Ideal (integralAdeles R K) :=
    (finiteAdelicIdeal 1).comap (LinearMap.toSpanSingleton (integralAdeles R K) 𝔸ᶠ[R, K] y)
  have hJ (c : integralAdeles R K) : c ∈ J ↔ (c : 𝔸ᶠ[R, K]) * y ∈ integralAdeles R K := by
    simp [J, Subalgebra.smul_def]
  calc (∀ c ∈ (toIntegralIdeal t : Ideal R), algebraMap R 𝔸ᶠ[R, K] c * y ∈ integralAdeles R K)
      ↔ (toIntegralIdeal t : Ideal R) ≤ J.comap (algebraMap R (integralAdeles R K)) := by
        simp only [le_iff_mem_imp_mem, Ideal.mem_comap, hJ, Subalgebra.coe_algebraMap]
    _ ↔ completedIdeal K (toIntegralIdeal t : Ideal R) ≤ J := by
        rw [completedIdeal_def, Ideal.map_le_iff_le_comap]
    _ ↔ _ := by rw [completedIdeal_toIntegralIdeal, Ideal.span_singleton_le_iff_mem, hJ]

variable (K) in
/-- For a nonzero ideal `N` of `R`, the reduction `Ô → R ⧸ N` of the integral finite adeles:
the quotient map `Ô → Ô ⧸ NÔ` followed by the inverse of `quotientEquivQuotientCompletedIdeal`. -/
def integralAdelesToQuotient {N : Ideal R} (hN : N ≠ ⊥) : integralAdeles R K →+* R ⧸ N :=
  (quotientEquivQuotientCompletedIdeal K hN).symm.toRingHom.comp (Ideal.Quotient.mk _)

/-- The reduction `Ô → R ⧸ N` extends the quotient map `R → R ⧸ N`. -/
@[simp]
theorem integralAdelesToQuotient_algebraMap {N : Ideal R} (hN : N ≠ ⊥) (r : R) :
    integralAdelesToQuotient K hN (algebraMap R (integralAdeles R K) r) =
      Ideal.Quotient.mk N r := by
  rw [integralAdelesToQuotient, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, RingEquiv.symm_apply_eq, quotientEquivQuotientCompletedIdeal_mk]

/-- The kernel of the reduction `Ô → R ⧸ N` is `NÔ`. -/
theorem ker_integralAdelesToQuotient {N : Ideal R} (hN : N ≠ ⊥) :
    RingHom.ker (integralAdelesToQuotient K hN) = completedIdeal K N := by
  ext x
  rw [RingHom.mem_ker, integralAdelesToQuotient, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, RingEquiv.symm_apply_eq, map_zero, Ideal.Quotient.eq_zero_iff_mem]

/-- The reduction `Ô → R ⧸ N` is surjective. -/
theorem integralAdelesToQuotient_surjective {N : Ideal R} (hN : N ≠ ⊥) :
    Function.Surjective (integralAdelesToQuotient K hN) := fun x ↦ by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨_, integralAdelesToQuotient_algebraMap hN r⟩

/-- **Idelic generators of ideals.** A nonzero ideal `N` of `R` is defined by an integral finite
idele `t` such that: `t_v = 1` at the places `v` not dividing `N`; the order of `t` at every place
`v` is the multiplicity of `v` in `N`; `NÔ = tÔ` is the kernel of the reduction `Ô → R ⧸ N`; and
for a finite adele `y`, `c y ∈ Ô` for all `c ∈ N` exactly when `t y ∈ Ô`. -/
theorem exists_idelicGenerator {N : Ideal R} (hN : N ≠ ⊥) :
    ∃ t : integralFiniteIdeles R K,
      (toIntegralIdeal t : Ideal R) = N ∧
      (∀ v : HeightOneSpectrum R, ¬N ≤ v.asIdeal → ((t : 𝔸ᶠ[R, K]ˣ) : 𝔸ᶠ[R, K]) v = 1) ∧
      (∀ v : HeightOneSpectrum R,
        adicOrd (t : 𝔸ᶠ[R, K]ˣ) v = FractionalIdeal.count K v (N : FractionalIdeal R⁰ K)) ∧
      RingHom.ker (integralAdelesToQuotient K hN) =
        Ideal.span {(⟨(t : 𝔸ᶠ[R, K]ˣ), mem_integralFiniteIdeles.mp t.property⟩ :
          integralAdeles R K)} ∧
      ∀ y : 𝔸ᶠ[R, K], (∀ c ∈ N, algebraMap R 𝔸ᶠ[R, K] c * y ∈ integralAdeles R K) ↔
        ((t : 𝔸ᶠ[R, K]ˣ) : 𝔸ᶠ[R, K]) * y ∈ integralAdeles R K := by
  obtain ⟨t, ht, ht1⟩ :=
    exists_toIntegralIdeal_eq_and_apply_eq_one (K := K) ⟨N, mem_nonZeroDivisors_of_ne_zero hN⟩
  have htN : (toIntegralIdeal t : Ideal R) = N := congrArg Subtype.val ht
  refine ⟨t, htN, ht1, fun v ↦ ?_, ?_, fun y ↦ ?_⟩
  · rw [← count_coe_toFractionalIdeal, ← coe_toIntegralIdeal, htN]
  · rw [ker_integralAdelesToQuotient, ← completedIdeal_toIntegralIdeal, htN]
  · rw [← forall_algebraMap_mul_mem_integralAdeles_iff, htN]

end IsDedekindDomain.FiniteAdeleRing
