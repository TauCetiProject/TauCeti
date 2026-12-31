/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.QuotientRing
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal.Support
import TauCeti.RingTheory.Ideal.Span.Basic

/-!
# Lifting units modulo an ideal to the integral finite adeles

Let `R` be a Dedekind domain with fraction field `K`, let `Ô = ∏_v 𝒪_v` be its ring of integral
finite adeles, and let `N` be a nonzero ideal of `R`. The reduction `Ô → R ⧸ N` is surjective on
units. A unit of `R ⧸ N` is the class of some `r ∈ R`, which is a local unit at the places dividing
`N` and at almost all others; replacing its components at the remaining finitely many places by `1`
gives a unit of `Ô` with the same reduction. In contrast `Rˣ → (R ⧸ N)ˣ` is rarely surjective.

For `ℚ` and `N ≥ 1` the quotient `ℤ ⧸ Nℤ` is `ℤ/N`, and the reduction is the ring homomorphism
`Ô → ℤ/N`.

## Main definitions

* `IsDedekindDomain.FiniteAdeleRing.integralAdelesToZMod N`: the reduction `Ô → ℤ/N` for `ℚ`.
* `IsDedekindDomain.FiniteAdeleRing.quotientCompletedIdealEquivZMod N`: the isomorphism
  `Ô/NÔ ≃ ℤ/N` that it induces.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.units_map_integralAdelesToQuotient_surjective`: the map
  `Ôˣ → (R ⧸ N)ˣ` is surjective.
* `IsDedekindDomain.FiniteAdeleRing.ker_integralAdelesToZMod`: the kernel of `Ô → ℤ/N` is `NÔ`.
* `IsDedekindDomain.FiniteAdeleRing.units_map_integralAdelesToZMod_surjective`: the map
  `Ôˣ → (ℤ/N)ˣ` is surjective.
-/

public section

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- For `r ∈ R` there is a unit of `Ô` whose component is `r` at every place where `r` is a local
unit; its other components are `1`. -/
private theorem exists_units_apply_eq (r : R) :
    ∃ ε : (integralAdeles R K)ˣ, ∀ v : HeightOneSpectrum R, r ∉ v.asIdeal →
      ((ε : integralAdeles R K) : FiniteAdeleRing R K) v =
        ((algebraMap R K r : K) : v.adicCompletion K) := by
  classical
  have hval (v : HeightOneSpectrum R) (hv : r ∉ v.asIdeal) :
      Valued.v ((algebraMap R K r : K) : v.adicCompletion K) = 1 := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
      HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.2 hv
  -- Replace the components of `r` at the other places by `1`.
  let x : FiniteAdeleRing R K :=
    ⟨fun v ↦ if r ∈ v.asIdeal then 1 else ((algebraMap R K r : K) : v.adicCompletion K), by
      refine Filter.Eventually.of_forall fun v ↦ ?_
      dsimp only
      split_ifs with h
      · exact one_mem _
      · exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (hval v h).le⟩
  have hxv (v : HeightOneSpectrum R) : x v =
      if r ∈ v.asIdeal then 1 else ((algebraMap R K r : K) : v.adicCompletion K) := rfl
  have hx1 (v : HeightOneSpectrum R) : Valued.v (x v) = 1 := by
    rw [hxv]
    split_ifs with h
    · exact map_one _
    · exact hval v h
  have hx : IsUnit x := isUnit_iff.2
    ⟨fun v h ↦ one_ne_zero ((hx1 v).symm.trans (by rw [h, map_zero])), .of_forall hx1⟩
  obtain ⟨ε, hε⟩ : hx.unit ∈ (Units.map ((integralAdeles R K).val.toRingHom :
      integralAdeles R K →* FiniteAdeleRing R K)).range := by
    rw [range_units_map_val_eq_integralUnits, mem_integralUnits_iff]
    exact hx1
  refine ⟨ε, fun v hv ↦ ?_⟩
  have hεx : ((ε : integralAdeles R K) : FiniteAdeleRing R K) = x := by
    simpa only [Units.coe_map, MonoidHom.coe_ofClass, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, Subalgebra.coe_val, IsUnit.unit_spec] using congrArg Units.val hε
  rw [hεx, hxv, ite_eq_right hv]

/-- **Units modulo `N` lift to the integral finite adeles**: for `N ≠ 0` the reduction
`Ô → R ⧸ N` is surjective on units. -/
theorem units_map_integralAdelesToQuotient_surjective {N : Ideal R} (hN : N ≠ ⊥) :
    Function.Surjective
      (Units.map (integralAdelesToQuotient K hN : integralAdeles R K →* R ⧸ N)) := by
  intro u
  -- Lift `u` to a nonzero element `r` of `R`.
  obtain ⟨r, hr₀, hr⟩ : ∃ r : R, r ≠ 0 ∧ Ideal.Quotient.mk N r = u := by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (u : R ⧸ N)
    rcases eq_or_ne r 0 with rfl | h
    · obtain ⟨a, haN, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
      exact ⟨a, ha, by rw [← hr, map_zero, Ideal.Quotient.eq_zero_iff_mem.2 haN]⟩
    · exact ⟨r, h, hr⟩
  -- The places at which `r` is not a unit are finite in number and do not divide `N`.
  have hfin : {v : HeightOneSpectrum R | r ∈ v.asIdeal}.Finite :=
    (Ideal.finite_factors (I := Ideal.span {r}) (by simpa using hr₀)).subset fun v hv ↦
      Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hv)
  have hNv (v : HeightOneSpectrum R) (hv : r ∈ v.asIdeal) : ¬N ≤ v.asIdeal := by
    intro h
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective ((u⁻¹ : (R ⧸ N)ˣ) : R ⧸ N)
    have h1 : r * s - 1 ∈ N := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hr, hs, map_one, Units.mul_inv,
        sub_self]
    have h2 := sub_mem (v.asIdeal.mul_mem_right s hv) (h h1)
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using h2))
  -- Replace the components of `r` at these places by `1`.
  obtain ⟨ε, hε⟩ := exists_units_apply_eq K r
  refine ⟨ε, Units.ext ?_⟩
  rw [Units.coe_map, MonoidHom.coe_ofClass, ← hr,
    ← integralAdelesToQuotient_algebraMap (K := K) hN r, ← sub_eq_zero, ← map_sub,
    ← RingHom.mem_ker, ker_integralAdelesToQuotient]
  refine mem_completedIdeal_of_forall_notMem_eq_zero (S := hfin.toFinset)
    (fun v hv ↦ hNv v (by simpa using hv)) fun v hv ↦ ?_
  have hv' : r ∉ v.asIdeal := by simpa using hv
  rw [AddSubgroupClass.coe_sub, sub_apply, hε v hv', sub_eq_zero, coe_algebraMap_integralAdeles,
    algebraMap_apply]

/-! ### Reduction modulo `N` for `ℚ` -/

section ZMod

variable (N : ℕ) [NeZero N]

/-- The reduction `Ô → ℤ/N` of the integral finite adeles of `ℚ` modulo `N`. -/
noncomputable def integralAdelesToZMod : integralAdeles ℤ ℚ →+* ZMod N :=
  (Int.quotientSpanNatEquivZMod N).toRingHom.comp
    (integralAdelesToQuotient ℚ (Ideal.span_singleton_natCast_ne_bot (NeZero.ne N)))

/-- The isomorphism `Ô/NÔ ≃ ℤ/N` induced by the reduction `Ô → ℤ/N`. -/
noncomputable def quotientCompletedIdealEquivZMod :
    integralAdeles ℤ ℚ ⧸ completedIdeal ℚ (Ideal.span {(N : ℤ)}) ≃+* ZMod N :=
  (quotientEquivQuotientCompletedIdeal ℚ
      (Ideal.span_singleton_natCast_ne_bot (NeZero.ne N))).symm.trans
    (Int.quotientSpanNatEquivZMod N)

/-- The isomorphism `Ô/NÔ ≃ ℤ/N` sends the class of `x` to the reduction of `x`. -/
@[simp]
theorem quotientCompletedIdealEquivZMod_mk (x : integralAdeles ℤ ℚ) :
    quotientCompletedIdealEquivZMod N (Ideal.Quotient.mk _ x) = integralAdelesToZMod N x := by
  simp [quotientCompletedIdealEquivZMod, integralAdelesToZMod, integralAdelesToQuotient_apply]

/-- The reduction `Ô → ℤ/N` is surjective. -/
theorem integralAdelesToZMod_surjective : Function.Surjective (integralAdelesToZMod N) :=
  (Int.quotientSpanNatEquivZMod N).surjective.comp
    (integralAdelesToQuotient_surjective (K := ℚ)
      (Ideal.span_singleton_natCast_ne_bot (NeZero.ne N)))

/-- The kernel of the reduction `Ô → ℤ/N` is `NÔ`. -/
theorem ker_integralAdelesToZMod :
    RingHom.ker (integralAdelesToZMod N) = completedIdeal ℚ (Ideal.span {(N : ℤ)}) := by
  rw [integralAdelesToZMod,
    ← ker_integralAdelesToQuotient (Ideal.span_singleton_natCast_ne_bot (NeZero.ne N))]
  exact RingHom.ker_equiv_comp
    (integralAdelesToQuotient ℚ (Ideal.span_singleton_natCast_ne_bot (NeZero.ne N)))
    (Int.quotientSpanNatEquivZMod N)

/-- The reduction of `x` modulo `N` depends only on the components of `x` at the places
dividing `N`. -/
theorem integralAdelesToZMod_congr {x y : integralAdeles ℤ ℚ}
    (h : ∀ v : HeightOneSpectrum ℤ, Ideal.span {(N : ℤ)} ≤ v.asIdeal →
      (x : FiniteAdeleRing ℤ ℚ) v = (y : FiniteAdeleRing ℤ ℚ) v) :
    integralAdelesToZMod N x = integralAdelesToZMod N y := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, ker_integralAdelesToZMod,
    mem_completedIdeal_iff_forall_valued_le]
  intro v k hk hle
  rw [AddSubgroupClass.coe_sub, sub_apply, h v (hle.trans (Ideal.pow_le_self hk.ne')), sub_self,
    map_zero]
  exact zero_le

/-- The reduction `Ôˣ → (ℤ/N)ˣ` is surjective. -/
theorem units_map_integralAdelesToZMod_surjective :
    Function.Surjective (Units.map (integralAdelesToZMod N : integralAdeles ℤ ℚ →* ZMod N)) := by
  intro u
  obtain ⟨ε, hε⟩ := units_map_integralAdelesToQuotient_surjective ℚ
    (Ideal.span_singleton_natCast_ne_bot (NeZero.ne N))
    (Units.map (Int.quotientSpanNatEquivZMod N).symm.toMonoidHom u)
  refine ⟨ε, Units.ext ?_⟩
  have h := congrArg Units.val hε
  simp only [Units.coe_map, MonoidHom.coe_ofClass] at h ⊢
  rw [integralAdelesToZMod, RingHom.comp_apply, h]
  exact (Int.quotientSpanNatEquivZMod N).apply_symm_apply _

end ZMod

end IsDedekindDomain.FiniteAdeleRing
