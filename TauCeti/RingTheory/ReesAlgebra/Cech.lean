/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
public import TauCeti.RingTheory.ReesAlgebra.Grading
import TauCeti.Algebra.Algebra.Operations
import TauCeti.RingTheory.ReesAlgebra.AffineBlowup
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# The two-chart Čech sequence of an affine blowup

Let `I = (a, b)` be an ideal of a commutative ring `R`. The blowup `Proj R[It]` of `Spec R` along
`I` is covered by the two standard charts, the homogeneous localizations of the Rees algebra at
the degree-one elements `a t` and `b t`. This file computes the two-term Čech complex
`R → R[It]_(at) × R[It]_(bt) → R[It]_(at · bt)` of this cover at the level of rings.

## Main results

* `reesAlgebra.exists_awayMap_sub_awayMap_eq`: every function on the intersection of the two
  charts is a difference of restrictions of chart functions, so the Čech differential is onto.
* `reesAlgebra.injective_algebraMap_away_monomialDegreeOne`: if `a` is a non-zero-divisor, the
  base ring embeds in the chart of `a t`.
* `reesAlgebra.awayMap_eq_iff_exists_eq_algebraMap`: if `a, b` is a weakly regular sequence and
  `b` is a non-zero-divisor, two chart functions agree on the intersection exactly when they are
  the same constant from `R`, so the kernel of the Čech differential is `R`.

These feed the cohomology of affine blowups along regular pairs: the blowup has no higher
structure-sheaf cohomology and has `R` as its ring of global functions.

## References

* The Stacks Project, [Tag 0AGS](https://stacks.math.columbia.edu/tag/0AGS), for the structure
  sheaf of the blowup of a regular local ring of dimension two.
* Adapted from [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
  `QPainleve/RingTheory/ReesAlgebra/Cech.lean`.
-/

public section

open HomogeneousLocalization Polynomial RingTheory.Sequence

namespace reesAlgebra

variable {R : Type*} [CommRing R] {I : Ideal R} {a b : R}

local notation "A" => monomialDegreeOne (I := I)
local notation "𝒜" => grade I
local notation:max "coeffMap(" ha ")" =>
  Algebra.algebraMap (self := HomogeneousLocalization.algebra 𝒜 (Submonoid.powers (A ha)))

private theorem exists_split_numerator (ha : a ∈ I) (hb : b ∈ I)
    (hI : Ideal.span {a, b} = I) {n : ℕ} {x : reesAlgebra I}
    (hx : x ∈ 𝒜 (n • (1 + 1))) :
    ∃ y ∈ 𝒜 (n • 1), ∃ z ∈ 𝒜 (n • 1), x = y * A hb ^ n - z * A ha ^ n := by
  have hx' : x ∈ 𝒜 (n + n) := by simpa [Nat.mul_two] using hx
  obtain ⟨r, hr, hrx⟩ := mem_grade_iff.mp hx'
  have hsup : Ideal.span {a} ⊔ Ideal.span {b} = I := by rw [← Ideal.span_insert, hI]
  -- a product of `2n` factors from `(a, b)` has `n` factors `a` or `n` factors `b`
  have hle : I ^ (n + n) ≤ Ideal.span {a ^ n} * I ^ n ⊔ Ideal.span {b ^ n} * I ^ n := by
    rcases n with _ | k
    · simp
    have h := Submodule.sup_pow_add_add_one_le (Ideal.span {a}) (Ideal.span {b}) k (k + 1)
    rw [hsup, show k + (k + 1) + 1 = k + 1 + (k + 1) by omega, Ideal.span_singleton_pow,
      Ideal.span_singleton_pow, pow_succ b (k + 1), ← Ideal.span_singleton_mul_span_singleton,
      mul_assoc] at h
    refine h.trans (sup_le_sup le_rfl ?_)
    rw [pow_succ' I k]
    gcongr
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hb)
  obtain ⟨rₐ, hₐ, rᵦ, hᵦ, hr⟩ := Submodule.mem_sup.mp (hle hr)
  obtain ⟨s, hs, rfl⟩ := Ideal.mem_span_singleton_mul.mp hₐ
  obtain ⟨t, ht, rfl⟩ := Ideal.mem_span_singleton_mul.mp hᵦ
  refine ⟨⟨monomial n t, monomial_mem.mpr ht⟩, by simpa using monomial_mem_grade ht,
    ⟨monomial n (-s), monomial_mem.mpr ((I ^ n).neg_mem hs)⟩,
    by simpa using monomial_mem_grade ((I ^ n).neg_mem hs), Subtype.ext ?_⟩
  rw [← hrx, ← hr]
  simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_pow, coe_monomialDegreeOne,
    monomial_pow, one_mul, monomial_mul_monomial, ← map_sub]
  congr 1
  ring

/-- Every section on the intersection of the two standard charts of a two-generated ideal
is a difference of restrictions from the charts. -/
theorem exists_awayMap_sub_awayMap_eq (ha : a ∈ I) (hb : b ∈ I)
    (hI : Ideal.span {a, b} = I) (w : Away 𝒜 (A ha * A hb)) :
    ∃ u : Away 𝒜 (A ha), ∃ v : Away 𝒜 (A hb),
      awayMap 𝒜 (monomialDegreeOne_mem_grade hb) rfl u -
        awayMap 𝒜 (monomialDegreeOne_mem_grade ha) (mul_comm (A ha) (A hb)) v = w := by
  let hₐ := monomialDegreeOne_mem_grade ha
  let hᵦ := monomialDegreeOne_mem_grade hb
  let hₐᵦ := SetLike.mul_mem_graded hₐ hᵦ
  obtain ⟨n, x, hx, rfl⟩ := Away.mk_surjective 𝒜 hₐᵦ w
  obtain ⟨y, hy, z, hz, rfl⟩ := exists_split_numerator ha hb hI hx
  refine ⟨Away.mk 𝒜 hₐ n y hy, Away.mk 𝒜 hᵦ n z hz, ?_⟩
  apply HomogeneousLocalization.val_injective
  simp only [awayMap_mk, val_sub, Away.val_mk, Localization.mk_eq_mk']
  rw [← IsLocalization.mk'_sub]
  rw [← sub_mul, IsLocalization.mk'_cancel]

private noncomputable abbrev evalAtOne (I : Ideal R) : reesAlgebra I →+* FractionRing R :=
  ((aeval (1 : FractionRing R)).comp (reesAlgebra I).val).toRingHom

private theorem isUnit_evalAtOne (ha : a ∈ I) (ha' : a ∈ nonZeroDivisors R) :
    IsUnit (evalAtOne I (A ha)) := by
  simpa [evalAtOne, coe_monomialDegreeOne] using
    IsLocalization.map_units (FractionRing R) (⟨a, ha'⟩ : nonZeroDivisors R)

/-- The chart `R[It]_(a t) ≅ R[I/a] ⊆ R_a` of a non-zero-divisor, followed by `R_a → Frac R`. -/
private noncomputable abbrev chartToFractionRing (ha : a ∈ I) (ha' : a ∈ nonZeroDivisors R) :
    Away 𝒜 (A ha) →+* FractionRing R :=
  (IsLocalization.Away.lift a (IsLocalization.map_units (FractionRing R) ⟨a, ha'⟩)).comp
    ((I.affineBlowup a (Localization.Away a)).val.comp
      (awayEquivAffineBlowup (Localization.Away a) ha).toAlgHom).toRingHom

private theorem chartToFractionRing_algebraMap (ha : a ∈ I) (ha' : a ∈ nonZeroDivisors R)
    (r : R) : chartToFractionRing ha ha' (coeffMap(ha) r) =
      algebraMap R (FractionRing R) r := by
  rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
    IsLocalization.Away.lift_eq]

private theorem chartToFractionRing_mk (ha : a ∈ I) (ha' : a ∈ nonZeroDivisors R)
    {n : ℕ} {x : reesAlgebra I} (hx : x ∈ 𝒜 (n • 1)) :
    algebraMap R (FractionRing R) (a ^ n) *
        chartToFractionRing ha ha' (Away.mk 𝒜 (monomialDegreeOne_mem_grade ha) n x hx) =
      algebraMap R (FractionRing R) ((x : R[X]).coeff n) := by
  have h := congrArg (IsLocalization.Away.lift a
    (IsLocalization.map_units (FractionRing R) ⟨a, ha'⟩))
    (algebraMap_pow_mul_awayEquivAffineBlowup_mk (Localization.Away a) ha hx)
  rwa [map_mul, map_pow, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq,
    ← map_pow] at h

private theorem chartToFractionRing_injective (ha : a ∈ I) (ha' : a ∈ nonZeroDivisors R) :
    Function.Injective (chartToFractionRing ha ha') := by
  have hloc : Function.Injective (algebraMap R (Localization.Away a)) :=
    IsLocalization.injective _ (Submonoid.powers_le.mpr ha')
  refine (((IsLocalization.lift_injective_iff _).mpr fun x y ↦ ?_).comp Subtype.val_injective).comp
    (awayEquivAffineBlowup (Localization.Away a) ha).injective
  rw [hloc.eq_iff, (IsFractionRing.injective R (FractionRing R)).eq_iff]

/-- On the chart of a non-zero-divisor, `chartToFractionRing` is evaluation at `t = 1`. -/
private theorem chartToFractionRing_eq_lift (ha : a ∈ I) (ha' : a ∈ nonZeroDivisors R) :
    chartToFractionRing ha ha' = Away.lift 𝒜 (evalAtOne I) (isUnit_evalAtOne ha ha') := by
  ext w
  obtain ⟨n, x, hx, rfl⟩ := Away.mk_surjective 𝒜 (monomialDegreeOne_mem_grade ha) w
  have hr : evalAtOne I x = algebraMap R (FractionRing R) ((x : R[X]).coeff n) := by
    have hx' : x ∈ 𝒜 n := by simpa using hx
    simpa [evalAtOne] using
      (congrArg (aeval (1 : FractionRing R)) (mem_grade_iff_monomial_coeff.mp hx')).symm
  have hu : ↑((isUnit_evalAtOne ha ha').unit ^ n) = algebraMap R (FractionRing R) (a ^ n) := by
    simp [evalAtOne, coe_monomialDegreeOne]
  refine (IsLocalization.map_units (FractionRing R) ⟨a ^ n, pow_mem ha' n⟩).mul_left_cancel
    ((chartToFractionRing_mk ha ha' hx).trans ?_)
  rw [Away.lift_mk, hr, mul_left_comm, ← hu, Units.mul_inv, mul_one]

/-- Constants embed in the standard chart of a non-zero-divisor. -/
theorem injective_algebraMap_away_monomialDegreeOne (ha : a ∈ I) (ha' : a ∈ nonZeroDivisors R) :
    Function.Injective (coeffMap(ha)) := by
  intro r s h
  apply IsFractionRing.injective R (FractionRing R)
  simpa only [chartToFractionRing_algebraMap] using congrArg (chartToFractionRing ha ha') h

/-- For a weakly regular pair with regular second element, chart functions agree on the
intersection exactly when both are restrictions of the same constant. The center ideal may
contain the pair. -/
theorem awayMap_eq_iff_exists_eq_algebraMap (ha : a ∈ I) (hb : b ∈ I)
    (hab : IsWeaklyRegular R [a, b]) (hb' : b ∈ nonZeroDivisors R)
    {u : Away 𝒜 (A ha)} {v : Away 𝒜 (A hb)} :
    awayMap 𝒜 (monomialDegreeOne_mem_grade hb) rfl u =
        awayMap 𝒜 (monomialDegreeOne_mem_grade ha) (mul_comm (A ha) (A hb)) v ↔
      ∃ r : R, u = coeffMap(ha) r ∧ v = coeffMap(hb) r := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have ha' : a ∈ nonZeroDivisors R :=
      ((Commute.isRegular_iff fun _ ↦ Commute.all _ _).2
        ((isWeaklyRegular_cons_iff R a [b]).mp hab).1).mem_nonZeroDivisors
    have hunit : IsUnit (evalAtOne I (A ha * A hb)) := by
      rw [map_mul]
      exact (isUnit_evalAtOne ha ha').mul (isUnit_evalAtOne hb hb')
    have huv := congrArg (Away.lift 𝒜 (evalAtOne I) hunit) h
    rw [← RingHom.comp_apply, Away.lift_comp_awayMap _ _ _ _ (isUnit_evalAtOne ha ha'),
      ← RingHom.comp_apply, Away.lift_comp_awayMap _ _ _ _ (isUnit_evalAtOne hb hb'),
      ← chartToFractionRing_eq_lift ha ha', ← chartToFractionRing_eq_lift hb hb'] at huv
    obtain ⟨n, x, hx, rfl⟩ := Away.mk_surjective 𝒜 (monomialDegreeOne_mem_grade ha) u
    obtain ⟨m, y, hy, rfl⟩ := Away.mk_surjective 𝒜 (monomialDegreeOne_mem_grade hb) v
    obtain ⟨r, hr⟩ := hab.mem_range_algebraMap_of_pow_mul_mem
      ⟨_, (chartToFractionRing_mk ha ha' hx).symm⟩
      ⟨_, (chartToFractionRing_mk hb hb' hy).symm.trans (congrArg (_ * ·) huv).symm⟩
    refine ⟨r, chartToFractionRing_injective ha ha' ?_, chartToFractionRing_injective hb hb' ?_⟩
    · rw [chartToFractionRing_algebraMap, hr]
    · rw [chartToFractionRing_algebraMap, hr, huv]
  · rintro ⟨r, rfl, rfl⟩
    rw [awayMap_algebraMap, awayMap_algebraMap]

end reesAlgebra
