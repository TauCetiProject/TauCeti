/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

/-!
# The degree-zero part of the fraction field of a graded domain

Let `A` be a graded domain. The homogeneous localization `A_{(0)}` of `A` at its nonzero elements
consists of the fractions `a / b` with `a` and `b` homogeneous of the same degree and `b ≠ 0`; it
is a field (`HomogeneousLocalization.isField_nonZeroDivisors`), registered as an instance. For a
projective variety with homogeneous coordinate ring `A`, it is the function field.

For a homogeneous nonzero `s`, the degree-zero part `A_{(s)}` of the localization away from `s`
is a subring of `A_{(0)}` (`HomogeneousLocalization.Away.algebraNonZeroDivisors`), the coordinate
ring of the affine chart `s ≠ 0`. When `A` is `ℕ`-graded and `s` has positive degree, `A_{(0)}` is
the fraction field of `A_{(s)}`: a fraction `a / b` of degree zero with `a`, `b` of degree `e` is
`(a bᵈ⁻¹ / sᵉ) / (bᵈ / sᵉ)`, where `d` is the degree of `s`.

Finally, when `s` has degree one, the fraction field of `A` is `A_{(0)}(s)`, with `s`
transcendental over `A_{(0)}`: a homogeneous element `a` of degree `d` is `(a / sᵈ) · sᵈ`, and
clearing the homogeneous denominators of a polynomial relation for `s` over `A_{(0)}` gives a sum
of homogeneous elements of pairwise distinct degrees. Transcendence holds for any nonzero `s` of
positive degree, and more generally, in the total fraction ring of any `ℕ`-graded ring, for every
homogeneous nonzerodivisor of positive degree.

## Main definitions

* `HomogeneousLocalization.Away.algebraNonZeroDivisors`: the inclusion `A_{(f)} → A_{(0)}` for a
  nonzerodivisor `f`, as an algebra structure.

## Main results

* `HomogeneousLocalization.isField_nonZeroDivisors`: the degree-zero part of the fraction field of
  a graded domain is a field.
* `HomogeneousLocalization.isFractionRing_away`: `A_{(0)}` is the fraction field of `A_{(s)}` for
  every nonzero homogeneous `s` of positive degree.
* `HomogeneousLocalization.adjoin_algebraMap_eq_top`: the fraction field of `A` is generated over
  `A_{(0)}` by any nonzero `s` of degree one.
* `HomogeneousLocalization.transcendental_algebraMap`: a homogeneous nonzerodivisor of positive
  degree is transcendental over `A_{(0)}`.
-/

public section

namespace HomogeneousLocalization

section General

variable {ι A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] [AddCommMonoid ι]
  [DecidableEq ι] (𝒜 : ι → σ) [GradedRing 𝒜]

/-- The degree-zero part of the fraction field of a graded domain is a field: the homogeneous
localization at the nonzero elements, whose elements are the fractions `a / b` with `a` and `b`
homogeneous of the same degree and `b ≠ 0`. -/
theorem isField_nonZeroDivisors [IsDomain A] :
    IsField (HomogeneousLocalization 𝒜 (nonZeroDivisors A)) where
  exists_pair_ne := ⟨0, 1, fun h ↦ (zero_ne_one : (0 : FractionRing A) ≠ 1) (by
    simpa using congrArg val h)⟩
  mul_comm := mul_comm
  mul_inv_cancel := by
    intro f hf
    obtain ⟨⟨d, a, b, hb⟩, rfl⟩ := mk_surjective f
    have ha : (a : A) ∈ nonZeroDivisors A :=
      mem_nonZeroDivisors_of_ne_zero fun h ↦ hf (mk_eq_zero_of_num _ (Subtype.ext h))
    -- the inverse of `a / b` with `a ≠ 0` is `b / a`
    refine ⟨mk ⟨d, b, a, ha⟩, val_injective _ ?_⟩
    rw [val_mul, val_mk, val_mk, val_one, Localization.mk_mul]
    convert Localization.mk_self (⟨b, hb⟩ * ⟨a, ha⟩ : nonZeroDivisors A) using 2
    rw [Submonoid.coe_mul, mul_comm]

/-- The degree-zero part of the fraction field of a graded domain, as a field. -/
noncomputable instance instFieldNonZeroDivisors [IsDomain A] :
    Field (HomogeneousLocalization 𝒜 (nonZeroDivisors A)) :=
  (isField_nonZeroDivisors 𝒜).toField

/-- For a nonzerodivisor `f`, the degree-zero part `A_{(f)}` of the localization away from `f` is
a subring of the degree-zero part of the total fraction ring of `A`. This is not an instance
because it depends on the proof that `f` is a nonzerodivisor. -/
noncomputable abbrev Away.algebraNonZeroDivisors {f : A} (hf : f ∈ nonZeroDivisors A) :
    Algebra (Away 𝒜 f) (HomogeneousLocalization 𝒜 (nonZeroDivisors A)) :=
  (mapId 𝒜 (Submonoid.powers_le.mpr hf)).toAlgebra

/-- The inclusion `A_{(f)} → A_{(0)}` sends the fraction `a / fⁿ` to itself. -/
@[simp]
theorem Away.val_algebraMap_mk {f : A} (hf0 : f ∈ nonZeroDivisors A) {d : ι} (hf : f ∈ 𝒜 d)
    (n : ℕ) {a : A} (ha : a ∈ 𝒜 (n • d)) :
    letI := Away.algebraNonZeroDivisors 𝒜 hf0
    (algebraMap (Away 𝒜 f) (HomogeneousLocalization 𝒜 (nonZeroDivisors A))
      (Away.mk 𝒜 hf n a ha)).val =
      Localization.mk a (⟨f ^ n, pow_mem hf0 n⟩ : nonZeroDivisors A) :=
  -- `mapId` acts on representatives by the identity (`HomogeneousLocalization.map_mk`)
  HomogeneousLocalization.val_mk _

end General

section NatGraded

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ)
  [GradedRing 𝒜] {s : A}

/-- **The degree-zero part of the fraction field is the fraction field of every affine chart**:
for a nonzero homogeneous `s` of positive degree in an `ℕ`-graded domain `A`, the degree-zero part
`A_{(0)}` of the fraction field of `A` is the fraction field of `A_{(s)}`. -/
theorem isFractionRing_away [IsDomain A] {d : ℕ} (hs : s ∈ 𝒜 d) (hd : 0 < d)
    (hs0 : s ∈ nonZeroDivisors A) :
    letI := Away.algebraNonZeroDivisors 𝒜 hs0
    IsFractionRing (Away 𝒜 s) (HomogeneousLocalization 𝒜 (nonZeroDivisors A)) := by
  let _ := Away.algebraNonZeroDivisors 𝒜 hs0
  -- a fraction `a / sⁿ` maps to zero only if `a = 0`
  have hzero {n : ℕ} {a : A} (ha : a ∈ 𝒜 (n • d))
      (h : algebraMap (Away 𝒜 s) (HomogeneousLocalization 𝒜 (nonZeroDivisors A))
        (Away.mk 𝒜 hs n a ha) = 0) : a = 0 := by
    have h' := congrArg val h
    rw [Away.val_algebraMap_mk, val_zero, Localization.mk_eq_mk',
      IsLocalization.mk'_eq_zero_iff] at h'
    obtain ⟨⟨m, hm⟩, hma⟩ := h'
    exact (mul_eq_zero.mp hma).resolve_left (nonZeroDivisors.ne_zero hm)
  have hinj : Function.Injective
      (algebraMap (Away 𝒜 s) (HomogeneousLocalization 𝒜 (nonZeroDivisors A))) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hs z
    obtain rfl := hzero ha hz
    exact mk_eq_zero_of_num _ (Subtype.ext rfl)
  have := (faithfulSMul_iff_algebraMap_injective (Away 𝒜 s) _).mpr hinj
  refine IsFractionRing.of_field _ _ fun z ↦ ?_
  -- write `a / b`, with `a` and `b` of degree `e`, as `(a bᵈ⁻¹ / sᵉ) / (bᵈ / sᵉ)`
  obtain ⟨⟨e, a, b, hb⟩, rfl⟩ := mk_surjective z
  have hdeg : e + (d - 1) • e = e • d := by
    rw [smul_eq_mul, smul_eq_mul]
    cases d with
    | zero => omega
    | succ d => simp only [Nat.add_sub_cancel]; ring
  have hnum : (a : A) * (b : A) ^ (d - 1) ∈ 𝒜 (e • d) :=
    hdeg ▸ SetLike.mul_mem_graded a.property (SetLike.pow_mem_graded _ b.property)
  have hden : (b : A) ^ d ∈ 𝒜 (e • d) := by
    rw [smul_eq_mul, mul_comm, ← smul_eq_mul]
    exact SetLike.pow_mem_graded _ b.property
  have hb0 : algebraMap (Away 𝒜 s) (HomogeneousLocalization 𝒜 (nonZeroDivisors A))
      (Away.mk 𝒜 hs e _ hden) ≠ 0 :=
    fun h ↦ nonZeroDivisors.ne_zero (pow_mem hb d) (hzero _ h)
  refine ⟨Away.mk 𝒜 hs e _ hnum, Away.mk 𝒜 hs e _ hden, ?_⟩
  rw [eq_div_iff hb0]
  apply val_injective
  rw [val_mul, val_mk, Away.val_algebraMap_mk, Away.val_algebraMap_mk, Localization.mk_mul,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]
  -- `bᵈ = b · bᵈ⁻¹` as `d > 0`
  conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
  ring

/-- A homogeneous element `a` of degree `n` of an `ℕ`-graded ring is `(a / sⁿ) · sⁿ` in its total
fraction ring, for a nonzerodivisor `s` of degree one; here `a / sⁿ` lies in the degree-zero
part. -/
theorem algebraMap_eq_algebraMap_mk_mul_pow (hs : s ∈ 𝒜 1) (hs0 : s ∈ nonZeroDivisors A)
    {n : ℕ} {a : A} (ha : a ∈ 𝒜 n) :
    algebraMap A (FractionRing A) a =
      algebraMap (HomogeneousLocalization 𝒜 (nonZeroDivisors A)) (FractionRing A)
        (mk ⟨n, ⟨a, ha⟩, ⟨s ^ n, by simpa using SetLike.pow_mem_graded n hs⟩, pow_mem hs0 n⟩) *
        algebraMap A (FractionRing A) s ^ n := by
  rw [HomogeneousLocalization.algebraMap_apply, val_mk, ← map_pow (algebraMap A _),
    ← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one]; ring⟩

/-- **The fraction field of a graded domain is generated by one element of degree one over the
degree-zero part**: for a nonzero `s` of degree one in an `ℕ`-graded domain `A`, every element of
`Frac A` is a rational function in `s` with coefficients in `A_{(0)}`. -/
theorem adjoin_algebraMap_eq_top [IsDomain A] (hs : s ∈ 𝒜 1) (hs0 : s ∈ nonZeroDivisors A) :
    IntermediateField.adjoin (HomogeneousLocalization 𝒜 (nonZeroDivisors A))
      {algebraMap A (FractionRing A) s} = ⊤ := by
  set L := IntermediateField.adjoin (HomogeneousLocalization 𝒜 (nonZeroDivisors A))
    {algebraMap A (FractionRing A) s}
  -- the image of `A` lies in `L`, one homogeneous component at a time
  have hA (r : A) : algebraMap A (FractionRing A) r ∈ L := by
    induction r using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | homogeneous a =>
      rw [algebraMap_eq_algebraMap_mk_mul_pow 𝒜 hs hs0 a.property]
      exact mul_mem (IntermediateField.algebraMap_mem _ _)
        (pow_mem (IntermediateField.subset_adjoin _ _ rfl) _)
    | add r r' hr hr' =>
      rw [map_add]
      exact add_mem hr hr'
  refine eq_top_iff.mpr fun z _ ↦ ?_
  obtain ⟨r, t, -, rfl⟩ := IsFractionRing.div_surjective A z
  exact div_mem (hA r) (hA t)

/-- **A homogeneous element of positive degree is transcendental over the degree-zero part**:
in the total fraction ring of an `ℕ`-graded ring `A`, a homogeneous nonzerodivisor `s` of positive
degree satisfies no nonzero polynomial with coefficients in `A_{(0)}`. -/
theorem transcendental_algebraMap {d : ℕ} (hs : s ∈ 𝒜 d) (hd : 0 < d)
    (hs0 : s ∈ nonZeroDivisors A) :
    Transcendental (HomogeneousLocalization 𝒜 (nonZeroDivisors A))
      (algebraMap A (FractionRing A) s) := by
  rintro ⟨p, hp0, hp⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hp
  set S := p.support
  set c := p.coeff
  -- a common homogeneous denominator `B` of the coefficients, of degree `e`
  set B : A := ∏ k ∈ S, (c k).den
  set e : ℕ := ∑ k ∈ S, (c k).deg
  set a : ℕ → A := fun k ↦ (c k).num * ∏ l ∈ S.erase k, (c l).den
  have hB : B ∈ nonZeroDivisors A := prod_mem fun k _ ↦ (c k).den_mem
  have ha_mem {k : ℕ} (hk : k ∈ S) : a k * s ^ k ∈ 𝒜 (e + k • d) := by
    have h := SetLike.mul_mem_graded (c k).num_mem_deg
      (SetLike.prod_mem_graded 𝒜 (fun l ↦ (c l).deg) (fun l ↦ (c l).den) (F := S.erase k)
        fun l _ ↦ (c l).den_mem_deg)
    have hdeg : (c k).deg + ∑ l ∈ S.erase k, (c l).deg = e :=
      Finset.add_sum_erase S (fun l ↦ (c l).deg) hk
    rw [hdeg] at h
    exact SetLike.mul_mem_graded h (SetLike.pow_mem_graded k hs)
  have hBc (k : ℕ) (hk : k ∈ S) : algebraMap A (FractionRing A) B *
      algebraMap (HomogeneousLocalization 𝒜 (nonZeroDivisors A)) (FractionRing A) (c k) =
        algebraMap A (FractionRing A) (a k) := by
    rw [HomogeneousLocalization.algebraMap_apply, eq_num_div_den,
      show B = (c k).den * ∏ l ∈ S.erase k, (c l).den from (Finset.mul_prod_erase S _ hk).symm,
      ← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, a]; ring⟩
  -- clearing denominators, `∑ₖ a k * sᵏ = 0` in `A`
  have hsum : ∑ k ∈ S, a k * s ^ k = 0 := by
    apply IsFractionRing.injective A (FractionRing A)
    rw [map_zero, map_sum, ← mul_zero (algebraMap A (FractionRing A) B), ← hp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [map_mul, map_pow, ← hBc k hk, mul_assoc]
  -- the terms have pairwise distinct degrees, as `d > 0`, so each vanishes
  obtain ⟨k₀, hk₀⟩ := Polynomial.nonempty_support_iff.mpr hp0
  have hterm : a k₀ * s ^ k₀ = 0 := by
    have h := congrArg (GradedRing.proj 𝒜 (e + k₀ • d)) hsum
    rw [map_sum, map_zero, Finset.sum_eq_single k₀] at h
    · rwa [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 (ha_mem hk₀)] at h
    · intro k hk hne
      rw [GradedRing.proj_apply,
        DirectSum.decompose_of_mem_ne 𝒜 (ha_mem hk) (by simpa [hd.ne'] using hne)]
    · exact fun h ↦ absurd hk₀ h
  have hc : algebraMap (HomogeneousLocalization 𝒜 (nonZeroDivisors A)) (FractionRing A)
      (c k₀) = 0 := by
    have h := hBc k₀ hk₀
    rw [(mul_right_mem_nonZeroDivisors_eq_zero_iff (pow_mem hs0 k₀)).mp hterm, map_zero] at h
    exact (IsLocalization.map_units (FractionRing A) ⟨B, hB⟩).mul_right_eq_zero.mp h
  rw [HomogeneousLocalization.algebraMap_apply] at hc
  exact Polynomial.mem_support_iff.mp hk₀ (val_injective _ (hc.trans val_zero.symm))

end NatGraded

end HomogeneousLocalization
