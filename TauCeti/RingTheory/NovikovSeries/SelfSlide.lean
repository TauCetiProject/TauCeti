/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SelfSlide.CyclicQuotient
public import TauCeti.RingTheory.NovikovSeries.Norm
import TauCeti.RingTheory.NovikovSeries.Grading

/-!
# Logarithmic norm elimination for self-slides

A self-slide is a handle slide from a critical point to a translate of itself by a deck
class `h`. On an acyclic component, invariance of the product `τ * ζ` across such an event
reduces to showing that a principal unit is `1`. This unit is the product of the chain-torsion
and zeta change factors, namely the post-to-pre ratio of `τ * ζ`. Cyclic covers detect its
logarithmic coefficients: in the cover associated to `(f.castZMod (d * k)).ker`, where
`f h = d > 0`, lifted slides whose lift-index differences are not divisible by `k` connect
distinct critical points. The elimination theorems take the resulting norm comparisons as
cutoff hypotheses.

For `k > 0`, this kernel retains the multiple `k • h`. For a principal unit `u`, agreement
of the norm with `1` below a cutoff strictly above `N (k • h)` kills the coefficient of
`log u` at `k • h`. When `f` is surjective, the norm's logarithmic coefficient is exactly
`d * k` times the original coefficient; elimination itself does not require surjectivity.

Assume `0 < N h`. Applying this for every `k ≥ 2`, together with vanishing of the
`h`-coefficient, eliminates a positive logarithmic series supported on the integer multiples
of `h`. Such a series starts in filtration `2 * N h`; the same bound holds for `u - 1`
when a principal unit `u` is supported on these multiples and has zero `h`-coefficient.
The norm cutoffs then imply `u = 1`. Each cover may use any cutoff strictly above `N (k • h)`.
The class need not be primitive, the ambient exponent group may have torsion, and the
commutative `ℚ`-algebra of coefficients may have zero divisors.

The ratio is a product `x * y` of a change factor `x` of the torsion, the self-slide series or its
inverse, and the change `y` of the zeta function. Principal units supported on the multiples of
`h` are closed under products and inverses, and their `h`-coefficients add, since the product of
two positive series supported there starts at `2 • h`. So the ratio has zero `h`-coefficient
exactly when the `h`-coefficients of `x` and `y` are opposite.

## Main results

* `TauCeti.NovikovSeries.support_subset_setOf_exists_two_le_and_eq_nsmul_of_mem_posIdeal`:
  removing the first coefficient of a positive cyclically supported series leaves only indices
  at least two.
* `TauCeti.NovikovSeries.mem_periodIdeal_two_mul_of_support_subset_zmultiples` and
  `TauCeti.NovikovSeries.sub_one_mem_periodIdeal_two_mul_of_support_subset_zmultiples`:
  the resulting filtration bounds for positive series and principal units.
* `TauCeti.NovikovSeries.coeff_mul_of_support_subset_zmultiples`,
  `TauCeti.NovikovSeries.support_coe_inv_subset` and
  `TauCeti.NovikovSeries.coeff_coe_inv_of_support_subset_zmultiples`: principal units supported
  on the multiples of `h` are closed under products and inverses, and their `h`-coefficients add.
* `TauCeti.NovikovSeries.coeff_log_algebraNorm_ker_castZMod`: the logarithmic coefficient
  formula for a surjective cyclic coordinate.
* `TauCeti.NovikovSeries.eq_zero_of_forall_algebraNorm_exp_sub_one_mem_periodFiltration`:
  elimination of a positive logarithmic series from its cyclic-cover norm cutoffs.
* `TauCeti.NovikovSeries.eq_one_of_forall_algebraNorm_sub_one_mem_periodFiltration`:
  a principal unit with vanishing `h`-coefficient and these norm cutoffs equals `1`.
* `TauCeti.NovikovSeries.mul_eq_one_of_forall_algebraNorm_mul_sub_one_mem_periodFiltration`:
  two principal units with opposite `h`-coefficients are inverse if their product satisfies these
  norm cutoffs. This is the form in which a zeta factor cancels a torsion factor.

## References

* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14
  (2002), §§3.4–3.5.
-/

public section

noncomputable section

namespace TauCeti.NovikovSeries

section Ring

variable {R H : Type*} [Ring R] [AddGroup H] {N : H →+ ℝ} {h : H}

/-- A positive series supported on the integer multiples of a positive-period class, with
zero coefficient at that class, is supported on its natural multiples of index at least two. -/
theorem support_subset_setOf_exists_two_le_and_eq_nsmul_of_mem_posIdeal
    (hpos : 0 < N h) {a : nonnegSubring R N} (ha : a ∈ posIdeal R N)
    (hsupp : (a : NovikovSeries R H N).support ⊆ (AddSubgroup.zmultiples h : Set H))
    (hfirst : (a : NovikovSeries R H N).coeff h = 0) :
    (a : NovikovSeries R H N).support ⊆ {g | ∃ k : ℕ, 2 ≤ k ∧ g = k • h} := by
  intro g hg
  obtain ⟨z, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (hsupp hg)
  have hgcoeff := mem_support.1 hg
  have hzpos : 0 < z := by
    by_contra hz
    apply hgcoeff
    apply mem_posIdeal.1 ha
    rw [map_zsmul, zsmul_eq_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (not_lt.1 hz)) hpos.le
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hzpos.le
  have hk : 2 ≤ k := by
    have hkpos : 0 < k := by exact_mod_cast hzpos
    have hkne : k ≠ 1 := by
      rintro rfl
      exact hgcoeff (by simpa using hfirst)
    omega
  exact ⟨k, hk, by simp⟩

/-- Removing the first coefficient of a positive series with cyclic support raises its
period-filtration bound to twice the positive generator period. -/
theorem mem_periodIdeal_two_mul_of_support_subset_zmultiples
    (hpos : 0 < N h) {a : nonnegSubring R N} (ha : a ∈ posIdeal R N)
    (hsupp : (a : NovikovSeries R H N).support ⊆ (AddSubgroup.zmultiples h : Set H))
    (hfirst : (a : NovikovSeries R H N).coeff h = 0) :
    a ∈ periodIdeal R N (2 * N h) := by
  apply mem_periodIdeal.2
  refine mem_periodFiltration.2 fun g hg => ?_
  by_contra hcoeff
  obtain ⟨k, hk, rfl⟩ :=
    support_subset_setOf_exists_two_le_and_eq_nsmul_of_mem_posIdeal
      hpos ha hsupp hfirst (mem_support.2 hcoeff)
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hperiod : N (k • h) = (k : ℝ) * N h := by simp
  nlinarith

/-- A principal unit with cyclic support and zero first coefficient differs from `1` only
in periods at least twice the positive generator period. -/
theorem sub_one_mem_periodIdeal_two_mul_of_support_subset_zmultiples
    (hpos : 0 < N h) {u : nonnegSubring R N} (hu : u - 1 ∈ posIdeal R N)
    (hsupp : (u : NovikovSeries R H N).support ⊆ (AddSubgroup.zmultiples h : Set H))
    (hfirst : (u : NovikovSeries R H N).coeff h = 0) :
    u - 1 ∈ periodIdeal R N (2 * N h) := by
  have hhne : h ≠ 0 := by rintro rfl; simp at hpos
  apply mem_periodIdeal_two_mul_of_support_subset_zmultiples hpos hu
  · intro g hg
    have hsub := support_sub_subset (u : NovikovSeries R H N) 1 hg
    rcases hsub with hgu | hg1
    · exact hsupp hgu
    · have hgzero : g = 0 := by
        by_contra hne
        exact (mem_support.1 hg1) (by rw [one_def, coeff_single_of_ne hne])
      simpa only [hgzero, SetLike.mem_coe] using (AddSubgroup.zmultiples h).zero_mem
  · rw [AddSubgroupClass.coe_sub, Subring.coe_one, coeff_sub, hfirst,
      one_def, coeff_single_of_ne hhne, sub_zero]

/-- A positive series supported on the integer multiples of a positive-period class `h` lies in
the period filtration at `N h`: its exponents are the positive multiples of `h`. -/
theorem mem_periodIdeal_of_support_subset_zmultiples
    (hpos : 0 < N h) {a : nonnegSubring R N} (ha : a ∈ posIdeal R N)
    (hsupp : (a : NovikovSeries R H N).support ⊆ (AddSubgroup.zmultiples h : Set H)) :
    a ∈ periodIdeal R N (N h) := by
  apply mem_periodIdeal.2
  refine mem_periodFiltration.2 fun g hg => ?_
  by_contra hcoeff
  obtain ⟨z, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (hsupp (mem_support.2 hcoeff))
  rw [map_zsmul, zsmul_eq_mul] at hg
  have hz : 0 < z := by
    by_contra hz
    apply hcoeff
    apply mem_posIdeal.1 ha
    rw [map_zsmul, zsmul_eq_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (not_lt.1 hz)) hpos.le
  have hz' : (1 : ℝ) ≤ z := by exact_mod_cast hz
  nlinarith

/-- Subtracting `1` from a series supported in an additive submonoid or subgroup `S` keeps it
supported in `S`. -/
theorem support_sub_one_subset {M : Type*} [SetLike M H] [AddSubmonoidClass M H] {S : M}
    {u : NovikovSeries R H N} (hsupp : u.support ⊆ S) : (u - 1).support ⊆ S :=
  (mem_supportedSubalgebra ℤ R N).1 (sub_mem ((mem_supportedSubalgebra ℤ R N).2 hsupp)
    (one_mem (supportedSubalgebra ℤ R N S)))

/-- For principal units supported on the integer multiples of a positive-period class `h`, the
coefficient of a product at `h` is the sum of the coefficients at `h`: the product of their
positive parts starts at `2 • h`. -/
theorem coeff_mul_of_support_subset_zmultiples (hpos : 0 < N h) {x y : nonnegSubring R N}
    (hx : x - 1 ∈ posIdeal R N) (hy : y - 1 ∈ posIdeal R N)
    (hxs : (x : NovikovSeries R H N).support ⊆ (AddSubgroup.zmultiples h : Set H))
    (hys : (y : NovikovSeries R H N).support ⊆ (AddSubgroup.zmultiples h : Set H)) :
    ((x * y : nonnegSubring R N) : NovikovSeries R H N).coeff h =
      (x : NovikovSeries R H N).coeff h + (y : NovikovSeries R H N).coeff h := by
  have hhne : h ≠ 0 := by rintro rfl; simp at hpos
  have hx' := mem_periodIdeal.1 (mem_periodIdeal_of_support_subset_zmultiples hpos hx (by
    simpa only [AddSubgroupClass.coe_sub, OneMemClass.coe_one] using
      support_sub_one_subset hxs))
  have hy' := mem_periodIdeal.1 (mem_periodIdeal_of_support_subset_zmultiples hpos hy (by
    simpa only [AddSubgroupClass.coe_sub, OneMemClass.coe_one] using
      support_sub_one_subset hys))
  simp only [AddSubgroupClass.coe_sub, OneMemClass.coe_one] at hx' hy'
  have hprod := mem_periodFiltration.1 (mul_mem_periodFiltration hx' hy') h (by linarith)
  have hone : (1 : NovikovSeries R H N).coeff h = 0 := by
    rw [one_def, coeff_single_of_ne hhne]
  have hxy : ((x : NovikovSeries R H N) * y) =
      ((x : NovikovSeries R H N) - 1) * ((y : NovikovSeries R H N) - 1) +
        ((x : NovikovSeries R H N) - 1) + ((y : NovikovSeries R H N) - 1) + 1 := by
    noncomm_ring
  rw [Subring.coe_mul, hxy, coeff_add, coeff_add, coeff_add, hprod, coeff_sub, coeff_sub, hone]
  abel

/-- The inverse of a principal unit supported in an additive submonoid or subgroup `S` is
supported in `S`: it is the geometric series of a positive series supported in `S`. -/
theorem support_coe_inv_subset {M : Type*} [SetLike M H] [AddSubmonoidClass M H] {S : M}
    {u : (nonnegSubring R N)ˣ} (hu : (u : nonnegSubring R N) - 1 ∈ posIdeal R N)
    (hsupp : ((u : nonnegSubring R N) : NovikovSeries R H N).support ⊆ S) :
    ((↑u⁻¹ : nonnegSubring R N) : NovikovSeries R H N).support ⊆ S := by
  have ha : 1 - (u : nonnegSubring R N) ∈ posIdeal R N := by
    simpa only [neg_sub] using neg_mem hu
  have hinv : (↑(unitsOneSub ha)⁻¹ : nonnegSubring R N) = ↑u⁻¹ :=
    Units.inv_eq_of_mul_eq_one_right (by rw [val_unitsOneSub, sub_sub_cancel, Units.mul_inv])
  have hmem : ((1 - (u : nonnegSubring R N) : nonnegSubring R N) : NovikovSeries R H N) ∈
      supportedSubalgebra ℤ R N S := by
    rw [AddSubgroupClass.coe_sub, OneMemClass.coe_one]
    exact sub_mem (one_mem _) ((mem_supportedSubalgebra ℤ R N).2 hsupp)
  rw [← hinv, coe_inv_unitsOneSub]
  exact (mem_supportedSubalgebra ℤ R N).1 (tsum_mem
    (s := supportedSubalgebra ℤ R N S)
    (by simpa only [coe_supportedSubalgebra] using isClosed_setOf_support_subset (S : Set H))
    fun n => pow_mem hmem n)

/-- For a principal unit supported on the integer multiples of a positive-period class `h`, the
coefficient of its inverse at `h` is the negative of its coefficient at `h`. -/
theorem coeff_coe_inv_of_support_subset_zmultiples (hpos : 0 < N h)
    {u : (nonnegSubring R N)ˣ} (hu : (u : nonnegSubring R N) - 1 ∈ posIdeal R N)
    (hsupp : ((u : nonnegSubring R N) : NovikovSeries R H N).support ⊆
      (AddSubgroup.zmultiples h : Set H)) :
    ((↑u⁻¹ : nonnegSubring R N) : NovikovSeries R H N).coeff h =
      -((u : nonnegSubring R N) : NovikovSeries R H N).coeff h := by
  have hhne : h ≠ 0 := by rintro rfl; simp at hpos
  have h := coeff_mul_of_support_subset_zmultiples hpos hu
    (Ideal.mem_principalUnitGroup.1 (inv_mem (Ideal.mem_principalUnitGroup.2 hu))) hsupp
    (support_coe_inv_subset hu hsupp)
  rw [Units.mul_inv, OneMemClass.coe_one, one_def, coeff_single_of_ne hhne] at h
  exact eq_neg_of_add_eq_zero_right h.symm

end Ring

variable {R H : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup H]
  {N : H →+ ℝ} {f : H →+ ℤ} {d : ℕ} [NeZero d] {h : H}

/-- For a principal unit over a commutative `ℚ`-algebra and a surjective integral coordinate,
the norm over its reduction kernel modulo a positive `n` multiplies each logarithmic
coefficient at a kernel exponent by the cover degree `n`. -/
theorem coeff_log_algebraNorm_ker_castZMod {n : ℕ} [NeZero n]
    (hf : Function.Surjective f) {u : nonnegSubring R N}
    (hu : u - 1 ∈ posIdeal R N) (x : (f.castZMod n).ker) :
    (NormedSpace.log (Algebra.norm
      (NovikovSeries R (f.castZMod n).ker (N.comp (f.castZMod n).ker.subtype))
      (u : NovikovSeries R H N))).coeff x =
        n • (NormedSpace.log (u : NovikovSeries R H N)).coeff x := by
  rw [coeff_log_algebraNorm _ hu, f.index_ker_castZMod _ hf]

/-- Over a commutative `ℚ`-algebra, let `f h = d > 0` and `0 < N h`. A positive series
supported on the integer multiples of `h` vanishes if its `h`-coefficient is zero and, for
every `k ≥ 2`, the norm of its exponential in `(f.castZMod (d * k)).ker` agrees with `1`
below some cutoff strictly above `N (k • h)`. -/
theorem eq_zero_of_forall_algebraNorm_exp_sub_one_mem_periodFiltration
    (hh : f h = d) (hpos : 0 < N h) {a : nonnegSubring R N} (ha : a ∈ posIdeal R N)
    (hsupp : (a : NovikovSeries R H N).support ⊆ (AddSubgroup.zmultiples h : Set H))
    (hfirst : (a : NovikovSeries R H N).coeff h = 0)
    (hcut : ∀ k : ℕ, 2 ≤ k → ∃ C > N (k • h),
      Algebra.norm (NovikovSeries R (f.castZMod (d * k)).ker
        (N.comp (f.castZMod (d * k)).ker.subtype))
        (NormedSpace.exp (a : NovikovSeries R H N)) - 1 ∈
          periodFiltration R (N.comp (f.castZMod (d * k)).ker.subtype) C) :
    a = 0 := by
  have hnil := isTopologicallyNilpotent_of_mem_posIdeal' ha
  have hu : NormedSpace.exp a - 1 ∈ posIdeal R N := hnil.exp_sub_one_mem ha
  apply Subtype.ext
  ext g
  rw [Subring.coe_zero, coeff_zero]
  by_contra hg
  obtain ⟨k, hk, rfl⟩ :=
    support_subset_setOf_exists_two_le_and_eq_nsmul_of_mem_posIdeal
      hpos ha hsupp hfirst (mem_support.2 hg)
  let : NeZero k := ⟨by omega⟩
  obtain ⟨C, hC, hcutC⟩ := hcut k hk
  have hz := coeff_log_eq_zero_of_algebraNorm_sub_one_mem_periodFiltration
    (f.castZMod (d * k)).ker hu
    ((f.nsmul_mem_ker_castZMod_iff hh (NeZero.ne d) k).2 (dvd_refl _))
    hC (by simpa only [coe_exp_nonnegSubring] using hcutC)
  exact hg (by simpa only [← coe_log_nonnegSubring, hnil.log_exp] using hz)

/-- Over a commutative `ℚ`-algebra, let `f h = d > 0` and `0 < N h`. A principal unit `u`
is `1` if `u` is supported on the integer multiples of `h`, its `h`-coefficient is zero,
and for every `k ≥ 2` its norm over `(f.castZMod (d * k)).ker` agrees with `1` below some
cutoff strictly above `N (k • h)`. -/
theorem eq_one_of_forall_algebraNorm_sub_one_mem_periodFiltration
    (hh : f h = d) (hpos : 0 < N h) {u : nonnegSubring R N}
    (hu : u - 1 ∈ posIdeal R N)
    (hsupp : (u : NovikovSeries R H N).support ⊆ (AddSubgroup.zmultiples h : Set H))
    (hfirst : (u : NovikovSeries R H N).coeff h = 0)
    (hcut : ∀ k : ℕ, 2 ≤ k → ∃ C > N (k • h),
      Algebra.norm (NovikovSeries R (f.castZMod (d * k)).ker
        (N.comp (f.castZMod (d * k)).ker.subtype)) (u : NovikovSeries R H N) - 1 ∈
          periodFiltration R (N.comp (f.castZMod (d * k)).ker.subtype) C) :
    u = 1 := by
  have hnil := isTopologicallyNilpotent_of_mem_posIdeal' hu
  have hcutfirst :=
    sub_one_mem_periodIdeal_two_mul_of_support_subset_zmultiples hpos hu hsupp hfirst
  have hlogfirst : (NormedSpace.log u : nonnegSubring R N).val.coeff h = 0 :=
    mem_periodFiltration.1 (mem_periodIdeal.1 (hnil.log_mem hcutfirst)) h (by linarith)
  have hlog := eq_zero_of_forall_algebraNorm_exp_sub_one_mem_periodFiltration hh hpos
    (hnil.log_mem hu) (by
      simpa only [coe_log_nonnegSubring] using
        support_log_subset (u : NovikovSeries R H N)
          (S := AddSubgroup.zmultiples h) hsupp)
    hlogfirst (by
      intro k hk
      obtain ⟨C, hC, hcutC⟩ := hcut k hk
      exact ⟨C, hC, by
        simpa only [← coe_exp_nonnegSubring, hnil.exp_log] using hcutC⟩)
  rw [← hnil.exp_log, hlog, NormedSpace.exp_zero]

/-- Over a commutative `ℚ`-algebra, let `f h = d > 0` and `0 < N h`. Two principal units `x`
and `y` supported on the integer multiples of `h`, with opposite coefficients at `h`, are inverse
to each other if, for every `k ≥ 2`, the norm of `x * y` over `(f.castZMod (d * k)).ker` agrees
with `1` below some cutoff strictly above `N (k • h)`. -/
theorem mul_eq_one_of_forall_algebraNorm_mul_sub_one_mem_periodFiltration
    (hh : f h = d) (hpos : 0 < N h) {x y : nonnegSubring R N}
    (hx : x - 1 ∈ posIdeal R N) (hy : y - 1 ∈ posIdeal R N)
    (hxs : (x : NovikovSeries R H N).support ⊆ (AddSubgroup.zmultiples h : Set H))
    (hys : (y : NovikovSeries R H N).support ⊆ (AddSubgroup.zmultiples h : Set H))
    (hfirst : (y : NovikovSeries R H N).coeff h = -(x : NovikovSeries R H N).coeff h)
    (hcut : ∀ k : ℕ, 2 ≤ k → ∃ C > N (k • h),
      Algebra.norm (NovikovSeries R (f.castZMod (d * k)).ker
        (N.comp (f.castZMod (d * k)).ker.subtype))
        ((x : NovikovSeries R H N) * y) - 1 ∈
          periodFiltration R (N.comp (f.castZMod (d * k)).ker.subtype) C) :
    x * y = 1 := by
  refine eq_one_of_forall_algebraNorm_sub_one_mem_periodFiltration hh hpos ?_ ?_ ?_
    (by simpa only [Subring.coe_mul] using hcut)
  · rw [show x * y - 1 = (x - 1) * y + (y - 1) by ring]
    exact add_mem ((posIdeal R N).mul_mem_right y hx) hy
  · rw [Subring.coe_mul]
    exact (mem_supportedSubalgebra ℤ R N).1 (mul_mem ((mem_supportedSubalgebra ℤ R N).2 hxs)
      ((mem_supportedSubalgebra ℤ R N).2 hys))
  · rw [coeff_mul_of_support_subset_zmultiples hpos hx hy hxs hys, hfirst, add_neg_cancel]

end TauCeti.NovikovSeries
