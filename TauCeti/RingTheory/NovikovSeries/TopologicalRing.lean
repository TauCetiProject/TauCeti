/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.NovikovSeries.Topology
public import Mathlib.Algebra.GradedMonoid
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import TauCeti.Topology.Algebra.Nonarchimedean.GeometricSeries
public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.Algebra.IsOpenUnits
public import TauCeti.RingTheory.Ideal.PrincipalUnitGroup
import TauCeti.RingTheory.NovikovSeries.Grading

/-!
# Novikov series form a topological ring, and geometric series

Let `H` be an additive monoid with a period homomorphism `N : H →+ ℝ`. The period filtration
`U_C` of `TauCeti.RingTheory.NovikovSeries.Topology` is compatible with the convolution product:
periods add under multiplication, so `U_C * U_D ⊆ U_(C + D)`
(`TauCeti.NovikovSeries.mul_mem_periodFiltration`). Since every Novikov series lies in some `U_C`,
multiplication is continuous for the period topology and the Novikov series form a
nonarchimedean topological ring. Iterating the estimate, a series supported in periods `≥ C` with
`C > 0` is topologically nilpotent; this is what makes geometric series `∑ aⁿ` of positive-period
series converge in the complete ring of Novikov series, and likewise exponential series when the
coefficients form a `ℚ`-algebra.

The same estimate makes products computable from finite truncations: below the cutoff `C`, the
product of two series with periods bounded below by `A` and `B` only involves their coefficients of
period `< C - B` and `< C - A`
(`TauCeti.NovikovSeries.mul_sub_mul_trunc_mem_periodFiltration`). Multiplying by a monomial
`r e^g` shifts the filtration by the period `N g` when multiplication by `r` and addition of
`g` are injective on the corresponding side.

The series supported in nonnegative periods form a subring, whose underlying set is the basic
neighbourhood `U_0`, and the series supported in strictly positive periods form an ideal of it. A
series `a` of the positive ideal lies in `U_C` for some `C > 0`, so it is topologically nilpotent,
and in the complete nonarchimedean Novikov ring the geometric series `∑ aⁿ` converges to a
two-sided inverse of `1 - a` in the nonnegative subring. For a monomial `e^g` with `N g > 0` this
is the expansion `(1 - e^g)⁻¹ = ∑ₖ e^(k • g)`. The direction of completion decides which
geometric series converges: for `N g < 0` the series `∑ₖ e^(k • g)` diverges over nontrivial
coefficients, yet `1 - e^g = -(1 - e^(-g)) e^g` is still a unit, with inverse
`-∑ₖ e^((k + 1) • -g)`. Such geometric series are the factors in the
product formula for dynamical zeta functions, and they appear in the torsion of circle-valued
Morse complexes. They also show that the completed ring has no augmentation: a ring homomorphism
to a nontrivial ring cannot send a monomial `e^g` of nonzero period to `1`, since it would send
the unit `1 - e^g` (or `1 - e^(-g)`) to `0`, although the group ring of finitely supported
series maps every monomial to `1`.

The nonnegative subring is closed, hence complete, and the traces of the subgroups `U_C` are
ideals of it, so it is linearly topologized. For an `S`-algebra of coefficients it is an
`S`-algebra. These are the hypotheses of Mathlib's continuous evaluation of power series
(`PowerSeries.aeval`) at its topologically nilpotent elements, such as those of the positive ideal.

The same geometric series make inversion continuous. If `a` is a unit and `b - a` has periods
large enough compared with those of `a⁻¹`, then `b = a (1 + a⁻¹ (b - a))` is a unit, the second
factor being `1` plus a series of strictly positive periods
(`TauCeti.NovikovSeries.exists_val_eq_and_inv_mem_periodFiltration`), and
`b⁻¹ - a⁻¹ = b⁻¹ (a - b) a⁻¹` has large periods as well. So the units form an open set and
`Ring.inverse` is continuous at every unit (`TauCeti.NovikovSeries.continuousAt_ringInverse`):
the units are an open subspace in the sense of Mathlib's `IsOpenUnits`. In particular a Novikov
ring that is a field is a topological field (`TauCeti.NovikovSeries.continuousInv₀_of_isField`).

## Main definitions

* `TauCeti.NovikovSeries.nonnegSubring`: the subring of series supported in periods `≥ 0`.
* `TauCeti.NovikovSeries.posIdeal`: the ideal of the nonnegative subring formed by the series
  supported in periods `> 0`.
* `TauCeti.NovikovSeries.unitsOneSub`: for `a` in the positive ideal, `1 - a` as a unit of the
  nonnegative subring, with inverse the geometric series `∑ aⁿ`.
* `TauCeti.NovikovSeries.unitsOneSubSingle`: for `N g > 0`, the unit `1 - r e^g` of the
  nonnegative subring, with inverse the geometric series `∑ₖ rᵏ e^(k • g)`.
* `TauCeti.NovikovSeries.periodIdeal`: the series of the nonnegative subring lying in `U_C`, a
  two-sided ideal of it.

## Main results

* `TauCeti.NovikovSeries.mul_mem_periodFiltration`: `U_C * U_D ⊆ U_(C + D)`.
* `TauCeti.NovikovSeries.mul_sub_mul_mem_periodFiltration` and
  `TauCeti.NovikovSeries.mul_sub_mul_trunc_mem_periodFiltration`: cutoff compatibility of the
  convolution.
* `TauCeti.NovikovSeries.single_mul_mem_periodFiltration_iff`: multiplication by a monomial with
  left-regular coefficient shifts the period filtration for left-cancellative exponents.
* `TauCeti.NovikovSeries.mul_single_mem_periodFiltration_iff`: the corresponding right shift
  for right-regular coefficients and right-cancellative exponents.
* `TauCeti.NovikovSeries.periodIdeal_eq_span_single`: for group exponents, a monomial with
  unit coefficient generates the period ideal at its nonnegative period.
* The instances `IsTopologicalRing` and `NonarchimedeanRing`: the period topology is a
  nonarchimedean ring topology.
* `TauCeti.NovikovSeries.pow_mem_periodFiltration` and
  `TauCeti.NovikovSeries.isTopologicallyNilpotent_of_mem_periodFiltration`: a series supported in
  periods `≥ C` has its `n`-th power supported in periods `≥ n • C`, so it is topologically
  nilpotent when `C > 0`.
* `TauCeti.NovikovSeries.isTopologicallyNilpotent_of_mem_posIdeal`: a series of the positive ideal
  is topologically nilpotent.
* `TauCeti.NovikovSeries.tsum_pow_mem_nonnegSubring` and
  `TauCeti.NovikovSeries.isUnit_one_sub_of_mem_posIdeal`: for `a` in the positive ideal, the
  geometric series `∑ aⁿ` lies in the nonnegative subring and `1 - a` is a unit there.
* `TauCeti.NovikovSeries.summable_single_nsmul_pow_iff`: the monomial geometric series
  `∑ₖ rᵏ e^(k • g)` converges exactly when `N g > 0` or `r` is nilpotent.
* `TauCeti.NovikovSeries.one_sub_single_mul_neg_tsum`,
  `TauCeti.NovikovSeries.neg_tsum_mul_one_sub_single`,
  `TauCeti.NovikovSeries.isUnit_one_sub_single_of_neg` and
  `TauCeti.NovikovSeries.ringInverse_one_sub_single_of_neg`: for `N g < 0` and a unit `u`, the
  series `1 - u e^g` is a unit, with inverse `-∑ₖ u⁻⁽ᵏ⁺¹⁾ e^((k + 1) • -g)`.
* `TauCeti.NovikovSeries.support_coe_sub_one_subset` and
  `TauCeti.NovikovSeries.support_coe_inv_subset`: subtracting `1` from a nonnegative series and
  inverting a principal unit preserve support in an additive submonoid or subgroup of the exponent
  monoid.
* `TauCeti.NovikovSeries.exists_val_eq_and_inv_mem_periodFiltration`: a perturbation of a unit by
  a series of large enough periods is a unit.
* `TauCeti.NovikovSeries.isOpen_setOf_isUnit` and `TauCeti.NovikovSeries.continuousAt_ringInverse`:
  the units form an open set and inversion is continuous at every unit; the instance
  `IsOpenUnits` packages both.
* `TauCeti.NovikovSeries.posIdeal_ne_top`: over nontrivial coefficients the positive ideal is
  proper, so its elements are not units of the nonnegative subring.
* `TauCeti.NovikovSeries.summable_single_nsmul_pow`,
  `TauCeti.NovikovSeries.one_sub_single_mul_tsum` and
  `TauCeti.NovikovSeries.tsum_mul_one_sub_single`: the monomial geometric series
  `∑ₖ rᵏ e^(k • g)` is summable for `N g > 0`, and its two inverse identities.
* `TauCeti.NovikovSeries.isUnit_one_sub_single` and `TauCeti.NovikovSeries.isUnit_one_add_single`:
  `1 - r e^g` and `1 + r e^g` are units for `N g > 0`.
* `TauCeti.NovikovSeries.ringInverse_one_sub_single`,
  `TauCeti.NovikovSeries.coeff_ringInverse_one_sub_single_nsmul` and
  `TauCeti.NovikovSeries.coeff_ringInverse_one_sub_single_of_notMem`: for `N g > 0`, the inverse
  of `1 - r e^g` is `∑ₖ rᵏ e^(k • g)`, with coefficient `rᵏ` at `k • g` and `0` off the
  multiples of `g`.
* `TauCeti.NovikovSeries.ringInverse_one_add_single`,
  `TauCeti.NovikovSeries.coeff_ringInverse_one_add_single_nsmul` and
  `TauCeti.NovikovSeries.coeff_ringInverse_one_add_single_of_notMem`: for `N g > 0`, the inverse
  of `1 + r e^g` is `∑ₖ (-r)ᵏ e^(k • g)`, with coefficient `(-r)ᵏ` at `k • g` and `0` off the
  multiples of `g`.
* `TauCeti.NovikovSeries.map_single_one_ne_one_of_pos` and
  `TauCeti.NovikovSeries.map_single_one_ne_one`: a ring homomorphism to a nontrivial ring does
  not send a monomial `e^g` of nonzero period to `1`.
* `TauCeti.NovikovSeries.unitsOneSubSingle_mem_principalUnitGroup_posIdeal` and
  `TauCeti.NovikovSeries.unitsOneSubSingle_mem_principalUnitGroup_periodIdeal`: `1 - r e^g` is a
  principal unit for the positive ideal and for the ideal of series above the period `N g`.
* `TauCeti.NovikovSeries.coe_zpow_unitsOneSubSingle_sub_one_mem_periodFiltration`: every integer
  power of `1 - r e^g` is congruent to `1` above the period `N g`.
* The instances `CompleteSpace`, `IsLinearTopology` and `Algebra` on the nonnegative subring.

## References

* M. Hutchings and Y.-J. Lee, *Circle-valued Morse theory and Reidemeister torsion*,
  Geom. Topol. 3 (1999), Section 2.
* A. Pajitnov, *Circle-valued Morse Theory*, de Gruyter 2006, Chapter 3.
-/

public section

noncomputable section

open Filter Topology

namespace TauCeti

namespace NovikovSeries

variable {R H : Type*}

section NonUnitalNonAssocRing

variable [AddZeroClass H] {N : H →+ ℝ} [NonUnitalNonAssocRing R] {A B C D : ℝ}
  {a a' b b' : NovikovSeries R H N}

/-- Periods add under multiplication: if the coefficients of `a` vanish below the period `C` and
those of `b` below `D`, then those of `a * b` vanish below `C + D`. -/
theorem mul_mem_periodFiltration (ha : a ∈ periodFiltration R N C)
    (hb : b ∈ periodFiltration R N D) : a * b ∈ periodFiltration R N (C + D) := by
  refine mem_periodFiltration.2 fun h hh => ?_
  by_contra hab
  obtain ⟨u, v, rfl, hu, hv⟩ := exists_add_eq_of_coeff_mul_ne_zero hab
  have hu' : C ≤ N u := not_lt.1 fun hu' => hu (mem_periodFiltration.1 ha u hu')
  have hv' : D ≤ N v := not_lt.1 fun hv' => hv (mem_periodFiltration.1 hb v hv')
  rw [map_add] at hh
  linarith

/-- Products are determined modulo `U_C` by approximations of their factors: if `a ∈ U_A` and
`b' ∈ U_B`, and `a'` and `b'` agree with `a` and `b` modulo `U_(C - B)` and `U_(C - A)`, then
`a * b` and `a' * b'` agree modulo `U_C`. -/
theorem mul_sub_mul_mem_periodFiltration (ha : a ∈ periodFiltration R N A)
    (hb' : b' ∈ periodFiltration R N B) (haa' : a - a' ∈ periodFiltration R N (C - B))
    (hbb' : b - b' ∈ periodFiltration R N (C - A)) :
    a * b - a' * b' ∈ periodFiltration R N C := by
  have h₁ := mul_mem_periodFiltration ha hbb'
  have h₂ := mul_mem_periodFiltration haa' hb'
  rw [add_sub_cancel] at h₁
  rw [sub_add_cancel] at h₂
  have hab : a * b - a' * b' = a * (b - b') + (a - a') * b' := by
    rw [mul_sub, sub_mul]
    abel
  rw [hab]
  exact add_mem h₁ h₂

/-- Cutoff compatibility of the convolution: if the coefficients of `a` vanish below `A` and those
of `b` below `B`, then below the cutoff `C` the product `a * b` agrees with the product of the
truncations of `a` below `C - B` and of `b` below `C - A`. -/
theorem mul_sub_mul_trunc_mem_periodFiltration (ha : a ∈ periodFiltration R N A)
    (hb : b ∈ periodFiltration R N B) (C : ℝ) :
    a * b - ofFinsupp (trunc (C - B) a) * ofFinsupp (trunc (C - A) b) ∈
      periodFiltration R N C :=
  mul_sub_mul_mem_periodFiltration ha (ofFinsupp_trunc_mem_periodFiltration _ hb)
    (sub_ofFinsupp_trunc_mem_periodFiltration _ a) (sub_ofFinsupp_trunc_mem_periodFiltration _ b)

/-- Multiplication of Novikov series is continuous for the period topology. -/
instance : IsTopologicalRing (NovikovSeries R H N) := by
  refine .of_addGroup_of_nhds_zero ?_ (fun x => ?_) fun x => ?_
  · refine (hasBasis_nhds_zero.prod_self.tendsto_iff hasBasis_nhds_zero).2 fun C _ =>
      ⟨C / 2, trivial, ?_⟩
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    simpa only [Function.uncurry_apply_pair, SetLike.mem_coe, add_halves] using
      mul_mem_periodFiltration ha hb
  · obtain ⟨D, hx⟩ := exists_mem_periodFiltration x
    exact (hasBasis_nhds_zero.tendsto_iff hasBasis_nhds_zero).2 fun C _ =>
      ⟨C - D, trivial, fun a ha => by
        simpa only [SetLike.mem_coe, add_sub_cancel] using mul_mem_periodFiltration hx ha⟩
  · obtain ⟨D, hx⟩ := exists_mem_periodFiltration x
    exact (hasBasis_nhds_zero.tendsto_iff hasBasis_nhds_zero).2 fun C _ =>
      ⟨C - D, trivial, fun a ha => by
        simpa only [SetLike.mem_coe, sub_add_cancel] using mul_mem_periodFiltration ha hx⟩

end NonUnitalNonAssocRing

section Ring

variable [AddMonoid H] {N : H →+ ℝ} [Ring R] {C : ℝ} {a : NovikovSeries R H N}

/-- The coefficientwise inclusion of the group ring has dense image in its Novikov completion. -/
theorem denseRange_ofAddMonoidAlgebra :
    DenseRange (ofAddMonoidAlgebra : AddMonoidAlgebra R H → NovikovSeries R H N) := by
  apply DenseRange.of_comp (g := AddMonoidAlgebra.ofCoeff)
  have h : (ofAddMonoidAlgebra : AddMonoidAlgebra R H → NovikovSeries R H N) ∘
      AddMonoidAlgebra.ofCoeff = ofFinsupp := by
    funext f
    ext h
    simp only [Function.comp_apply, coeff_ofAddMonoidAlgebra, coeff_ofFinsupp]
  rw [h]
  exact denseRange_ofFinsupp

/-- The period topology is a nonarchimedean ring topology. -/
instance : NonarchimedeanRing (NovikovSeries R H N) where
  is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean

/-- The unit series `1 = e^0` lies in `U_0`. -/
theorem one_mem_periodFiltration_zero : (1 : NovikovSeries R H N) ∈ periodFiltration R N 0 := by
  simpa only [single_zero_one, map_zero] using
    single_mem_periodFiltration (R := R) (N := N) (0 : H) 1

/-- The period filtration is multiplicatively graded by real lower bounds. -/
instance : SetLike.GradedMonoid (periodFiltration R N) where
  one_mem := one_mem_periodFiltration_zero
  mul_mem _ _ _ _ := mul_mem_periodFiltration

/-- If the coefficients of `a` vanish below the period `C`, then those of `a ^ n` vanish below
`n • C`. -/
theorem pow_mem_periodFiltration (ha : a ∈ periodFiltration R N C) (n : ℕ) :
    a ^ n ∈ periodFiltration R N (n • C) := by
  induction n with
  | zero => simpa using one_mem_periodFiltration_zero
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact mul_mem_periodFiltration ih ha

/-- A Novikov series whose coefficients vanish below some positive period is topologically
nilpotent: its powers tend to `0` in the period topology. -/
theorem isTopologicallyNilpotent_of_mem_periodFiltration (hC : 0 < C)
    (ha : a ∈ periodFiltration R N C) : IsTopologicallyNilpotent a := by
  refine hasBasis_nhds_zero.tendsto_right_iff.2 fun D _ => ?_
  obtain ⟨n, hn⟩ := Archimedean.arch D hC
  filter_upwards [eventually_ge_atTop n] with m hm
  exact antitone_periodFiltration (hn.trans (nsmul_le_nsmul_left hC.le hm))
    (pow_mem_periodFiltration ha m)

/-- A monomial `r e^g` of positive period `N g` is topologically nilpotent. -/
theorem isTopologicallyNilpotent_single {g : H} (hg : 0 < N g) (r : R) :
    IsTopologicallyNilpotent (single g r : NovikovSeries R H N) :=
  isTopologicallyNilpotent_of_mem_periodFiltration hg (single_mem_periodFiltration g r)

/-- The monomial geometric series `∑ₖ rᵏ e^(k • g)` is summable for `N g > 0`. -/
theorem summable_single_nsmul_pow {g : H} (hg : 0 < N g) (r : R) :
    Summable fun k : ℕ => (single (k • g) (r ^ k) : NovikovSeries R H N) := by
  simpa only [single_pow] using (isTopologicallyNilpotent_single hg r).summable_pow

/-- **Geometric series of a monomial**, left inverse identity: for `N g > 0`,
`(1 - r e^g) * ∑ₖ rᵏ e^(k • g) = 1`. -/
theorem one_sub_single_mul_tsum {g : H} (hg : 0 < N g) (r : R) :
    (1 - single g r) * ∑' k : ℕ, (single (k • g) (r ^ k) : NovikovSeries R H N) = 1 := by
  simpa using (isTopologicallyNilpotent_single hg r).summable_pow.one_sub_mul_tsum_pow

/-- **Geometric series of a monomial**, right inverse identity: for `N g > 0`,
`(∑ₖ rᵏ e^(k • g)) * (1 - r e^g) = 1`. -/
theorem tsum_mul_one_sub_single {g : H} (hg : 0 < N g) (r : R) :
    (∑' k : ℕ, (single (k • g) (r ^ k) : NovikovSeries R H N)) * (1 - single g r) = 1 := by
  simpa using (isTopologicallyNilpotent_single hg r).summable_pow.tsum_pow_mul_one_sub

/-- **The monomial geometric series converges only towards positive periods.** The series
`∑ₖ rᵏ e^(k • g)` is summable exactly when `N g > 0` or `r` is nilpotent. If `N g ≤ 0`, every
term with `rᵏ ≠ 0` has period `k N g ≤ 0`, so it lies outside the neighbourhood `U_1` of `0`, and
the terms do not tend to `0`. So the completion in the direction of positive periods decides which
of the two geometric series `∑ₖ e^(k • g)` and `∑ₖ e^(k • -g)` converges. -/
theorem summable_single_nsmul_pow_iff {g : H} {r : R} :
    (Summable fun k : ℕ => (single (k • g) (r ^ k) : NovikovSeries R H N)) ↔
      0 < N g ∨ IsNilpotent r := by
  refine ⟨fun hs => ?_, fun h => h.elim (summable_single_nsmul_pow · r) fun ⟨m, hm⟩ => ?_⟩
  · refine or_iff_not_imp_left.2 fun hg => ?_
    -- some term lies in `U_1`, which forces its coefficient `rᵏ` to vanish
    obtain ⟨k, hk⟩ :=
      (hs.tendsto_atTop_zero.eventually_mem (periodFiltration_mem_nhds_zero 1)).exists
    rw [SetLike.mem_coe, single_mem_periodFiltration_iff, map_nsmul, nsmul_eq_mul] at hk
    exact ⟨k, hk.resolve_right fun h =>
      (h.trans (mul_nonpos_of_nonneg_of_nonpos k.cast_nonneg (not_lt.1 hg))).not_gt one_pos⟩
  · refine summable_of_ne_finset_zero (s := Finset.range m) fun k hk => ?_
    rw [Finset.mem_range, not_lt] at hk
    rw [pow_eq_zero_of_le hk hm, single_zero]

variable (R N) in
/-- The subring of Novikov series supported in nonnegative periods. Its underlying additive
subgroup is the basic neighbourhood `U_0` of the period topology. -/
def nonnegSubring : Subring (NovikovSeries R H N) where
  toAddSubgroup := periodFiltration R N 0
  one_mem' := one_mem_periodFiltration_zero
  mul_mem' ha hb := by simpa using mul_mem_periodFiltration ha hb

@[simp]
theorem mem_nonnegSubring {a : NovikovSeries R H N} :
    a ∈ nonnegSubring R N ↔ ∀ h, N h < 0 → a.coeff h = 0 :=
  mem_periodFiltration

variable (R N) in
/-- The underlying additive subgroup of the nonnegative subring is `U_0`. -/
theorem toAddSubgroup_nonnegSubring :
    (nonnegSubring R N).toAddSubgroup = periodFiltration R N 0 :=
  (rfl)

/-- The nonnegative subring is open, hence also closed, in the period topology. -/
theorem isOpen_nonnegSubring : IsOpen (nonnegSubring R N : Set (NovikovSeries R H N)) :=
  isOpen_periodFiltration 0

theorem isClosed_nonnegSubring : IsClosed (nonnegSubring R N : Set (NovikovSeries R H N)) :=
  isClosed_periodFiltration 0

/-- The monomial `r e^g` lies in the nonnegative subring when `N g ≥ 0`. -/
theorem single_mem_nonnegSubring {g : H} (hg : 0 ≤ N g) (r : R) :
    single g r ∈ nonnegSubring R N :=
  antitone_periodFiltration hg (single_mem_periodFiltration g r)

variable (R N) in
/-- The ideal of the nonnegative subring formed by the series supported in strictly positive
periods. Its elements are the series lying in `U_C` for some `C > 0`
(`TauCeti.NovikovSeries.exists_pos_mem_periodFiltration_iff`). -/
def posIdeal : Ideal (nonnegSubring R N) where
  carrier := {a | ∀ h, N h ≤ 0 → (a : NovikovSeries R H N).coeff h = 0}
  add_mem' ha hb h hh := by simp [ha h hh, hb h hh]
  zero_mem' _ _ := rfl
  smul_mem' c a ha := by
    obtain ⟨C, hC, haC⟩ := exists_pos_mem_periodFiltration_iff.2 ha
    exact exists_pos_mem_periodFiltration_iff.1
      ⟨0 + C, by rwa [zero_add], mul_mem_periodFiltration c.property haC⟩

@[simp]
theorem mem_posIdeal {a : nonnegSubring R N} :
    a ∈ posIdeal R N ↔ ∀ h, N h ≤ 0 → (a : NovikovSeries R H N).coeff h = 0 :=
  Iff.rfl

/-- The positive ideal is two-sided, also for noncommutative coefficients. -/
instance : (posIdeal R N).IsTwoSided where
  mul_mem_of_left b ha := by
    obtain ⟨C, hC, haC⟩ := exists_pos_mem_periodFiltration_iff.2 ha
    exact exists_pos_mem_periodFiltration_iff.1
      ⟨C + 0, by rwa [add_zero], mul_mem_periodFiltration haC b.property⟩

/-- A series of the positive ideal is topologically nilpotent. -/
theorem isTopologicallyNilpotent_of_mem_posIdeal {a : nonnegSubring R N} (ha : a ∈ posIdeal R N) :
    IsTopologicallyNilpotent (a : NovikovSeries R H N) := by
  obtain ⟨C, hC, haC⟩ := exists_pos_mem_periodFiltration_iff.2 ha
  exact isTopologicallyNilpotent_of_mem_periodFiltration hC haC

/-- For `a` in the nonnegative subring, the geometric series `∑ aⁿ` lies in the nonnegative
subring. -/
theorem tsum_pow_mem_nonnegSubring (a : nonnegSubring R N) :
    ∑' n : ℕ, (a : NovikovSeries R H N) ^ n ∈ nonnegSubring R N :=
  tsum_mem isClosed_nonnegSubring fun n => Subring.pow_mem _ a.property n

/-- For `a` in the positive ideal, `1 - a` as a unit of the nonnegative subring. Its inverse is
the geometric series `∑ aⁿ` (`TauCeti.NovikovSeries.coe_inv_unitsOneSub`). -/
def unitsOneSub {a : nonnegSubring R N} (ha : a ∈ posIdeal R N) : (nonnegSubring R N)ˣ where
  val := 1 - a
  inv := ⟨∑' n : ℕ, (a : NovikovSeries R H N) ^ n, tsum_pow_mem_nonnegSubring a⟩
  val_inv := Subtype.ext <| by
    simpa using (isTopologicallyNilpotent_of_mem_posIdeal ha).summable_pow.one_sub_mul_tsum_pow
  inv_val := Subtype.ext <| by
    simpa using (isTopologicallyNilpotent_of_mem_posIdeal ha).summable_pow.tsum_pow_mul_one_sub

@[simp]
theorem val_unitsOneSub {a : nonnegSubring R N} (ha : a ∈ posIdeal R N) :
    (unitsOneSub ha : nonnegSubring R N) = 1 - a :=
  (rfl)

@[simp]
theorem coe_inv_unitsOneSub {a : nonnegSubring R N} (ha : a ∈ posIdeal R N) :
    ((↑(unitsOneSub ha)⁻¹ : nonnegSubring R N) : NovikovSeries R H N) =
      ∑' n : ℕ, (a : NovikovSeries R H N) ^ n :=
  (rfl)

/-- For `a` in the positive ideal, `1 - a` is a unit of the nonnegative subring. -/
theorem isUnit_one_sub_of_mem_posIdeal {a : nonnegSubring R N} (ha : a ∈ posIdeal R N) :
    IsUnit (1 - a) :=
  (unitsOneSub ha).isUnit

/-- Subtracting `1` from a nonnegative series supported in an additive submonoid or subgroup `S`
keeps it supported in `S`. -/
theorem support_coe_sub_one_subset {M : Type*} [SetLike M H] [AddSubmonoidClass M H] {S : M}
    {u : nonnegSubring R N} (hsupp : (u : NovikovSeries R H N).support ⊆ S) :
    ((u - 1 : nonnegSubring R N) : NovikovSeries R H N).support ⊆ S := by
  simpa only [AddSubgroupClass.coe_sub, OneMemClass.coe_one] using support_sub_one_subset hsupp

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

/-- A monomial of positive period lies in the positive ideal. -/
theorem single_mem_posIdeal {g : H} (hg : 0 < N g) (r : R) :
    (⟨single g r, single_mem_nonnegSubring hg.le r⟩ : nonnegSubring R N) ∈ posIdeal R N :=
  mem_posIdeal.2 fun h hh => coeff_single_of_ne (fun hgh => by subst hgh; linarith) r

/-- Over nontrivial coefficients the positive ideal is proper, since `1` has the coefficient
`1 ≠ 0` at the exponent `0`. In particular its elements, such as the monomials of positive
period, are not units of the nonnegative subring. -/
theorem posIdeal_ne_top [Nontrivial R] : posIdeal R N ≠ ⊤ := fun h => by
  have h1 := mem_posIdeal.1 (h ▸ Submodule.mem_top : (1 : nonnegSubring R N) ∈ posIdeal R N) 0
    (by simp)
  rw [OneMemClass.coe_one, one_def, coeff_single_same] at h1
  exact one_ne_zero h1

/-- For `N g > 0`, the factor `1 - r e^g` as a unit of the nonnegative subring. Its inverse is the
geometric series `∑ₖ rᵏ e^(k • g)` (`TauCeti.NovikovSeries.coe_inv_unitsOneSubSingle`). -/
def unitsOneSubSingle {g : H} (hg : 0 < N g) (r : R) : (nonnegSubring R N)ˣ :=
  unitsOneSub (single_mem_posIdeal hg r)

/-- The unit `1 - r e^g` is `1 - a` for the monomial `a = r e^g` of the nonnegative subring. -/
theorem val_unitsOneSubSingle {g : H} (hg : 0 < N g) (r : R) :
    (unitsOneSubSingle hg r : nonnegSubring R N) =
      1 - ⟨single g r, single_mem_nonnegSubring hg.le r⟩ :=
  val_unitsOneSub _

@[simp]
theorem coe_unitsOneSubSingle {g : H} (hg : 0 < N g) (r : R) :
    ((unitsOneSubSingle hg r : nonnegSubring R N) : NovikovSeries R H N) = 1 - single g r := by
  simp [val_unitsOneSubSingle]

@[simp]
theorem coe_inv_unitsOneSubSingle {g : H} (hg : 0 < N g) (r : R) :
    ((↑(unitsOneSubSingle hg r)⁻¹ : nonnegSubring R N) : NovikovSeries R H N) =
      ∑' k : ℕ, single (k • g) (r ^ k) := by
  simp [unitsOneSubSingle]

/-- The unit `1 - r e^g` is a principal unit for the positive ideal. -/
theorem unitsOneSubSingle_mem_principalUnitGroup_posIdeal {g : H} (hg : 0 < N g) (r : R) :
    unitsOneSubSingle hg r ∈ (posIdeal R N).principalUnitGroup := by
  rw [Ideal.mem_principalUnitGroup, val_unitsOneSubSingle, sub_sub_cancel_left]
  exact neg_mem (single_mem_posIdeal hg r)

/-- For `N g > 0`, the series `1 - r e^g` is a unit of the ring of Novikov series. -/
theorem isUnit_one_sub_single {g : H} (hg : 0 < N g) (r : R) :
    IsUnit (1 - single g r : NovikovSeries R H N) := by
  simpa using (unitsOneSubSingle hg r).isUnit.map (nonnegSubring R N).subtype

/-- `1 + r e^g` is a unit for `N g > 0`. -/
theorem isUnit_one_add_single {g : H} (hg : 0 < N g) (r : R) :
    IsUnit (1 + single g r : NovikovSeries R H N) := by
  simpa [single_neg, sub_neg_eq_add] using isUnit_one_sub_single hg (-r)

/-- **The inverse of `1 - r e^g`** is the geometric series `∑ₖ rᵏ e^(k • g)`, for `N g > 0`. -/
theorem ringInverse_one_sub_single {g : H} (hg : 0 < N g) (r : R) :
    Ring.inverse (1 - single g r : NovikovSeries R H N) =
      ∑' k : ℕ, single (k • g) (r ^ k) := by
  simpa using (Ring.inverse_mul_eq_iff_eq_mul _ 1 _ (isUnit_one_sub_single hg r)).2
    (one_sub_single_mul_tsum hg r).symm

/-- The coefficient of `(1 - r e^g)⁻¹` at `k • g` is `rᵏ`. -/
theorem coeff_ringInverse_one_sub_single_nsmul {g : H} (hg : 0 < N g) (r : R) (k : ℕ) :
    (Ring.inverse (1 - single g r : NovikovSeries R H N)).coeff (k • g) = r ^ k := by
  rw [ringInverse_one_sub_single hg]
  exact coeff_of_hasSum_single (N.nsmul_left_injective_of_map_ne_zero hg.ne')
    (summable_single_nsmul_pow hg r).hasSum k

/-- The inverse of `1 - r e^g` vanishes at every exponent that is not a multiple of `g`. -/
theorem coeff_ringInverse_one_sub_single_of_notMem {g : H} (hg : 0 < N g) (r : R) {h : H}
    (hh : h ∉ Set.range fun k : ℕ => k • g) :
    (Ring.inverse (1 - single g r : NovikovSeries R H N)).coeff h = 0 := by
  rw [ringInverse_one_sub_single hg]
  exact coeff_tsum_eq_zero fun k => coeff_single_of_ne (fun e => hh ⟨k, e.symm⟩) _

/-- **The inverse of `1 + r e^g`** is the geometric series `∑ₖ (-r)ᵏ e^(k • g)`, for `N g > 0`. -/
theorem ringInverse_one_add_single {g : H} (hg : 0 < N g) (r : R) :
    Ring.inverse (1 + single g r : NovikovSeries R H N) =
      ∑' k : ℕ, single (k • g) ((-r) ^ k) := by
  simpa [single_neg, sub_neg_eq_add] using ringInverse_one_sub_single hg (-r)

/-- The coefficient of `(1 + r e^g)⁻¹` at `k • g` is `(-r)ᵏ`: the expansion
`(1 + r e^g)⁻¹ = 1 - r e^g + r² e^(2g) - ⋯`. -/
theorem coeff_ringInverse_one_add_single_nsmul {g : H} (hg : 0 < N g) (r : R) (k : ℕ) :
    (Ring.inverse (1 + single g r : NovikovSeries R H N)).coeff (k • g) = (-r) ^ k := by
  simpa [single_neg, sub_neg_eq_add] using coeff_ringInverse_one_sub_single_nsmul hg (-r) k

/-- The inverse of `1 + r e^g` vanishes at every exponent that is not a multiple of `g`. -/
theorem coeff_ringInverse_one_add_single_of_notMem {g : H} (hg : 0 < N g) (r : R) {h : H}
    (hh : h ∉ Set.range fun k : ℕ => k • g) :
    (Ring.inverse (1 + single g r : NovikovSeries R H N)).coeff h = 0 := by
  simpa [single_neg, sub_neg_eq_add] using coeff_ringInverse_one_sub_single_of_notMem hg (-r) hh

/-- A ring homomorphism out of the Novikov series to a nontrivial ring does not send a
monomial `e^g` of positive period to `1`: it would send the unit `1 - e^g` to `0`. -/
theorem map_single_one_ne_one_of_pos {F A : Type*} [Ring A] [Nontrivial A]
    [FunLike F (NovikovSeries R H N) A] [RingHomClass F (NovikovSeries R H N) A] (φ : F) {g : H}
    (hg : 0 < N g) : φ (single g 1) ≠ 1 := by
  intro h
  have hu := (isUnit_one_sub_single hg (1 : R)).map φ
  rw [map_sub, map_one, h, sub_self] at hu
  exact not_isUnit_zero hu

/-! ### The nonnegative subring as a complete linearly topologized algebra -/

/-- The nonnegative subring is complete, being closed in the complete ring of Novikov series. -/
instance : CompleteSpace (nonnegSubring R N) :=
  isClosed_nonnegSubring.completeSpace_coe

/-- In the nonnegative subring, the traces of the subgroups `U_C` form a basis of neighbourhoods
of `0`. -/
theorem hasBasis_nhds_zero_nonnegSubring :
    (𝓝 (0 : nonnegSubring R N)).HasBasis (fun _ : ℝ => True)
      fun C => {a | (a : NovikovSeries R H N) ∈ periodFiltration R N C} := by
  rw [nhds_subtype]
  exact hasBasis_nhds_zero.comap _

variable (R N) in
/-- The ideal of the nonnegative subring formed by the series in `U_C`: multiplying by a series of
nonnegative periods does not lower periods. These ideals form a basis of neighbourhoods of `0`
(`TauCeti.NovikovSeries.hasBasis_nhds_zero_nonnegSubring`). -/
def periodIdeal (C : ℝ) : Ideal (nonnegSubring R N) where
  carrier := {a | (a : NovikovSeries R H N) ∈ periodFiltration R N C}
  add_mem' := fun ha hb => add_mem ha hb
  zero_mem' := zero_mem (periodFiltration R N C)
  smul_mem' := fun c a ha => by
    simpa using
      mul_mem_periodFiltration (mem_periodFiltration.2 (mem_nonnegSubring.1 c.property)) ha

@[simp]
theorem mem_periodIdeal {a : nonnegSubring R N} :
    a ∈ periodIdeal R N C ↔ (a : NovikovSeries R H N) ∈ periodFiltration R N C :=
  Iff.rfl

/-- The period quotient is a ring even for noncommutative coefficients and exponents. -/
instance : (periodIdeal R N C).IsTwoSided where
  mul_mem_of_left b ha := by
    rw [mem_periodIdeal, Subring.coe_mul]
    simpa only [add_zero] using mul_mem_periodFiltration (mem_periodIdeal.mp ha)
      (mem_periodFiltration.mpr (mem_nonnegSubring.mp b.property))

/-- The unit `1 - r e^g` is a principal unit for the ideal `periodIdeal R N (N g)`. -/
theorem unitsOneSubSingle_mem_principalUnitGroup_periodIdeal {g : H} (hg : 0 < N g) (r : R) :
    unitsOneSubSingle hg r ∈ (periodIdeal R N (N g)).principalUnitGroup := by
  simpa using neg_mem (single_mem_periodFiltration (R := R) (N := N) g r)

/-- Every integer power of `1 - r e^g` is congruent to `1` above the period `N g`. -/
theorem coe_zpow_unitsOneSubSingle_sub_one_mem_periodFiltration {g : H} (hg : 0 < N g) (r : R)
    (m : ℤ) :
    ((↑(unitsOneSubSingle hg r ^ m) : nonnegSubring R N) : NovikovSeries R H N) - 1 ∈
      periodFiltration R N (N g) := by
  simpa using Ideal.mem_principalUnitGroup.1
    (zpow_mem (unitsOneSubSingle_mem_principalUnitGroup_periodIdeal hg r) m)

/-- The nonnegative subring is linearly topologized: the ideals `periodIdeal R N C` form a basis
of neighbourhoods of `0`. This is what makes power series evaluable at its topologically nilpotent
elements (`PowerSeries.aeval`). -/
instance : IsLinearTopology (nonnegSubring R N) (nonnegSubring R N) :=
  .mk_of_hasBasis' (nonnegSubring R N) (S := Ideal (nonnegSubring R N)) (s := periodIdeal R N)
    hasBasis_nhds_zero_nonnegSubring fun I r _ => I.smul_mem r

/-- A series of the positive ideal is topologically nilpotent in the nonnegative subring. -/
theorem isTopologicallyNilpotent_of_mem_posIdeal' {a : nonnegSubring R N}
    (ha : a ∈ posIdeal R N) : IsTopologicallyNilpotent a := by
  unfold IsTopologicallyNilpotent
  rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
  simp only [Function.comp_def, SubmonoidClass.coe_pow, ZeroMemClass.coe_zero]
  exact isTopologicallyNilpotent_of_mem_posIdeal ha

section Algebra

variable {S : Type*} [CommSemiring S] [Algebra S R]

/-- For an `S`-algebra `R`, the nonnegative subring is an `S`-algebra, with coefficientwise
scalar multiplication. -/
instance : Algebra S (nonnegSubring R N) where
  smul s a := ⟨s • (a : NovikovSeries R H N), mem_nonnegSubring.2 fun h hh => by
    rw [coeff_smul, mem_nonnegSubring.1 a.property h hh, smul_zero]⟩
  algebraMap := (algebraMap S (NovikovSeries R H N)).codRestrict (nonnegSubring R N) fun s => by
    rw [algebraMap_apply]
    exact single_mem_nonnegSubring (map_zero N).ge _
  commutes' s a := Subtype.ext (Algebra.commutes s (a : NovikovSeries R H N))
  smul_def' s a := Subtype.ext (Algebra.smul_def s (a : NovikovSeries R H N))

@[simp, norm_cast]
theorem coe_smul_nonnegSubring (s : S) (a : nonnegSubring R N) :
    ((s • a : nonnegSubring R N) : NovikovSeries R H N) = s • (a : NovikovSeries R H N) :=
  (rfl)

@[simp, norm_cast]
theorem coe_algebraMap_nonnegSubring (s : S) :
    ((algebraMap S (nonnegSubring R N) s : nonnegSubring R N) : NovikovSeries R H N) =
      algebraMap S (NovikovSeries R H N) s :=
  (rfl)

/-- Evaluating a polynomial in the nonnegative subring commutes with the inclusion into the
Novikov series. -/
@[simp, norm_cast]
theorem coe_aeval_nonnegSubring (a : nonnegSubring R N) (p : Polynomial S) :
    ((Polynomial.aeval a p : nonnegSubring R N) : NovikovSeries R H N) =
      Polynomial.aeval (a : NovikovSeries R H N) p :=
  (Polynomial.aeval_algHom_apply
    ({ (nonnegSubring R N).subtype with commutes' := fun _ => rfl } :
      nonnegSubring R N →ₐ[S] NovikovSeries R H N) a p).symm

end Algebra

/-! ### Perturbations of units and continuity of inversion -/

/-- **Perturbations of a unit are units.** If the inverse of a unit `a` vanishes below the period
`C`, and `b - a` vanishes below a period `D` with `0 < C + D`, then `b` is a unit whose inverse
also vanishes below `C`: writing `b = a (1 + a⁻¹ (b - a))`, the second factor is `1` plus a series
of strictly positive periods, inverted by its geometric series. -/
theorem exists_val_eq_and_inv_mem_periodFiltration {a : (NovikovSeries R H N)ˣ} {D : ℝ}
    {b : NovikovSeries R H N} (ha : (↑a⁻¹ : NovikovSeries R H N) ∈ periodFiltration R N C)
    (hb : b - a ∈ periodFiltration R N D) (hCD : 0 < C + D) :
    ∃ v : (NovikovSeries R H N)ˣ, (v : NovikovSeries R H N) = b ∧
      (↑v⁻¹ : NovikovSeries R H N) ∈ periodFiltration R N C := by
  obtain ⟨x, hxdef⟩ : ∃ x : NovikovSeries R H N, x = -(↑a⁻¹ * (b - a)) := ⟨_, rfl⟩
  have hx : x ∈ periodFiltration R N (C + D) := hxdef ▸ neg_mem (mul_mem_periodFiltration ha hb)
  have hxpos : (⟨x, antitone_periodFiltration hCD.le hx⟩ : nonnegSubring R N) ∈ posIdeal R N :=
    mem_posIdeal.2 fun h hh => mem_periodFiltration.1 hx h (hh.trans_lt hCD)
  let u := Units.map (nonnegSubring R N).subtype.toMonoidHom (unitsOneSub hxpos)
  have hu : (u : NovikovSeries R H N) = 1 - x := by simp [u, val_unitsOneSub]
  refine ⟨a * u, ?_, ?_⟩
  · -- `a (1 - x) = a + a a⁻¹ (b - a) = b`.
    simp [hu, hxdef, mul_sub, ← mul_assoc]
  · -- The inverse is `(1 - x)⁻¹ a⁻¹`, a series of nonnegative periods times `a⁻¹`.
    rw [mul_inv_rev, Units.val_mul, ← zero_add C]
    refine mul_mem_periodFiltration ?_ ha
    rw [Units.coe_map_inv]
    exact ((unitsOneSub hxpos)⁻¹ : (nonnegSubring R N)ˣ).val.property

/-- The difference of the inverses of two units `a` and `b` whose inverses vanish below the period
`C`, and with `b - a` vanishing below `D`, vanishes below `C + D + C`: it is
`b⁻¹ (a - b) a⁻¹`. -/
theorem inv_sub_inv_mem_periodFiltration {a b : (NovikovSeries R H N)ˣ} {D : ℝ}
    (ha : (↑a⁻¹ : NovikovSeries R H N) ∈ periodFiltration R N C)
    (hb : (↑b⁻¹ : NovikovSeries R H N) ∈ periodFiltration R N C)
    (hab : (b : NovikovSeries R H N) - a ∈ periodFiltration R N D) :
    (↑b⁻¹ : NovikovSeries R H N) - ↑a⁻¹ ∈ periodFiltration R N (C + D + C) := by
  have h : (↑b⁻¹ : NovikovSeries R H N) - ↑a⁻¹ = ↑b⁻¹ * (a - b) * ↑a⁻¹ := by
    simpa only [Ring.inverse_unit] using
      Ring.inverse_sub_inverse (a := (b : NovikovSeries R H N)) (b := (a : NovikovSeries R H N))
        (by simp)
  rw [h]
  exact mul_mem_periodFiltration (mul_mem_periodFiltration hb
    (by simpa only [neg_sub] using neg_mem hab)) ha

variable (R H N) in
/-- **The units of a Novikov ring form an open set** in the period topology. -/
theorem isOpen_setOf_isUnit : IsOpen {a : NovikovSeries R H N | IsUnit a} := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨a, rfl⟩
  obtain ⟨C, hC⟩ := exists_mem_periodFiltration (↑a⁻¹ : NovikovSeries R H N)
  refine (hasBasis_nhds (a : NovikovSeries R H N)).mem_iff.2 ⟨1 - C, trivial, fun b hb ↦ ?_⟩
  obtain ⟨v, rfl, -⟩ := exists_val_eq_and_inv_mem_periodFiltration hC hb (by linarith)
  exact v.isUnit

/-- **Inversion is continuous at every unit** of a Novikov ring, for the period topology:
`Ring.inverse` sends a unit to its inverse and every other element to `0`, and near a unit `a`
every series `b` is a unit with `b⁻¹ - a⁻¹ = b⁻¹ (a - b) a⁻¹` small. -/
theorem continuousAt_ringInverse {a : NovikovSeries R H N} (ha : IsUnit a) :
    ContinuousAt Ring.inverse a := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨C, hC⟩ := exists_mem_periodFiltration (↑a⁻¹ : NovikovSeries R H N)
  rw [ContinuousAt, (hasBasis_nhds _).tendsto_iff (hasBasis_nhds _)]
  refine fun E _ ↦ ⟨max (E - C - C) (1 - C), trivial, fun b hb ↦ ?_⟩
  have hb' : b - a ∈ periodFiltration R N (max (E - C - C) (1 - C)) := hb
  obtain ⟨v, rfl, hv⟩ := exists_val_eq_and_inv_mem_periodFiltration hC hb'
    (by linarith [le_max_right (E - C - C) (1 - C)])
  rw [Set.mem_ofPred_eq, Ring.inverse_unit, Ring.inverse_unit]
  exact antitone_periodFiltration (by linarith [le_max_left (E - C - C) (1 - C)])
    (inv_sub_inv_mem_periodFiltration hC hv hb')

/-- **The units of a Novikov ring form an open subspace**: they are open, and inversion is
continuous on them, so `Units.val` is an open embedding. -/
instance : IsOpenUnits (NovikovSeries R H N) where
  isOpenEmbedding_unitsVal :=
    { toIsEmbedding := Units.isEmbedding_val_mk'
        (fun _ ⟨u, hu⟩ ↦ hu ▸ (continuousAt_ringInverse u.isUnit).continuousWithinAt)
        Ring.inverse_unit
      isOpen_range := isOpen_setOf_isUnit R H N }

end Ring

section FiniteProducts

variable [AddCommMonoid H] {N : H →+ ℝ} [CommRing R] {ι : Type*}

/-- Perturbing each factor above its lower bound by `C` perturbs the product above the sum
of the lower bounds by `C`. The empty product has zero difference, at every cutoff. -/
theorem prod_sub_prod_mem_periodFiltration_of_bounds (s : Finset ι)
    {a b : ι → NovikovSeries R H N} {w : ι → ℝ} {C : ℝ}
    (ha : ∀ i ∈ s, a i ∈ periodFiltration R N (w i))
    (hb : ∀ i ∈ s, b i ∈ periodFiltration R N (w i))
    (hab : ∀ i ∈ s, a i - b i ∈ periodFiltration R N (C + w i)) :
    (∏ i ∈ s, a i) - ∏ i ∈ s, b i ∈ periodFiltration R N (C + ∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hbs := SetLike.prod_mem_graded (periodFiltration R N) w b
      fun j hj => hb j (Finset.mem_insert_of_mem hj)
    have hdiff := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      (fun j hj => hb j (Finset.mem_insert_of_mem hj))
      (fun j hj => hab j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    apply mul_sub_mul_mem_periodFiltration (ha i (Finset.mem_insert_self i s)) hbs
    · convert hab i (Finset.mem_insert_self i s) using 1; congr 1; ring
    · convert hdiff using 1; congr 1; ring

end FiniteProducts

section IsLeftCancelAdd

variable [AddZeroClass H] [IsLeftCancelAdd H] {N : H →+ ℝ} [NonUnitalNonAssocRing R]

/-- Multiplication by a monomial with left-regular coefficient shifts the period filtration by
`N g`: when exponents satisfy left cancellation, the coefficients of `single g r * a` vanish
below `N g + C` exactly when those of `a` vanish below `C`. -/
theorem single_mul_mem_periodFiltration_iff (g : H) (r : R) (hr : IsLeftRegular r)
    {C : ℝ} {a : NovikovSeries R H N} :
    single g r * a ∈ periodFiltration R N (N g + C) ↔ a ∈ periodFiltration R N C := by
  refine ⟨fun ha => ?_, mul_mem_periodFiltration (single_mem_periodFiltration g _)⟩
  refine mem_periodFiltration.2 fun h hh => ?_
  have hzero := mem_periodFiltration.1 ha (g + h) (by simpa using add_lt_add_left hh (N g))
  simpa only [coeff_single_mul_add, hr.mul_left_eq_zero_iff] using hzero

end IsLeftCancelAdd

section IsRightCancelAdd

variable [AddZeroClass H] [IsRightCancelAdd H] {N : H →+ ℝ} [NonUnitalNonAssocRing R]

/-- Right multiplication by a monomial with right-regular coefficient shifts the period filtration
by its period when exponents satisfy right cancellation. -/
theorem mul_single_mem_periodFiltration_iff (g : H) (r : R) (hr : IsRightRegular r)
    {C : ℝ} {a : NovikovSeries R H N} :
    a * single g r ∈ periodFiltration R N (C + N g) ↔ a ∈ periodFiltration R N C := by
  refine ⟨fun ha => ?_, fun ha => mul_mem_periodFiltration ha (single_mem_periodFiltration g _)⟩
  refine mem_periodFiltration.2 fun h hh => ?_
  have hzero := mem_periodFiltration.1 ha (h + g) (by simpa using add_lt_add_right hh (N g))
  simpa only [coeff_mul_single_add, hr.mul_right_eq_zero_iff] using hzero

end IsRightCancelAdd

section AddGroup

variable [AddGroup H] {N : H →+ ℝ} [Ring R]

/-- A period ideal at an attained nonnegative cutoff is principal, generated by any
monomial with unit coefficient at that cutoff. -/
theorem periodIdeal_eq_span_single {g : H} (hg : 0 ≤ N g) (u : Rˣ) :
    periodIdeal R N (N g) =
      Ideal.span
        {(⟨single g (u : R), single_mem_nonnegSubring hg _⟩ : nonnegSubring R N)} := by
  apply le_antisymm
  · intro x hx
    have h := mul_mem_periodFiltration (mem_periodIdeal.mp hx)
      (single_mem_periodFiltration (-g) (↑u⁻¹ : R))
    rw [map_neg, add_neg_cancel] at h
    refine Ideal.mem_span_singleton'.mpr
      ⟨⟨_, mem_nonnegSubring.mpr (mem_periodFiltration.mp h)⟩, Subtype.ext ?_⟩
    simpa only [Subring.coe_mul, val_inv_unitsSingle, val_unitsSingle] using
      Units.inv_mul_cancel_right (x : NovikovSeries R H N) (unitsSingle g u)
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (mem_periodIdeal.mpr (single_mem_periodFiltration g (u : R))))

/-- **No augmentation of a completed Novikov ring.** A ring homomorphism out of the Novikov
series to a nontrivial ring does not send a monomial `e^g` of nonzero period to `1`. For
`N g > 0` it would send the unit `1 - e^g` to `0`; for `N g < 0` it would also send the inverse
monomial `e^(-g)`, of positive period, to `1`. In particular, as soon as the period map is
nonzero, no ring homomorphism to a nontrivial ring sends every monomial to `1`, even though
the group ring of finitely supported series has such a homomorphism. -/
theorem map_single_one_ne_one {F A : Type*} [Ring A] [Nontrivial A]
    [FunLike F (NovikovSeries R H N) A] [RingHomClass F (NovikovSeries R H N) A] (φ : F) {g : H}
    (hg : N g ≠ 0) : φ (single g 1) ≠ 1 := by
  rcases hg.lt_or_gt with hg | hg
  · intro h
    refine map_single_one_ne_one_of_pos φ (g := -g) (by simpa using hg) ?_
    calc φ (single (-g) 1) = φ (single (-g) 1) * φ (single g 1) := by rw [h, mul_one]
      _ = 1 := by
        rw [← map_mul, single_mul_single, neg_add_cancel, mul_one, single_zero_one, map_one]
  · exact map_single_one_ne_one_of_pos φ hg

/-- Multiplying the geometric series of the monomial `u⁻¹ e^(-g)` by that monomial shifts it by one
term: `u⁻¹ e^(-g) ∑ₖ u⁻ᵏ e^(k • -g) = ∑ₖ u⁻⁽ᵏ⁺¹⁾ e^((k + 1) • -g)`, for `N g < 0`. -/
private theorem single_neg_mul_tsum {g : H} (hg : N g < 0) (u : Rˣ) :
    single (-g) (↑u⁻¹ : R) * ∑' k : ℕ, (single (k • -g) ((↑u⁻¹ : R) ^ k) : NovikovSeries R H N) =
      ∑' k : ℕ, single ((k + 1) • -g) ((↑u⁻¹ : R) ^ (k + 1)) := by
  rw [← (summable_single_nsmul_pow (by simpa using hg) _).tsum_mul_left]
  simp only [single_mul_single, succ_nsmul', pow_succ']

/-- For a unit `u`, the series `1 - u e^g` is `-(1 - u⁻¹ e^(-g)) u e^g`. For `N g < 0` both factors
are units, and together with `single_neg_mul_tsum` this inverts it. -/
private theorem one_sub_single_eq_of_units (g : H) (u : Rˣ) :
    (1 - single g (u : R) : NovikovSeries R H N) =
      -((1 - single (-g) (↑u⁻¹ : R)) * single g (u : R)) := by
  rw [sub_mul, one_mul, single_mul_single, neg_add_cancel, Units.inv_mul, single_zero_one,
    neg_sub]

/-- **Inverse of `1 - u e^g` for a negative period**, left inverse identity: for `N g < 0` and a
unit `u`, `(1 - u e^g) * -∑ₖ u⁻⁽ᵏ⁺¹⁾ e^((k + 1) • -g) = 1`. For `N g > 0` the inverse is instead the
geometric series `∑ₖ uᵏ e^(k • g)` (`TauCeti.NovikovSeries.one_sub_single_mul_tsum`). -/
theorem one_sub_single_mul_neg_tsum {g : H} (hg : N g < 0) (u : Rˣ) :
    (1 - single g (u : R) : NovikovSeries R H N) *
        -∑' k : ℕ, single ((k + 1) • -g) ((↑u⁻¹ : R) ^ (k + 1)) = 1 := by
  have hgu : (single g (u : R) : NovikovSeries R H N) * single (-g) (↑u⁻¹ : R) = 1 := by
    rw [single_mul_single, add_neg_cancel, Units.mul_inv, single_zero_one]
  rw [← single_neg_mul_tsum hg, one_sub_single_eq_of_units, neg_mul_neg, mul_assoc,
    ← mul_assoc (single g _), hgu, one_mul, one_sub_single_mul_tsum (by simpa using hg)]

/-- **Inverse of `1 - u e^g` for a negative period**, right inverse identity: for `N g < 0` and a
unit `u`, `(-∑ₖ u⁻⁽ᵏ⁺¹⁾ e^((k + 1) • -g)) * (1 - u e^g) = 1`. For `N g > 0` the inverse is instead
the geometric series `∑ₖ uᵏ e^(k • g)` (`TauCeti.NovikovSeries.tsum_mul_one_sub_single`). -/
theorem neg_tsum_mul_one_sub_single {g : H} (hg : N g < 0) (u : Rˣ) :
    (-∑' k : ℕ, single ((k + 1) • -g) ((↑u⁻¹ : R) ^ (k + 1))) *
        (1 - single g (u : R) : NovikovSeries R H N) = 1 := by
  rw [← single_neg_mul_tsum hg, one_sub_single_eq_of_units, neg_mul_neg, mul_assoc,
    ← mul_assoc (∑' k : ℕ, _), tsum_mul_one_sub_single (by simpa using hg), one_mul,
    single_mul_single, neg_add_cancel, Units.inv_mul, single_zero_one]

/-- **`1 - u e^g` is a unit also for a negative period.** For `N g < 0` and a unit `u` of nontrivial
coefficients, the geometric series `∑ₖ uᵏ e^(k • g)` diverges
(`TauCeti.NovikovSeries.summable_single_nsmul_pow_iff`), but `1 - u e^g` is still invertible,
through the geometric series of the monomial `u⁻¹ e^(-g)` of positive period. -/
theorem isUnit_one_sub_single_of_neg {g : H} (hg : N g < 0) (u : Rˣ) :
    IsUnit (1 - single g (u : R) : NovikovSeries R H N) :=
  ⟨⟨_, _, one_sub_single_mul_neg_tsum hg u, neg_tsum_mul_one_sub_single hg u⟩, rfl⟩

/-- **The inverse of `1 - u e^g` for a negative period** is
`-∑ₖ u⁻⁽ᵏ⁺¹⁾ e^((k + 1) • -g) = -u⁻¹ e^(-g) - u⁻² e^(-2g) - ⋯`, for `N g < 0` and a unit `u`: the
expansion of `-(u e^g)⁻¹ (1 - u⁻¹ e^(-g))⁻¹`. For `N g > 0` it is instead the geometric series
`∑ₖ uᵏ e^(k • g)` (`TauCeti.NovikovSeries.ringInverse_one_sub_single`). -/
theorem ringInverse_one_sub_single_of_neg {g : H} (hg : N g < 0) (u : Rˣ) :
    Ring.inverse (1 - single g (u : R) : NovikovSeries R H N) =
      -∑' k : ℕ, single ((k + 1) • -g) ((↑u⁻¹ : R) ^ (k + 1)) := by
  simpa using (Ring.inverse_mul_eq_iff_eq_mul _ 1 _ (isUnit_one_sub_single_of_neg hg u)).2
    (one_sub_single_mul_neg_tsum hg u).symm

end AddGroup

end NovikovSeries

end TauCeti
