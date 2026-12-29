/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.RationalPowers
public import TauCeti.RingTheory.Perfectoid.Sousperfectoid
public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Basic
import TauCeti.Algebra.Ring.Card
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Ring.PrimePower
import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.TeichmullerMonomial

/-!
# The ramified interval rings are sousperfectoid

Let `A` be an algebra over the residue field of `O`, with a power-multiplicative seminorm `f`, and
let `B_[r,s]` be the interval ring of the ramified Witt vectors of `A`. Let `q` be the cardinality
of the residue field, and assume that every element of `A` is a `q`-th power, for instance that `A`
is perfect. This file proves that the ring `B_[r,s]⟨π ^ ℚ⟩` obtained by adjoining all rational
powers of `π` (`TauCeti.RationalPowersCompletion`) is perfectoid. The coefficient of `π ^ 0` is a
continuous `B_[r,s]`-linear retraction of it onto `B_[r,s]`. So `B_[r,s]⟨π ^ ℚ⟩` is a perfectoid
frame for `B_[r,s]`, which is therefore sousperfectoid. The ring `O` may have mixed or equal
characteristic, and `A` need be neither complete nor a field.

The proof uses that the finite sums `∑ [dᵢ] π ^ i`, over distinct rational exponents `i`, are dense,
and that there is no cancellation in them: the norm of such a sum is the largest norm of its terms.
For integral exponents this is `TauCeti.RamifiedWittVector.norm_teichmullerMonomial_le_norm_sum`,
and the coefficient maps of `B_[r,s]⟨π ^ ℚ⟩` reduce rational exponents to integral ones.
Modulo `p`, which is a multiple of `π`, the `p`-th power of such a sum is the sum of the
`[dᵢ ^ p] π ^ (p i)`. Hence the norm is power-multiplicative, and every element of the unit ball
is a `p`-th power up to a multiple of `π`.

## Main definitions

* `TauCeti.RamifiedWittVector.PerfectoidIntervalRing`: the ring `B_[r,s]⟨π ^ ℚ⟩`.

## Main results

* `TauCeti.RamifiedWittVector.isPowMul_norm_perfectoidIntervalRing`: the norm of
  `B_[r,s]⟨π ^ ℚ⟩` is power-multiplicative.
* `TauCeti.RamifiedWittVector.isPerfectoidTateRing_perfectoidIntervalRing`: `B_[r,s]⟨π ^ ℚ⟩` is a
  perfectoid Tate ring.
* `TauCeti.RamifiedWittVector.isSousperfectoid_intervalRing`: `B_[r,s]` is sousperfectoid.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition II.1.1.
* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  §5.3.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing UniformSpace TauCeti.Huber TauCeti.Perfectoid

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c r s : ℝ}
  (hpow : IsPowMul f) (hπ : algebraMap O A π = 0) (hc : c ∈ Set.Ioo 0 1) (hr : 0 < r) (hs : 0 < s)

local notation "q" => Nat.card (ResidueField O)

local notation "B" => IntervalRing hpow hπ hc hr hs

/-- The Teichmüller monomials `πⁱ [a]` in `B_[r,s]`, for `i : ℤ`. -/
local notation "t" => teichmullerMonomial hpow hπ hc hr hs

/-! ### Adjoining the rational powers of `π` -/

/-- **The extension `B_[r,s]⟨π ^ ℚ⟩` of `B_[r,s]`**, obtained by adjoining all rational powers of
`π`. It is perfectoid if every element of `A` is a `q`-th power
(`TauCeti.RamifiedWittVector.isPerfectoidTateRing_perfectoidIntervalRing`). -/
abbrev PerfectoidIntervalRing : Type _ :=
  RationalPowersCompletion (u := intervalRingUniformizer hpow hπ hc hr hs) hc.1 fun x ↦ by
    rw [coe_intervalRingUniformizer, norm_algebraMap_self_mul_intervalRing]

local notation "D" => PerfectoidIntervalRing hpow hπ hc hr hs

/-- The power `π ^ j` in the extension. -/
local notation "ϖ" => (RationalPowersCompletion.power _ _ : ℚ → D)

/-- The monomial `[a] π ^ j` in the extension, for `j : ℚ`. -/
private noncomputable def monomial (j : ℚ) (a : A) : D := algebraMap B D (t 0 a) * ϖ j

local notation "m" => monomial hpow hπ hc hr hs

/-- For `i : ℤ`, the monomial `πⁱ [a]` of `B_[r,s]` times `π ^ j` is `[a] π ^ (i + j)`. -/
private theorem algebraMap_teichmullerMonomial_mul_power (i : ℤ) (j : ℚ) (a : A) :
    algebraMap B D (t i a) * ϖ j = m (i + j) a := by
  rw [monomial, RationalPowersCompletion.power_add, RationalPowersCompletion.power_intCast,
    ← mul_assoc, ← map_mul, ← teichmullerMonomial_one_right,
    teichmullerMonomial_mul_teichmullerMonomial, zero_add, mul_one]

private theorem norm_algebraMap_mul_power (b : B) (j : ℚ) :
    ‖algebraMap B D b * ϖ j‖ = c ^ (j : ℝ) * ‖b‖ := by
  rw [mul_comm, RationalPowersCompletion.norm_power_mul, RationalPowersCompletion.norm_algebraMap]

/-- The `n`-th power of the monomial `[a] π ^ j`. -/
private theorem monomial_pow (j : ℚ) (a : A) (n : ℕ) : m j a ^ n = m (n * j) (a ^ n) := by
  rw [monomial, monomial, mul_pow, RationalPowersCompletion.power_natCast_mul, ← map_pow,
    teichmullerMonomial_pow, mul_zero]

private theorem norm_monomial_pow (j : ℚ) (a : A) {n : ℕ} (hn : 1 ≤ n) :
    ‖m j a ^ n‖ = ‖m j a‖ ^ n := by
  have h : ‖t 0 a ^ n‖ = ‖t 0 a‖ ^ n := isPowMul_norm_intervalRing hpow hπ hc hr hs _ hn
  rw [monomial, mul_pow, ← map_pow, ← RationalPowersCompletion.power_natCast_mul,
    norm_algebraMap_mul_power, norm_algebraMap_mul_power, h, mul_pow,
    ← Real.rpow_mul_natCast hc.1.le]
  push_cast
  rw [mul_comm (n : ℝ)]

/-- The coefficient of `π ^ j` in the monomial `[a] π ^ (j + n)` is `πⁿ [a]`. -/
private theorem coeff_monomial_add_intCast (j : ℚ) (n : ℤ) (a : A) :
    RationalPowersCompletion.coeff _ _ j (m (j + n) a) = t n a := by
  rw [monomial, RationalPowersCompletion.coeff_algebraMap_mul,
    RationalPowersCompletion.coeff_power_add_intCast, ← teichmullerMonomial_one_right,
    teichmullerMonomial_mul_teichmullerMonomial, zero_add, mul_one]

/-- In a finite sum `∑ [dᵢ] π ^ i` with distinct rational exponents, no term is larger than the
sum. -/
private theorem norm_monomial_le_norm_sum {S : Finset ℚ} (d : ℚ → A) {j : ℚ} (hj : j ∈ S) :
    ‖m j (d j)‖ ≤ ‖∑ i ∈ S, m i (d i)‖ := by
  have hinj : Function.Injective fun n : ℤ ↦ j + n :=
    (add_right_injective j).comp Int.cast_injective
  -- the coefficient of `π ^ j` in the sum consists of the terms with exponents in `j + ℤ`
  have hcoeff : ∑ n ∈ S.preimage _ hinj.injOn, t n (d (j + n)) =
      RationalPowersCompletion.coeff _ _ j (∑ i ∈ S, m i (d i)) := by
    simp_rw [map_sum, ← coeff_monomial_add_intCast hpow hπ hc hr hs j]
    refine Finset.sum_preimage _ S hinj.injOn
      (fun i ↦ RationalPowersCompletion.coeff _ _ j (m i (d i))) fun i _ hi ↦ ?_
    rw [monomial, RationalPowersCompletion.coeff_algebraMap_mul,
      RationalPowersCompletion.coeff_power_of_fract_ne_zero, mul_zero]
    refine fun h ↦ hi ?_
    obtain ⟨n, hn⟩ := Int.fract_eq_zero_iff.mp h
    exact ⟨n, (eq_add_of_sub_eq' hn.symm).symm⟩
  have h := norm_teichmullerMonomial_le_norm_sum (hpow := hpow) (hπ := hπ) (hc := hc) (hr := hr)
    (hs := hs) (S := S.preimage _ hinj.injOn) (fun n ↦ d (j + n)) (i := 0) (by simpa using hj)
  rw [hcoeff, Int.cast_zero, add_zero] at h
  rw [monomial, norm_algebraMap_mul_power]
  exact (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hc.1.le _)).trans
    (RationalPowersCompletion.rpow_mul_norm_coeff_le _ _ j _)

/-- If every element of `A` is a `q`-th power, then the finite sums `∑ [dᵢ] π ^ i` with distinct
rational exponents are dense. -/
private theorem exists_norm_sub_sum_monomial_lt (hA : Function.Surjective fun a : A ↦ a ^ q)
    (x : D) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset ℚ) (d : ℚ → A), ‖x - ∑ i ∈ S, m i (d i)‖ < ε := by
  classical
  obtain ⟨K, b, hK, hx⟩ := RationalPowersCompletion.exists_norm_sub_sum_lt _ _ x hε
  choose S d _ h using fun k ↦
    exists_norm_sub_sum_teichmullerMonomial_lt hA (b k) (half_pos hε)
  -- the exponent `k + n` with `k ∈ [0, 1)` and `n ∈ ℤ` determines `k` and `n`
  have hinj : Set.LeftInvOn (fun i : ℚ ↦ (⟨Int.fract i, ⌊i⌋⟩ : Σ _ : ℚ, ℤ))
      (fun l ↦ l.2 + l.1) (K.sigma S) := fun l hl ↦ by
    have hl := hK l.1 (Finset.mem_sigma.mp (Finset.mem_coe.mp hl)).1
    simp [hl, Int.floor_eq_zero_iff.mpr (Int.fract_eq_self.mp hl)]
  refine ⟨(K.sigma S).image fun l ↦ l.2 + l.1, fun i ↦ d (Int.fract i) ⌊i⌋, ?_⟩
  have hsum : ∑ i ∈ (K.sigma S).image fun l ↦ (l.2 + l.1 : ℚ), m i (d (Int.fract i) ⌊i⌋) =
      ∑ k ∈ K, algebraMap B D (∑ n ∈ S k, t n (d k n)) * ϖ k := by
    simp_rw [Finset.sum_image hinj.injOn, map_sum, Finset.sum_mul,
      algebraMap_teichmullerMonomial_mul_power, Finset.sum_sigma']
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp (hinj hl)
    rw [h1, eq_of_heq h2]
  rw [hsum, ← sub_add_sub_cancel x (∑ k ∈ K, algebraMap B D (b k) * ϖ k), ← Finset.sum_sub_distrib]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx ?_)
  refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le
    fun k hk ↦ ?_).trans_lt (half_lt_self hε)
  rw [← sub_mul, ← map_sub, norm_algebraMap_mul_power]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one hc.1.le hc.2.le
    (by exact_mod_cast hK k hk ▸ Int.fract_nonneg k))).trans (h k).le

/-! ### The extension is perfectoid -/

variable {p : ℕ} [Fact p.Prime] [CharP (ResidueField O) p]

omit [Fact p.Prime] in
/-- Multiplication by the residue characteristic `p` multiplies the norm by at most `c`. -/
private theorem norm_natCast_mul_le (x : D) : ‖(p : D) * x‖ ≤ c * ‖x‖ := by
  obtain ⟨v, hv⟩ : π ∣ (p : O) := by
    have : CharP (O ⧸ maximalIdeal O) p := ‹CharP (ResidueField O) p›
    rw [← Ideal.mem_span_singleton, ← Fact.out (p := maximalIdeal O = Ideal.span {π})]
    exact Ideal.natCast_mem_of_charP_quotient p _
  have hpD : (p : D) = algebraMap B D (algebraMap O B π * algebraMap O B v) := by
    rw [← map_mul, ← hv, map_natCast, map_natCast]
  have hc0 := hc.1.le
  grw [hpD, norm_mul_le, RationalPowersCompletion.norm_algebraMap,
    norm_algebraMap_self_mul_intervalRing, norm_algebraMap_intervalRing_le_one, mul_one]

omit [CharP (ResidueField O) p] in
/-- In the sum of the `p`-th powers of finitely many monomials with distinct exponents, no term is
larger than the sum. -/
private theorem norm_monomial_pow_le_norm_sum (S : Finset ℚ) (d : ℚ → A) {j : ℚ} (hj : j ∈ S) :
    ‖m j (d j) ^ p‖ ≤ ‖∑ i ∈ S, m i (d i) ^ p‖ := by
  classical
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)
  have h := norm_monomial_le_norm_sum hpow hπ hc hr hs (S := S.image ((p : ℚ) * ·))
    (fun i ↦ d (i / p) ^ p) (Finset.mem_image_of_mem _ hj)
  rw [Finset.sum_image (mul_right_injective₀ hp).injOn] at h
  simpa only [mul_div_cancel_left₀ _ hp, ← monomial_pow] using h

/-- The norm of the `p`-th power of a finite sum of monomials is the `p`-th power of its norm. -/
private theorem norm_sum_pow_prime (S : Finset ℚ) (d : ℚ → A) :
    ‖(∑ i ∈ S, m i (d i)) ^ p‖ = ‖∑ i ∈ S, m i (d i)‖ ^ p :=
  have hp : p.Prime := Fact.out
  IsUltrametricDist.norm_sum_pow_prime_of_forall_le hp hc.2 (norm_natCast_mul_le hpow hπ hc hr hs) S
    _ fun i hi ↦ by
      rw [← norm_monomial_pow hpow hπ hc hr hs i (d i) hp.one_le]
      exact norm_monomial_pow_le_norm_sum hpow hπ hc hr hs S d hi

variable (p) in
/-- The norm of a `p`-th power is the `p`-th power of the norm. By continuity it suffices to
consider finite sums of monomials. -/
private theorem norm_pow_prime (hA : Function.Surjective fun a : A ↦ a ^ q) (x : D) :
    ‖x ^ p‖ = ‖x‖ ^ p := by
  have hclosed : IsClosed {x : D | ‖x ^ p‖ = ‖x‖ ^ p} := isClosed_eq (by fun_prop) (by fun_prop)
  have hmem : x ∈ closure {x : D | ‖x ^ p‖ = ‖x‖ ^ p} := Metric.mem_closure_iff.mpr fun ε hε ↦ by
    obtain ⟨S, d, hx⟩ := exists_norm_sub_sum_monomial_lt hpow hπ hc hr hs hA x hε
    exact ⟨_, norm_sum_pow_prime hpow hπ hc hr hs S d, (dist_eq_norm x _).trans_lt hx⟩
  exact hclosed.closure_eq.subset hmem

omit [Fact p.Prime] [CharP (ResidueField O) p] in
/-- **The norm of `B_[r,s]⟨π ^ ℚ⟩` is power-multiplicative**, if every element of `A` is a `q`-th
power. -/
theorem isPowMul_norm_perfectoidIntervalRing (hA : Function.Surjective fun a : A ↦ a ^ q) :
    IsPowMul (‖·‖ : D → ℝ) := by
  obtain ⟨p, _⟩ := CharP.exists (ResidueField O)
  have : Fact p.Prime := ⟨CharP.char_is_prime (ResidueField O) p⟩
  exact .of_forall_map_pow (μ := normRingSeminorm D) (Nat.Prime.one_lt Fact.out)
    (norm_pow_prime hpow hπ hc hr hs p hA)

private theorem norm_power_lt_one (h1 : ‖(1 : D)‖ ≤ 1) {j : ℚ} (hj : 0 < j) : ‖ϖ j‖ < 1 := by
  rw [← mul_one (ϖ j), RationalPowersCompletion.norm_power_mul]
  exact (mul_le_of_le_one_right (Real.rpow_nonneg hc.1.le _) h1).trans_lt
    (Real.rpow_lt_one hc.1.le hc.2 (by exact_mod_cast hj))

/-- The extension is a Tate ring with pseudouniformizer `π`. -/
instance isTateRing_perfectoidIntervalRing : IsTateRing D :=
  .of_isUnit_norm_lt_one
    ((isPseudoUniformizer_algebraMap_self_intervalRing hpow hπ hc hr hs).isUnit.map
      (algebraMap B D)) (by
      rw [RationalPowersCompletion.norm_algebraMap, Completion.algebraMap_def, Completion.norm_coe]
      exact IntervalLocalization.norm_algebraMap_self_lt_one hpow hπ hc hr hs)

/-- Every element of the unit ball is a `p`-th power up to an element of norm at most `c`. -/
private theorem exists_norm_sub_pow_le (hA : Function.Surjective fun a : A ↦ a ^ q) {x : D}
    (hx : ‖x‖ ≤ 1) :
    ∃ y : D, ‖y‖ ≤ 1 ∧ ‖x - y ^ p‖ ≤ c := by
  have hp : p.Prime := Fact.out
  -- a `q`-th root raised to the power `q / p` is a `p`-th root
  obtain ⟨k, hk⟩ : p ∣ q := ringChar.eq (ResidueField O) p ▸ ringChar_dvd_natCard (ResidueField O)
  have hAp (a : A) : ∃ e, e ^ p = a := by
    obtain ⟨b, rfl⟩ := hA a
    exact ⟨b ^ k, by rw [← pow_mul, mul_comm k, ← hk]⟩
  obtain ⟨S, d, hxS⟩ := exists_norm_sub_sum_monomial_lt hpow hπ hc hr hs hA x hc.1
  choose e he using fun i ↦ hAp (d i)
  let y (i : ℚ) : D := m (i / p) (e i)
  have hy (i : ℚ) : y i ^ p = m i (d i) := by
    rw [monomial_pow, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero), ← he i]
  have hS : ‖∑ i ∈ S, m i (d i)‖ ≤ 1 := by
    rw [← sub_sub_cancel x (∑ i ∈ S, _)]
    exact (IsUltrametricDist.norm_sub_le_max _ _).trans (max_le hx (hxS.le.trans hc.2.le))
  have hy1 (i : ℚ) (hi : i ∈ S) : ‖y i‖ ≤ 1 := by
    rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) hp.ne_zero,
      ← norm_monomial_pow hpow hπ hc hr hs _ _ hp.one_le, hy]
    exact (norm_monomial_le_norm_sum hpow hπ hc hr hs d hi).trans hS
  refine ⟨∑ i ∈ S, y i, IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one hy1, ?_⟩
  have h := IsUltrametricDist.norm_sum_pow_prime_sub_sum_pow_le hp hc.1.le
    (norm_natCast_mul_le hpow hπ hc hr hs) S zero_le_one hy1
  simp_rw [hy, one_pow, mul_one] at h
  rw [← sub_add_sub_cancel x (∑ i ∈ S, m i (d i))]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hxS.le ?_)
  rwa [norm_sub_rev]

variable (p) in
omit [Fact p.Prime] in
/-- **The extension of `B_[r,s]` by all rational powers of `π` is perfectoid**, if every element
of `A` is a `q`-th power, for instance if `A` is perfect. The pseudouniformizer is `π ^ (1 / p)`. -/
theorem isPerfectoidTateRing_perfectoidIntervalRing (hA : Function.Surjective fun a : A ↦ a ^ q) :
    IsPerfectoidTateRing p D := by
  have hp : p.Prime := CharP.char_is_prime (ResidueField O) p
  have : Fact p.Prime := ⟨hp⟩
  have hpm := isPowMul_norm_perfectoidIntervalRing hpow hπ hc hr hs hA
  have hϖ1 := norm_power_lt_one hpow hπ hc hr hs hpm.map_one_le_one
    (j := 1 / p) (by simpa using hp.pos)
  have hϖ : IsPseudoUniformizer (ϖ (1 / p)) :=
    .of_norm_lt_one (RationalPowersCompletion.isUnit_power _ _ _) hϖ1
  have hpb {x : D} : IsPowerBounded x ↔ ‖x‖ ≤ 1 := hϖ.isPowerBounded_iff_norm_le_one hpm
  have : IsUniform D := .of_isPowMul hϖ hpm
  have : NeZero p := ⟨hp.ne_zero⟩
  let ϖ₀ : powerBoundedSubring D := ⟨_, mem_powerBoundedSubring.mpr (hpb.mpr hϖ1.le)⟩
  have hϖ₀ : ((ϖ₀ ^ p : powerBoundedSubring D) : D) = ϖ 1 := by
    rw [SubmonoidClass.coe_pow, ← RationalPowersCompletion.power_natCast_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
  -- the elements of norm at most `c` are the multiples of `π`
  have hdvd (x : powerBoundedSubring D) (hx : ‖(x : D)‖ ≤ c) : ϖ₀ ^ p ∣ x := by
    refine ⟨⟨ϖ (-1) * x, mem_powerBoundedSubring.mpr (hpb.mpr ?_)⟩, Subtype.ext ?_⟩
    · rw [RationalPowersCompletion.norm_power_mul]
      push_cast
      rw [Real.rpow_neg_one, inv_mul_le_iff₀ hc.1, mul_one]
      exact hx
    · rw [Subring.coe_mul, hϖ₀, ← mul_assoc, ← RationalPowersCompletion.power_add,
        add_neg_cancel, RationalPowersCompletion.power_zero, one_mul]
  refine .of_surjective ϖ₀ hϖ (hdvd _ ?_) fun x ↦ ?_
  · have h := norm_natCast_mul_le hpow hπ hc hr hs (p := p) 1
    rw [mul_one] at h
    simpa only [Subring.coe_natCast] using
      h.trans (mul_le_of_le_one_right hc.1.le hpm.map_one_le_one)
  · obtain ⟨y, hy, hxy⟩ := exists_norm_sub_pow_le hpow hπ hc hr hs (p := p) hA
      (hpb.mp (mem_powerBoundedSubring.mp x.property))
    exact ⟨⟨y, mem_powerBoundedSubring.mpr (hpb.mpr hy)⟩,
      hdvd _ (by simpa only [AddSubgroupClass.coe_sub, Subring.coe_pow] using hxy)⟩

variable (p) in
omit [Fact p.Prime] in
/-- **`B_[r,s]` is sousperfectoid**, if every element of `A` is a `q`-th power, for instance if `A`
is perfect: the coefficient of `π ^ 0` is a retraction of the perfectoid extension. -/
theorem isSousperfectoid_intervalRing (hA : Function.Surjective fun a : A ↦ a ^ q) :
    IsSousperfectoid p B :=
  have := isPerfectoidTateRing_perfectoidIntervalRing hpow hπ hc hr hs p hA
  PerfectoidFrame.isSousperfectoid
    { Rt := D
      ι := algebraMap B D
      continuous_ι := (AddMonoidHomClass.isometry_of_norm (algebraMap B D)
        (RationalPowersCompletion.norm_algebraMap _ _)).continuous
      σ := (RationalPowersCompletion.coeff _ _ 0 : D →L[B] B)
      continuous_σ := (RationalPowersCompletion.coeff _ _ 0).continuous
      σ_mul := RationalPowersCompletion.coeff_algebraMap_mul _ _ 0
      σ_ι := RationalPowersCompletion.coeff_zero_algebraMap _ _ }

end TauCeti.RamifiedWittVector
