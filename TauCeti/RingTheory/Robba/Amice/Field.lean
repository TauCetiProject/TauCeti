/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.RingTheory.Robba.Amice.Basic
public import TauCeti.Topology.Algebra.Valued.DiscreteValuationRing
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import TauCeti.RingTheory.Robba.OpenDisc

/-!
# The Amice ring over a discretely valued field is a field

Let `K` be a complete nonarchimedean field. The Amice ring `E` over `K`
(`TauCeti.AmiceRing K`) consists of the Laurent series `f = ∑_{n ∈ ℤ} aₙ tⁿ` with bounded
coefficients tending to zero as `n → -∞`, and carries the Gauss norm `|f| = sup_n ‖aₙ‖`
(`TauCeti.laurentGaussNorm 1`). This file shows that when the valuation ring of `K` is a
discrete valuation ring, `E` is a field, its Gauss norm is multiplicative, and its integral
subring `O_E`, the series with all coefficients in the closed unit ball, is a valuation ring of
`E`. The Amice field is the coefficient field of Frobenius and differential modules on the
boundary of the open unit disc; it contains the bounded Robba ring
(`TauCeti.RobbaRing.boundedToAmice`).

Over any complete ultrametric normed commutative ring, `1 - x` is a unit as soon as `|x| < 1`: its
inverse is the geometric series `∑_k xᵏ`, which converges coefficientwise because
`|xᵏ| ≤ |1| |x|ᵏ` (`TauCeti.AmiceRing.isUnit_one_sub`).

Discreteness enters through the coefficients of largest norm. When `K` is discretely valued, a
nonzero `f ∈ E` has a coefficient of norm `|f|`, and since `aₙ → 0` at `-∞` there is a first
such index `N`; every earlier coefficient has norm at most `‖ϖ‖ |f|` for a uniformizer `ϖ`.

* Multiplicativity: in the product `fg` the coefficient of `t^(N + L)`, for the first indices `N`
  of `f` and `L` of `g`, is `a_N b_L` plus a convergent sum of terms of norm at most
  `‖ϖ‖ ‖a_N‖ ‖b_L‖`, so it has norm `|f| |g|`.
* Inverses: `g = a_N⁻¹ t⁻ᴺ f` has `g₀ = 1`, all coefficients in the unit ball and those of
  negative degree in `ϖ 𝒪[K]`. Its part `g⁺` of nonnegative degree is a power series over `𝒪[K]`
  with constant coefficient `1`, hence a unit with integral inverse `v`, and
  `g = g⁺ (1 + v g⁻)` with `|v g⁻| ≤ ‖ϖ‖ < 1`.

## Main results

* `TauCeti.AmiceRing.isUnit_one_sub`: over a complete ultrametric normed commutative ring, `1 - x`
  is a unit when the Gauss norm of `x` is less than `1`.
* `TauCeti.AmiceRing.laurentGaussNorm_mul`: over a discretely valued field the Gauss norm is
  multiplicative.
* `TauCeti.AmiceRing.isField` and the instance `TauCeti.AmiceRing.instField`: over a complete
  discretely valued field the Amice ring is a field. The instance keeps the coefficientwise
  actions of `ℚ≥0` and `ℚ`.
* `TauCeti.AmiceRing.valuationSubring`: the integral subring `O_E` is a valuation ring of the
  Amice field.

## References

* K. S. Kedlaya, *Local monodromy of p-adic differential equations: an overview*, Int. J. Number
  Theory 1 (2005), Definition 3.5.1.
* K. S. Kedlaya, *A p-adic local monodromy theorem*, Ann. of Math. 160 (2004), §2.3.
-/

public section

open Filter Topology
open scoped PowerSeries LaurentSeries NormedField Valued

namespace TauCeti

namespace AmiceRing

open IsConvolutionRing

/-! ### The geometric series -/

/-- Every coefficient of an element of the Amice ring has norm at most its Gauss norm
`sup_n ‖aₙ‖`. -/
theorem norm_coe_apply_le_laurentGaussNorm {R : Type*} [SeminormedRing R] (f : AmiceRing R)
    (n : ℤ) : ‖(f : ℤ → R) n‖ ≤ laurentGaussNorm 1 (f : ℤ → R) := by
  simpa using le_laurentGaussNorm (bddAbove_of_mem_amiceCoeff f.property) n

section Ring

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]

/-- The coefficients of a power `xᵏ` in the Amice ring have norm at most `‖1‖ |x|ᵏ`. -/
private theorem norm_coe_pow_apply_le (x : AmiceRing R) (k : ℕ) (n : ℤ) :
    ‖((x ^ k : AmiceRing R) : ℤ → R) n‖ ≤ ‖(1 : R)‖ * laurentGaussNorm 1 (x : ℤ → R) ^ k := by
  refine (norm_coe_apply_le_laurentGaussNorm _ n).trans ?_
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, coe_mul, pow_succ, ← mul_assoc]
    exact (laurentGaussNorm_addRingConvolution_le one_pos
      (bddAbove_of_mem_amiceCoeff (x ^ k).property) (bddAbove_of_mem_amiceCoeff x.property)).trans
      (mul_le_mul_of_nonneg_right ih (laurentGaussNorm_nonneg _ _))

/-- If the Gauss norm of `x` is less than `1`, the coefficientwise sum `∑_k xᵏ` converges, and it
is an Amice family: its coefficients are bounded by `‖1‖`, and below some degree the finitely many
powers that are not already small are small. -/
private theorem summable_coe_pow_apply_and_tsum_mem_amiceCoeff {x : AmiceRing R}
    (hx : laurentGaussNorm 1 (x : ℤ → R) < 1) :
    (∀ n, Summable fun k : ℕ ↦ ((x ^ k : AmiceRing R) : ℤ → R) n) ∧
      (fun n ↦ ∑' k : ℕ, ((x ^ k : AmiceRing R) : ℤ → R) n) ∈ amiceCoeff R := by
  set r := laurentGaussNorm 1 (x : ℤ → R)
  have hr₀ : 0 ≤ r := laurentGaussNorm_nonneg _ _
  have htend : Tendsto (fun k : ℕ ↦ ‖(1 : R)‖ * r ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hx).const_mul ‖(1 : R)‖
  refine ⟨fun n ↦ NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_, mem_amiceCoeff.2
    ⟨⟨‖(1 : R)‖, Set.forall_mem_range.2 fun n ↦ ?_⟩, Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩⟩
  · rw [Nat.cofinite_eq_atTop]
    exact squeeze_zero_norm (norm_coe_pow_apply_le x · n) htend
  · exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _) fun k ↦
      (norm_coe_pow_apply_le x k n).trans
        (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr₀ hx.le))
  obtain ⟨M, hM⟩ := eventually_atTop.1 (htend.eventually (gt_mem_nhds (half_pos hε)))
  have hsmall : ∀ᶠ n in atBot, ∀ k ∈ Finset.range M,
      ‖((x ^ k : AmiceRing R) : ℤ → R) n‖ < ε / 2 :=
    (eventually_all_finset _).2 fun k _ ↦
      (tendsto_zero_iff_norm_tendsto_zero.1 (mem_amiceCoeff.1 (x ^ k).property).2).eventually
        (gt_mem_nhds (half_pos hε))
  filter_upwards [hsmall] with n hn
  rw [dist_zero_right]
  refine (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (half_pos hε).le
    fun k ↦ ?_).trans_lt (half_lt_self hε)
  rcases lt_or_ge k M with hk | hk
  · exact (hn k (Finset.mem_range.2 hk)).le
  · exact (norm_coe_pow_apply_le x k n).trans (hM k hk).le

/-- **The geometric series in the Amice ring**: over a complete ultrametric normed commutative
ring, if the Gauss norm of `x` is less than `1`, then `1 - x` is a unit, with inverse `∑_k xᵏ`. -/
theorem isUnit_one_sub {x : AmiceRing R} (hx : laurentGaussNorm 1 (x : ℤ → R) < 1) :
    IsUnit (1 - x) := by
  set r := laurentGaussNorm 1 (x : ℤ → R)
  have hr₀ : 0 ≤ r := laurentGaussNorm_nonneg _ _
  obtain ⟨hsum, hz⟩ := summable_coe_pow_apply_and_tsum_mem_amiceCoeff hx
  let y : AmiceRing R := ⟨_, hz⟩
  refine IsUnit.of_mul_eq_one y (sub_eq_zero.1 (ext fun n ↦ norm_le_zero_iff.1 ?_))
  -- With the partial sums `S = ∑_{k < M} xᵏ`, `(1 - x) y - 1 = (1 - x)(y - S) - xᴹ`, whose
  -- coefficients have norm at most `(B + 1) ‖1‖ rᴹ`, where `B` bounds those of `1 - x`.
  set B := laurentGaussNorm 1 ((1 - x : AmiceRing R) : ℤ → R)
  refine ge_of_tendsto' (by simpa using
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hx).const_mul ‖(1 : R)‖).const_mul (B + 1))
    fun M ↦ ?_
  set S : AmiceRing R := ∑ k ∈ Finset.range M, x ^ k
  have hS : ∀ m, ‖((y - S : AmiceRing R) : ℤ → R) m‖ ≤ ‖(1 : R)‖ * r ^ M := fun m ↦ by
    have hcoe : ((y - S : AmiceRing R) : ℤ → R) m =
        ∑' k : ℕ, ((x ^ (k + M) : AmiceRing R) : ℤ → R) m := by
      simp only [Submodule.coe_sub, Submodule.coe_sum, Pi.sub_apply, Finset.sum_apply, S, y]
      rw [sub_eq_iff_eq_add', (hsum m).sum_add_tsum_nat_add]
    rw [hcoe]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
      (mul_nonneg (norm_nonneg _) (pow_nonneg hr₀ _)) fun k ↦ (norm_coe_pow_apply_le x _ m).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr₀ hx.le (by omega)) (norm_nonneg _)
  have heq : (1 - x) * y - 1 = (1 - x) * (y - S) - x ^ M := by
    linear_combination (mul_neg_geom_sum x M)
  rw [heq, Submodule.coe_sub, Pi.sub_apply, coe_mul]
  refine (norm_sub_le _ _).trans ?_
  have h₁ := DiscreteConvolution.norm_addRingConvolution_apply_le
    (norm_coe_apply_le_laurentGaussNorm (1 - x)) hS n
  linarith [norm_coe_pow_apply_le x M n]

end Ring

/-- The coefficients of a power series with coefficients in the closed unit ball, as a formal
Laurent series, lie in the closed unit ball. -/
private theorem norm_coeff_coe_le_one {R : Type*} [SeminormedRing R] {P : R⟦X⟧}
    (hP : ∀ k, ‖PowerSeries.coeff k P‖ ≤ 1) (n : ℤ) : ‖(P : R⸨X⸩).coeff n‖ ≤ 1 := by
  rcases lt_or_ge n 0 with hn | hn
  · simp [PowerSeries.coeff_coe, hn]
  · lift n to ℕ using hn
    simpa using hP n

/-- The coefficient family of a power series with coefficients in the closed unit ball, as a
formal Laurent series, is an Amice family. -/
private theorem coeff_coe_mem_amiceCoeff {R : Type*} [SeminormedRing R] {P : R⟦X⟧}
    (hP : ∀ k, ‖PowerSeries.coeff k P‖ ≤ 1) : (P : R⸨X⸩).coeff ∈ amiceCoeff R := by
  refine mem_amiceCoeff.2 ⟨⟨1, Set.forall_mem_range.2 (norm_coeff_coe_le_one hP)⟩,
    tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_lt_atBot 0] with n hn
  simp [PowerSeries.coeff_coe, hn]

/-! ### The Amice field -/

section Field

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing 𝒪[K]]

omit [CompleteSpace K] in
/-- A nonzero element `f` of the Amice ring over a discretely valued field has a first coefficient
of largest norm: there is `N` with `a_N ≠ 0`, `|f| = ‖a_N‖`, and `‖aₙ‖ ≤ ‖ϖ‖ ‖a_N‖` for `n < N`,
for a uniformizer `ϖ`. -/
private theorem exists_laurentGaussNorm_eq {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) {f : AmiceRing K}
    (hf : f ≠ 0) : ∃ N, (f : ℤ → K) N ≠ 0 ∧ laurentGaussNorm 1 (f : ℤ → K) = ‖(f : ℤ → K) N‖ ∧
      ∀ n < N, ‖(f : ℤ → K) n‖ ≤ ‖ϖ‖ * ‖(f : ℤ → K) N‖ := by
  set a : ℤ → K := (f : ℤ → K)
  obtain ⟨m, hm⟩ : ∃ m, a m ≠ 0 := by
    by_contra! h
    exact hf (ext fun n ↦ h n)
  have hM : 0 < laurentGaussNorm 1 a :=
    (norm_pos_iff.2 hm).trans_le (norm_coe_apply_le_laurentGaussNorm f m)
  -- A coefficient of norm above `‖ϖ‖ |f|` has the largest norm: a larger one would exceed `|f|`.
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, ‖ϖ‖ * laurentGaussNorm 1 a < ‖a n₀‖ := by
    have h := mul_lt_of_lt_one_left hM (Valued.integer.norm_irreducible_lt_one hϖ)
    rw [laurentGaussNorm_def] at h
    obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup h
    exact ⟨n, by simpa [laurentGaussNorm_def] using hn⟩
  have hmax (n : ℤ) : ‖a n‖ ≤ ‖a n₀‖ := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left (norm_coe_apply_le_laurentGaussNorm f n) (norm_nonneg ϖ)
    linarith [hϖ.norm_le_mul_of_norm_lt h]
  have hpos : 0 < ‖a n₀‖ := (mul_nonneg (norm_nonneg ϖ) hM.le).trans_lt hn₀
  -- The coefficients of largest norm are bounded below, since `aₙ → 0` at `-∞`.
  obtain ⟨B, hB⟩ := eventually_atBot.1 <|
    (tendsto_zero_iff_norm_tendsto_zero.1 (mem_amiceCoeff.1 f.property).2).eventually
      (gt_mem_nhds hpos)
  obtain ⟨N, hN, hleast⟩ := Int.exists_least_of_bdd (P := fun n ↦ ‖a n‖ = ‖a n₀‖)
    ⟨B, fun n hn ↦ not_lt.1 fun h ↦ (hB n h.le).ne hn⟩ ⟨n₀, rfl⟩
  refine ⟨N, norm_pos_iff.1 (hN ▸ hpos), le_antisymm (laurentGaussNorm_le fun n ↦ ?_)
    (norm_coe_apply_le_laurentGaussNorm f N), fun n hn ↦ ?_⟩
  · simpa [hN] using hmax n
  · refine hϖ.norm_le_mul_of_norm_lt (lt_of_le_of_ne (hN ▸ hmax n) fun h ↦ ?_)
    exact (hleast n (h.trans hN)).not_gt hn

/-- **The Gauss norm is multiplicative** on the Amice ring over a discretely valued field:
`|fg| = |f| |g|`. -/
theorem laurentGaussNorm_mul (f g : AmiceRing K) :
    laurentGaussNorm 1 ((f * g : AmiceRing K) : ℤ → K) =
      laurentGaussNorm 1 (f : ℤ → K) * laurentGaussNorm 1 (g : ℤ → K) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  obtain ⟨N, hN₀, hfN, hNlt⟩ := exists_laurentGaussNorm_eq hϖ hf
  obtain ⟨L, hL₀, hgL, hLlt⟩ := exists_laurentGaussNorm_eq hϖ hg
  set a : ℤ → K := (f : ℤ → K)
  set b : ℤ → K := (g : ℤ → K)
  have ha (n : ℤ) : ‖a n‖ ≤ ‖a N‖ := hfN ▸ norm_coe_apply_le_laurentGaussNorm f n
  have hb (n : ℤ) : ‖b n‖ ≤ ‖b L‖ := hgL ▸ norm_coe_apply_le_laurentGaussNorm g n
  refine le_antisymm ?_ ?_
  · rw [coe_mul]
    exact laurentGaussNorm_addRingConvolution_le one_pos
      (bddAbove_of_mem_amiceCoeff f.property) (bddAbove_of_mem_amiceCoeff g.property)
  rw [hfN, hgL]
  -- The coefficient of `t^(N + L)` is `a_N b_L` plus terms of norm at most `‖ϖ‖ ‖a_N‖ ‖b_L‖`.
  refine le_of_eq_of_le ?_ (norm_coe_apply_le_laurentGaussNorm (f * g) (N + L))
  have hs := hasSum_coeff_mul f g (N + L)
  rw [← hs.tsum_eq, hs.summable.tsum_eq_add_tsum_ite L, add_sub_cancel_right]
  have hpos : 0 < ‖a N‖ * ‖b L‖ := mul_pos (norm_pos_iff.2 hN₀) (norm_pos_iff.2 hL₀)
  have hrest : ‖∑' y, if y = L then (0 : K) else a (N + L - y) * b y‖ ≤
      ‖ϖ‖ * (‖a N‖ * ‖b L‖) := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
      (mul_nonneg (norm_nonneg _) hpos.le) fun y ↦ ?_
    split_ifs with hy
    · simpa using mul_nonneg (norm_nonneg ϖ) hpos.le
    rw [norm_mul]
    rcases lt_or_gt_of_ne hy with hy | hy
    · calc ‖a (N + L - y)‖ * ‖b y‖ ≤ ‖a N‖ * (‖ϖ‖ * ‖b L‖) :=
            mul_le_mul (ha _) (hLlt y hy) (norm_nonneg _) (norm_nonneg _)
        _ = ‖ϖ‖ * (‖a N‖ * ‖b L‖) := by ring
    · calc ‖a (N + L - y)‖ * ‖b y‖ ≤ (‖ϖ‖ * ‖a N‖) * ‖b L‖ :=
            mul_le_mul (hNlt _ (by omega)) (hb y) (norm_nonneg _)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = ‖ϖ‖ * (‖a N‖ * ‖b L‖) := by ring
  have hlt : ‖∑' y, if y = L then (0 : K) else a (N + L - y) * b y‖ < ‖a N * b L‖ := by
    rw [norm_mul]
    exact hrest.trans_lt (mul_lt_of_lt_one_left hpos (Valued.integer.norm_irreducible_lt_one hϖ))
  have h := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne'
  rw [max_eq_left hlt.le, norm_mul] at h
  exact h.symm

omit [IsDiscreteValuationRing 𝒪[K]] in
/-- A power series over `𝒪[K]` with constant coefficient `1` gives, through its coefficient family,
a unit `g⁺` of the Amice ring with an inverse `v` whose Gauss norm is at most `1`. -/
private theorem exists_mul_eq_one_of_constantCoeff_eq_one {P : 𝒪[K]⟦X⟧}
    (hP : PowerSeries.constantCoeff P = 1) :
    ∃ v : AmiceRing K, laurentGaussNorm 1 (v : ℤ → K) ≤ 1 ∧
      (⟨(PowerSeries.map 𝒪[K].subtype P : K⸨X⸩).coeff, coeff_coe_mem_amiceCoeff fun k ↦ by
        simpa using Valued.integer.mem_iff.1 (PowerSeries.coeff k P).property⟩ :
          AmiceRing K) * v = 1 := by
  obtain ⟨Q, hQ⟩ := (PowerSeries.isUnit_iff_constantCoeff.2 (hP ▸ isUnit_one)).exists_right_inv
  have hQ₁ (k : ℕ) : ‖PowerSeries.coeff k (PowerSeries.map 𝒪[K].subtype Q)‖ ≤ 1 := by
    simpa using Valued.integer.mem_iff.1 (PowerSeries.coeff k Q).property
  refine ⟨⟨_, coeff_coe_mem_amiceCoeff hQ₁⟩, laurentGaussNorm_le fun n ↦ ?_, ext fun n ↦ ?_⟩
  · simpa using norm_coeff_coe_le_one hQ₁ n
  · rw [coe_mul, ← coeff_coe_mul_eq_addRingConvolution, ← map_mul, hQ, map_one]
    simp [HahnSeries.coeff_one, Pi.single_apply]

/-- Nonzero elements of the Amice ring over a complete discretely valued field are units. -/
private theorem isUnit_of_ne_zero {f : AmiceRing K} (hf : f ≠ 0) : IsUnit f := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  obtain ⟨N, hN₀, hfN, hNlt⟩ := exists_laurentGaussNorm_eq hϖ hf
  set a : ℤ → K := (f : ℤ → K)
  -- Normalise to `g = a_N⁻¹ t⁻ᴺ f`, with `g₀ = 1`, coefficients in the unit ball, and those of
  -- negative degree of norm at most `‖ϖ‖`.
  set g : AmiceRing K := monomial (-N) (a N)⁻¹ * f
  suffices IsUnit g from (IsUnit.mul_iff.1 this).2
  have hg (n : ℤ) : (g : ℤ → K) n = (a N)⁻¹ * a (n + N) := by
    rw [coe_monomial_mul_apply, sub_neg_eq_add]
  have hg₁ (n : ℤ) : ‖(g : ℤ → K) n‖ ≤ 1 := by
    rw [hg, norm_mul, norm_inv, inv_mul_le_one₀ (norm_pos_iff.2 hN₀), ← hfN]
    exact norm_coe_apply_le_laurentGaussNorm f _
  have hg₀ : (g : ℤ → K) 0 = 1 := by rw [hg, zero_add, inv_mul_cancel₀ hN₀]
  -- The part `g⁺` of nonnegative degree is a unit with inverse `v` of Gauss norm at most `1`.
  let P : 𝒪[K]⟦X⟧ := PowerSeries.mk fun k ↦ ⟨(g : ℤ → K) k, Valued.integer.mem_iff.2 (hg₁ k)⟩
  obtain ⟨v, hv, hgv⟩ := exists_mul_eq_one_of_constantCoeff_eq_one (P := P)
    (Subtype.ext (by simp [P, hg₀]))
  set gplus : AmiceRing K := ⟨_, _⟩ with hgplus
  -- The rest `g⁻ = g - g⁺` lives in negative degrees, with Gauss norm at most `‖ϖ‖`.
  have hminus : laurentGaussNorm 1 ((g - gplus : AmiceRing K) : ℤ → K) ≤ ‖ϖ‖ := by
    refine laurentGaussNorm_le fun n ↦ ?_
    simp only [one_zpow, mul_one, Submodule.coe_sub, Pi.sub_apply, hgplus]
    rcases lt_or_ge n 0 with hn | hn
    · simp only [PowerSeries.coeff_coe, hn, ite_true, sub_zero]
      rw [hg, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hN₀), mul_comm]
      exact hNlt _ (by omega)
    · lift n to ℕ using hn
      simp [P]
  have hw : laurentGaussNorm 1 ((-(v * (g - gplus)) : AmiceRing K) : ℤ → K) < 1 := by
    rw [Submodule.coe_neg, laurentGaussNorm_neg, coe_mul]
    refine (laurentGaussNorm_addRingConvolution_le one_pos (bddAbove_of_mem_amiceCoeff v.property)
      (bddAbove_of_mem_amiceCoeff (g - gplus).property)).trans_lt ?_
    calc _ ≤ 1 * ‖ϖ‖ := mul_le_mul hv hminus (laurentGaussNorm_nonneg _ _) zero_le_one
      _ < 1 := by simpa using Valued.integer.norm_irreducible_lt_one hϖ
  have hdecomp : g = gplus * (1 - -(v * (g - gplus))) := by
    linear_combination (gplus - g) * hgv
  rw [hdecomp]
  exact (IsUnit.of_mul_eq_one v hgv).mul (isUnit_one_sub hw)

/-- **The Amice ring over a complete discretely valued field is a field.** -/
theorem isField : IsField (AmiceRing K) where
  exists_pair_ne := ⟨0, 1, fun h ↦ by
    simpa using congr_arg (fun f : AmiceRing K ↦ (f : ℤ → K) 0) h⟩
  mul_comm := mul_comm
  mul_inv_cancel hf := (isUnit_of_ne_zero hf).exists_right_inv

/-- The field structure of the Amice ring over a complete discretely valued field. Its actions of
`ℚ≥0` and `ℚ` are the coefficientwise ones, which the Amice ring has as a submodule of `ℤ → K`. -/
noncomputable instance instField : Field (AmiceRing K) where
  __ := isField.toField
  nnqsmul := (· • ·)
  qsmul := (· • ·)
  nnqsmul_def q f := by
    let : Field (AmiceRing K) := isField.toField
    rw [← map_nnratCast (algebraMap K (AmiceRing K)), ← Algebra.smul_def]
    ext n
    simp [NNRat.smul_def]
  qsmul_def q f := by
    let : Field (AmiceRing K) := isField.toField
    rw [← map_ratCast (algebraMap K (AmiceRing K)), ← Algebra.smul_def]
    ext n
    simp [Rat.smul_def]

variable (K) in
/-- **The valuation ring `O_E` of the Amice field**: the elements of the Amice ring over a complete
discretely valued field with all coefficients in the closed unit ball. As a subring it is
`IsConvolutionRing.integral (amiceCoeff K)`. -/
noncomputable def valuationSubring : ValuationSubring (AmiceRing K) where
  toSubring := integral (amiceCoeff K)
  mem_or_inv_mem' f := by
    simp only [Subring.mem_carrier, mem_integral]
    have hint (g : AmiceRing K) (hg : laurentGaussNorm 1 (g : ℤ → K) ≤ 1) :
        ∀ n, ‖(g : ℤ → K) n‖ ≤ 1 :=
      fun n ↦ (norm_coe_apply_le_laurentGaussNorm g n).trans hg
    rcases eq_or_ne f 0 with rfl | hf
    · exact .inl (hint 0 (by simp))
    -- `|f| |f⁻¹| = |1| = 1`, so one of the two Gauss norms is at most `1`.
    have h := laurentGaussNorm_mul f f⁻¹
    rw [mul_inv_cancel₀ hf, coe_one, laurentGaussNorm_single zero_le_one, norm_one, one_zpow,
      mul_one] at h
    rcases le_total (laurentGaussNorm 1 (f : ℤ → K)) 1 with h₁ | h₁
    · exact .inl (hint f h₁)
    · refine .inr (hint f⁻¹ ?_)
      nlinarith [laurentGaussNorm_nonneg 1 ((f⁻¹ : AmiceRing K) : ℤ → K)]

@[simp]
theorem mem_valuationSubring {f : AmiceRing K} :
    f ∈ valuationSubring K ↔ ∀ n, ‖(f : ℤ → K) n‖ ≤ 1 :=
  mem_integral

theorem toSubring_valuationSubring :
    (valuationSubring K).toSubring = integral (amiceCoeff K) :=
  (rfl)

end Field

end AmiceRing

end TauCeti
