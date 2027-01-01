/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Boundary

import Mathlib.Analysis.SpecialFunctions.Log.Base
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Algebra.Order.Field.Power
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.Ultra.Mul
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.LinearAlgebra.Matrix.Defs
import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.PositiveTwist
import TauCeti.Topology.MetricSpace.Ultra.Completion

/-!
# Invertible matrices of Frobenius-invariant vectors on the fundamental annulus

Let `B_[r,s]` be the interval ring of an `O`-algebra `A` with `π = 0` and a power-multiplicative
ring seminorm `f` (`TauCeti.RamifiedWittVector.IntervalRing`), that is, the ring of functions on the
relative period annulus with exponents in `[r, s]`, and let `q` be the cardinality of the residue
field of `O`. The closed annulus with exponents in `[r, q r]` is a fundamental domain for the
Frobenius. Let `ρ, φ : B_[r,q r] → B_[r,r]` be the restriction to the inner boundary circle and the
Frobenius on the outer one (`TauCeti.RamifiedWittVector.boundaryRestrict`,
`TauCeti.RamifiedWittVector.boundaryFrobenius`).

An invertible matrix `U` defines a Frobenius `F x = U φ(x)` on vectors, and the twist by `n`
replaces `F` by `π ^ (-n) F`. A vector over the fundamental annulus is invariant under the twisted
Frobenius if `π ^ (-n) ρ(U) φ(x) = ρ(x)`. The map `φ` is not an endomorphism of `B_[r,q r]`, so the
powers of `F` need not be defined on vectors over the fundamental annulus. This file assumes that
the seven powers `F ^ m` with `-3 ≤ m ≤ 3` of the identity matrix are: there are matrices
`G₀, …, G₆` over `B_[r,q r]` with `G₃ = 1` and `ρ(U) φ(Gᵢ) = ρ(Gᵢ₊₁)` for `i < 6`. For an invertible
matrix over the Robba ring, such matrices exist on the punctured disc with exponents in `(0, q r]`
for some `r`, because all seven powers are defined on a common disc; see
`TauCeti.RingTheory.WittVector.Ramified.RobbaRing.GlobalGeneration`.

Under this assumption there are many invariant vectors for large `n`: if `A` contains a
pseudouniformizer `ϖ` which is multiplicative for `f`, and if `b < q a`, then there is a square
matrix of invariant vectors which is invertible on the annulus with exponents in `[a, b]`. The
condition `b < q a` excludes the whole fundamental annulus, but two such annuli cover it.

## Proof

The sum of `π ^ (-m n) F ^ m (y)` over all integers `m` is invariant, if it converges. Let
`y = [β] e` for a power `β` of `ϖ` and a standard basis vector `e`. The terms are

`π ^ (-m n) [β ^ (q ^ m)] F ^ m (e)`.

If the exponent of `β` is chosen in a suitable interval, whose length grows linearly in `n`, then on
the annulus with exponents in `[a, b]` all terms with `m ≠ 0` are much smaller than `[β]`. So the
matrix of these sums is close to `[β]` times the identity matrix, and it is invertible there.

The powers `F ^ m (e)` are only given on the fundamental annulus for `-3 ≤ m ≤ 3`. So
the sum is taken over `-3 ≤ m < 3`, and then it is invariant up to an error term with two summands,
for `m = -3` and `m = 3`. This error is removed by solving the Frobenius equation for the twist
(`TauCeti.RamifiedWittVector.exists_forall_mul_map_boundaryFrobenius_sub_eq_norm_le`). The solution
is small on `[a, b]`, because the error is small on the inner boundary circle and the bound for the
solution does not depend on `n`. In the formulas below, the summation index is `i = m + 3`.

## Main results

* `TauCeti.RamifiedWittVector.exists_forall_isUnit_map_intervalRingRestrict`: matrices of invariant
  vectors that are invertible on an annulus with exponents in `[a, b]`, where `b < q a`.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Proposition 6.2.4, for the generation by invariant vectors after a positive twist.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Theorem II.2.6, for the corresponding statement on the relative curve.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing
open scoped Matrix

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c r : ℝ}
  {hpow : IsPowMul f} {hπ : algebraMap O A π = 0} {hc : c ∈ Set.Ioo 0 1} {hr : 0 < r}

local notation "q" => Nat.card (ResidueField O)

/-- The functions on the circle with exponent `r`. -/
local notation "B₀" => IntervalRing hpow hπ hc hr hr

/-- The functions on the fundamental annulus with exponents in `[r, q r]`. -/
local notation "B₁" => IntervalRing hpow hπ hc hr
  (mul_pos (Iff.mpr Nat.cast_pos Nat.card_pos) hr : 0 < (q : ℝ) * r)

/-- The restriction to the inner boundary circle. -/
local notation "ρ" => boundaryRestrict hpow hπ hc hr

/-- The Frobenius from the outer to the inner boundary circle. -/
local notation "φ" => boundaryFrobenius hpow hπ hc hr

/-- The uniformizer `π` on the boundary circle. -/
local notation "u₀" => intervalRingUniformizer hpow hπ hc hr hr

/-- The monomial `πⁱ [a]` on the fundamental annulus. -/
local notation "t₁" => teichmullerMonomial hpow hπ hc hr
  (mul_pos (Iff.mpr Nat.cast_pos Nat.card_pos) hr : 0 < (q : ℝ) * r)

/-! ### Estimates for the exponents -/

/-- The exponent of `[β]⁻¹ π ^ (-m n) [β ^ (Q ^ m)]` on a circle, where `T` is the exponent of
`[β]`, is at least `κ` for every `m ≠ 0`. -/
private theorem le_exponent {Q T n κ : ℝ} (hQ : 1 < Q) (hT : 0 ≤ T) (hκ : 0 ≤ κ)
    (h₁ : n + κ ≤ T * (Q - 1)) (h₂ : T * (1 - Q⁻¹) ≤ n - κ) {m : ℤ} (hm : m ≠ 0) :
    κ ≤ T * (Q ^ m - 1) - m * n := by
  -- Bernoulli's inequality for the bases `Q` and `Q⁻¹`.
  have hpos := mul_le_mul_of_nonneg_left (one_add_mul_sub_le_zpow (one_pos.trans hQ) m) hT
  have hneg := mul_le_mul_of_nonneg_left
    (one_add_mul_sub_le_zpow (inv_pos.2 (one_pos.trans hQ)) (-m)) hT
  rw [inv_zpow', neg_neg] at hneg
  push_cast at hneg
  rcases hm.lt_or_gt with hm | hm
  · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
    nlinarith
  · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith

/-- For large `n`, the exponent `T` of `[β]` can be chosen such that the estimates of `le_exponent`
hold on all circles with exponents in `[a, b]`, if `b < Q a`. -/
private theorem exists_forall_exists_exponent {Q L a b κ : ℝ} (hQ : 1 < Q) (hL : 0 < L)
    (ha : 0 < a) (hb : 0 < b) (hba : b < Q * a) :
    ∃ N : ℕ, ∀ n : ℝ, N ≤ n → ∃ k : ℕ,
      n + κ ≤ L * k * a * (Q - 1) ∧ L * k * b * (1 - Q⁻¹) ≤ n - κ := by
  have hQ0 : 0 < Q := one_pos.trans hQ
  have _ : 0 < Q - 1 := sub_pos.2 hQ
  have _ : 0 < 1 - Q⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hQ)
  -- The admissible exponents `L k` form the interval from `(n + κ) x` to `(n - κ) y`, whose length
  -- grows linearly in `n` because `x < y`.
  set x := (a * (Q - 1))⁻¹
  set y := (b * (1 - Q⁻¹))⁻¹
  have hxy : x < y := by
    refine inv_strictAnti₀ (by positivity) ?_
    have : b * (1 - Q⁻¹) = b / Q * (Q - 1) := by field_simp
    rw [this]
    gcongr
    exact (div_lt_iff₀' hQ0).2 hba
  obtain ⟨N, hN⟩ := exists_forall_exists_natCast_mul_mem_Icc hxy (by positivity : 0 < y) hL
    (κ * x) (-(κ * y))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨k, hk₁, hk₂⟩ := hN n hn
  rw [← add_mul, mul_comm (k : ℝ)] at hk₁
  rw [← sub_eq_add_neg, ← sub_mul, mul_comm (k : ℝ)] at hk₂
  refine ⟨k, ?_, ?_⟩
  · rw [mul_assoc]
    exact (mul_inv_le_iff₀ (by positivity)).1 hk₁
  · rw [mul_assoc]
    exact (le_mul_inv_iff₀ (by positivity)).1 hk₂

/-- The estimates for the correction term, for the exponent `τ` of `[β]`. -/
private theorem le_exponent_remainder {Q τ n κ a b r : ℝ} (hQ : 2 ≤ Q) (hτ : 0 ≤ τ) (hκ : 0 ≤ κ)
    (ha : 0 < a) (hb : 0 < b) (haq : a ≤ Q * r) (hbq : b ≤ Q * r)
    (h₁ : n + κ ≤ τ * a * (Q - 1)) (h₂ : τ * b * (1 - Q⁻¹) ≤ n - κ) :
    κ ≤ 3 * n - τ * b ∧ κ ≤ τ * (Q ^ 3 * r) - τ * b - 3 * n := by
  have hQ2 : Q⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos hQ
  have hτb : 0 ≤ τ * b := by positivity
  have hτa : τ * a ≤ τ * (Q * r) := by gcongr
  have hτb' : τ * b ≤ τ * (Q * r) := by gcongr
  refine ⟨by nlinarith, ?_⟩
  have h₃ : 3 * (τ * a * (Q - 1)) ≤ (Q + 1) * (τ * (Q * r) * (Q - 1)) := by
    have : 0 ≤ Q - 1 := by linarith
    gcongr
    linarith
  nlinarith

/-! ### Matrices of invariant vectors -/

variable {κ : Type*} [Fintype κ]

open scoped Matrix.Norms.Elementwise

/-- The sum of the terms `Wᵢ = π ^ (-(i - 3) n) [x ^ (qⁱ)] Gᵢ` for `i < 6`, corrected by a solution
`X` of the Frobenius equation, is invariant under the twisted Frobenius, which maps `Wᵢ` to
`Wᵢ₊₁`. -/
private theorem zpow_smul_mul_map_sum_add_eq {U : Matrix κ κ B₁} {G : ℕ → Matrix κ κ B₁}
    (hG : ∀ i < 6, U.map ρ * (G i).map φ = (G (i + 1)).map ρ) (n : ℤ) (x : A) {X : Matrix κ κ B₁}
    (hX : u₀ ^ (-n) • (U.map ρ * X.map φ) - X.map ρ =
      (t₁ (3 * n) x • G 0).map ρ - (t₁ (-(3 * n)) (x ^ q ^ 6) • G 6).map ρ) :
    u₀ ^ (-n) • (U.map ρ *
        (∑ i ∈ Finset.range 6, t₁ ((3 - i) * n) (x ^ q ^ i) • G i + X).map φ) =
      (∑ i ∈ Finset.range 6, t₁ ((3 - i) * n) (x ^ q ^ i) • G i + X).map ρ := by
  let W (i : ℕ) : Matrix κ κ B₁ := t₁ ((3 - i) * n) (x ^ q ^ i) • G i
  have hmap (g : B₁ →ₐ[O] B₀) (a : B₁) (M : Matrix κ κ B₁) : (a • M).map g = g a • M.map g :=
    Matrix.map_smul' g a M (map_mul g)
  have hW (i : ℕ) (hi : i < 6) : u₀ ^ (-n) • (U.map ρ * (W i).map φ) = (W (i + 1)).map ρ := by
    simp only [W, hmap, Matrix.mul_smul, hG i hi, boundaryFrobenius_teichmullerMonomial,
      boundaryRestrict_teichmullerMonomial, Units.smul_def, smul_smul,
      intervalRingUniformizer_zpow_mul_teichmullerMonomial, ← pow_mul, ← pow_succ]
    congr 2
    push_cast
    ring
  have hsum (g : B₁ →ₐ[O] B₀) :
      (∑ i ∈ Finset.range 6, W i + X).map g = ∑ i ∈ Finset.range 6, (W i).map g + X.map g := by
    simp only [W, hmap, Matrix.map_add _ (map_add g), Matrix.map_sum_smul]
  have htel := Finset.sum_range_sub (fun i ↦ (W i).map ρ) 6
  have h₀ : W 0 = t₁ (3 * n) x • G 0 := by simp [W]
  have h₆ : W 6 = t₁ (-(3 * n)) (x ^ q ^ 6) • G 6 := by
    simp only [W]
    congr 2
    push_cast
    ring
  rw [Finset.sum_sub_distrib, ← Finset.sum_congr rfl fun i hi ↦ hW i (Finset.mem_range.1 hi),
    sub_eq_iff_eq_add] at htel
  rw [← h₀, ← h₆, sub_eq_iff_eq_add] at hX
  -- The terms of the sum in the goal are `W i`, by the definition of the local function `W`.
  change u₀ ^ (-n) • (U.map ρ * (∑ i ∈ Finset.range 6, W i + X).map φ) =
    (∑ i ∈ Finset.range 6, W i + X).map ρ
  rw [hsum, hsum, Matrix.mul_add, smul_add, Finset.mul_sum, Finset.smul_sum, htel,
    hX]
  abel

section Estimates

variable {v : Aˣ} {L : ℝ} {k : ℕ} {n : ℤ} {μ a b : ℝ}

/-- The estimate for the terms `Wᵢ` with `i ≠ 3` on the annulus with exponents in `[a, b]`, after
division by `[β]` for `β = v ^ (k q ^ 3)`. -/
private theorem norm_teichmullerMonomial_zpow_mul_pow_le {ha : 0 < a} {hb : 0 < b}
    (hL : 0 ≤ L) (hv : ∀ j : ℤ, f ((v ^ j : Aˣ) : A) = c ^ (L * j)) (hab : a ≤ b) (hμ : 0 ≤ μ)
    (h₁ : n + μ ≤ L * (k * q ^ 3) * a * (q - 1))
    (h₂ : L * (k * q ^ 3) * b * (1 - (q : ℝ)⁻¹) ≤ n - μ) {i : ℕ} (hi : i ≠ 3) :
    ‖teichmullerMonomial hpow hπ hc ha hb ((3 - i) * n)
      (((v ^ (-(k * q ^ 3) : ℤ) : Aˣ) : A) * ((v ^ k : Aˣ) : A) ^ q ^ i)‖ ≤ c ^ μ := by
  have hq : (1 : ℝ) < q := Nat.one_lt_cast.2 Finite.one_lt_card
  have hq0 : (0 : ℝ) < q := one_pos.trans hq
  have _ : 0 ≤ (q : ℝ) - 1 := by linarith
  have hq₂ : 0 ≤ 1 - (q : ℝ)⁻¹ := by have := inv_le_one_of_one_le₀ hq.le; linarith
  have hx : ((v ^ (-(k * q ^ 3) : ℤ) : Aˣ) : A) * ((v ^ k : Aˣ) : A) ^ q ^ i =
      ((v ^ (-(k * q ^ 3) + k * q ^ i : ℤ) : Aˣ) : A) := by
    rw [zpow_add, Units.val_mul]
    norm_cast
    rw [pow_mul]
  have hexp (s : ℝ) : ((((3 - i) * n : ℤ)) : ℝ) + L * ((-(k * q ^ 3) + k * q ^ i : ℤ) : ℝ) * s =
      L * (k * q ^ 3) * s * ((q : ℝ) ^ (i - 3 : ℤ) - 1) - ((i - 3 : ℤ) : ℝ) * n := by
    rw [zpow_sub₀ hq0.ne', zpow_natCast]
    push_cast
    field_simp
    ring
  have _ : 0 ≤ L * (k * (q : ℝ) ^ 3) := by positivity
  have hi' : (i - 3 : ℤ) ≠ 0 := by omega
  refine norm_teichmullerMonomial_le_rpow (by rw [hx, hv]) ?_ ?_ <;> rw [hexp]
  · exact le_exponent hq (by positivity) hμ h₁ (h₂.trans' (by gcongr)) hi'
  · exact le_exponent hq (by positivity) hμ (h₁.trans (by gcongr)) h₂ hi'

/-- The estimate for the correction term `X` on the annulus with exponents in `[a, b]`, after
division by `[β]` for `β = v ^ (k q ^ 3)`. -/
private theorem norm_teichmullerMonomial_zpow_smul_map_le {ha : 0 < a} {hb : 0 < b}
    (hL : 0 ≤ L) (hv : ∀ j : ℤ, f ((v ^ j : Aˣ) : A) = c ^ (L * j)) (hra : r ≤ a) (hab : a ≤ b)
    (hbq : b ≤ q * r) (hμ : 0 ≤ μ) (h₁ : n + μ ≤ L * (k * q ^ 3) * a * (q - 1))
    (h₂ : L * (k * q ^ 3) * b * (1 - (q : ℝ)⁻¹) ≤ n - μ) {G₀ G₆ X : Matrix κ κ B₁} {K C : ℝ}
    (hC : 0 ≤ C) (hG₀ : ‖G₀‖ ≤ K) (hG₆ : ‖G₆‖ ≤ K)
    (hX : ‖X‖ ≤ C * ‖(t₁ (3 * n) ((v ^ k : Aˣ) : A) • G₀).map ρ -
      (t₁ (-(3 * n)) (((v ^ k : Aˣ) : A) ^ q ^ 6) • G₆).map ρ‖) :
    ‖teichmullerMonomial hpow hπ hc ha hb 0 ((v ^ (-(k * q ^ 3) : ℤ) : Aˣ) : A) •
      X.map (intervalRingRestrict hpow hπ hc hr _ hra hab hbq)‖ ≤ c ^ μ * (C * K) := by
  have hc0 := hc.1
  have hτ : 0 ≤ L * (k * (q : ℝ) ^ 3) := by positivity
  have _ : 0 ≤ K := (norm_nonneg _).trans hG₀
  have hx (i : ℕ) : f (((v ^ k : Aˣ) : A) ^ i) = c ^ (L * (k * i)) := by
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, ← zpow_natCast, hv]
    norm_cast
  obtain ⟨h₃, h₄⟩ := le_exponent_remainder (by exact_mod_cast Finite.one_lt_card) hτ hμ ha hb
    (hab.trans hbq) hbq h₁ h₂
  have hρ {i : ℤ} {y : A} {M : Matrix κ κ B₁} (hM : ‖M‖ ≤ K)
      (hy : ‖teichmullerMonomial hpow hπ hc hr hr i y‖ ≤ c ^ (μ + L * (k * q ^ 3) * b)) :
      ‖(t₁ i y • M).map ρ‖ ≤ c ^ (μ + L * (k * q ^ 3) * b) * K := by
    rw [Matrix.map_smul' _ _ _ (map_mul _), boundaryRestrict_teichmullerMonomial]
    refine (norm_smul_le _ _).trans (mul_le_mul hy ?_ (norm_nonneg _) (by positivity))
    exact (M.norm_map_le_mul_norm ρ zero_le_one (by
      simpa using norm_boundaryRestrict_le)).trans ((one_mul _).trans_le hM)
  have hβ : ‖teichmullerMonomial hpow hπ hc ha hb 0 ((v ^ (-(k * q ^ 3) : ℤ) : Aˣ) : A)‖ ≤
      c ^ (-(L * (k * q ^ 3) * b)) := by
    refine norm_teichmullerMonomial_le_rpow (hv _).le ?_ (le_of_eq (by push_cast; ring))
    push_cast
    nlinarith
  have hXK : ‖X‖ ≤ C * (c ^ (μ + L * (k * q ^ 3) * b) * K) := by
    refine hX.trans (mul_le_mul_of_nonneg_left
      ((IsUltrametricDist.norm_sub_le_max _ _).trans (max_le ?_ ?_)) hC)
    · refine hρ hG₀ (norm_teichmullerMonomial_le_rpow (by simpa using (hx 1).le) ?_ ?_) <;>
      · push_cast
        have : 0 ≤ L * k * r := by positivity
        linarith
    · refine hρ hG₆ (norm_teichmullerMonomial_le_rpow (hx _).le ?_ ?_) <;>
      · push_cast
        linarith
  refine (norm_smul_le _ _).trans ((mul_le_mul hβ ((X.norm_map_le_mul_norm _ zero_le_one
    (by simpa using norm_intervalRingRestrict_le _ _ _)).trans ((one_mul _).trans_le hXK))
    (norm_nonneg _) (by positivity)).trans_eq ?_)
  rw [Real.rpow_add hc0, Real.rpow_neg hc0.le]
  have := Real.rpow_pos_of_pos hc0 (L * (k * q ^ 3) * b)
  field_simp

/-- After division by `[β]`, for `β = v ^ (k q ^ 3)`, the corrected sum of the terms `Wᵢ` is close
to the identity matrix on the annulus with exponents in `[a, b]`. -/
private theorem isUnit_map_sum_add [DecidableEq κ]
    (hL : 0 ≤ L) (hv : ∀ j : ℤ, f ((v ^ j : Aˣ) : A) = c ^ (L * j)) (hra : r ≤ a) (hab : a ≤ b)
    (hbq : b ≤ q * r) (hμ : 0 ≤ μ) (h₁ : n + μ ≤ L * (k * q ^ 3) * a * (q - 1))
    (h₂ : L * (k * q ^ 3) * b * (1 - (q : ℝ)⁻¹) ≤ n - μ) {G : ℕ → Matrix κ κ B₁} (hG3 : G 3 = 1)
    {X : Matrix κ κ B₁} {K C : ℝ} (hC : 0 ≤ C) (hG : ∀ i < 7, ‖G i‖ ≤ K)
    (hK : c ^ μ * K < 1) (hCK : c ^ μ * (C * K) < 1)
    (hX : ‖X‖ ≤ C * ‖(t₁ (3 * n) ((v ^ k : Aˣ) : A) • G 0).map ρ -
      (t₁ (-(3 * n)) (((v ^ k : Aˣ) : A) ^ q ^ 6) • G 6).map ρ‖) :
    IsUnit ((∑ i ∈ Finset.range 6, t₁ ((3 - i) * n) (((v ^ k : Aˣ) : A) ^ q ^ i) • G i + X).map
      (intervalRingRestrict hpow hπ hc hr _ hra hab hbq)) := by
  have ha := hr.trans_le hra
  have hb := ha.trans_le hab
  set res := intervalRingRestrict hpow hπ hc hr _ hra hab hbq
  let T := teichmullerMonomial hpow hπ hc ha hb
  let β := ((v ^ (-(k * q ^ 3) : ℤ) : Aˣ) : A)
  let x := ((v ^ k : Aˣ) : A)
  let _ : NormedRing (Matrix κ κ (IntervalRing hpow hπ hc ha hb)) := Matrix.elementwiseNormedRing
  have : CompleteSpace (Matrix κ κ (IntervalRing hpow hπ hc ha hb)) :=
    Matrix.elementwiseCompleteSpace
  -- The term with `i = 3` gives the identity matrix.
  have hP : T 0 β • (∑ i ∈ Finset.range 6, t₁ ((3 - i) * n) (x ^ q ^ i) • G i + X).map res =
      1 - -(∑ i ∈ (Finset.range 6).erase 3, T ((3 - i) * n) (β * x ^ q ^ i) • (G i).map res +
        T 0 β • X.map res) := by
    have hsum : (∑ i ∈ Finset.range 6, t₁ ((3 - i) * n) (x ^ q ^ i) • G i + X).map res =
        ∑ i ∈ Finset.range 6, T ((3 - i) * n) (x ^ q ^ i) • (G i).map res + X.map res := by
      simp only [Matrix.map_add _ (map_add res), Matrix.map_sum_smul, res, T,
        intervalRingRestrict_teichmullerMonomial]
    have hβ : β * x ^ q ^ 3 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← pow_mul, ← zpow_natCast, ← zpow_add]
      simp
    have h3 : T ((3 - (3 : ℕ)) * n) (β * x ^ q ^ 3) • (G 3).map res = 1 := by
      simp [hβ, hG3, T]
    rw [hsum, smul_add, Finset.smul_sum, sub_neg_eq_add, ← add_assoc, ← h3,
      Finset.add_sum_erase _ (fun i : ℕ ↦ T ((3 - i) * n) (β * x ^ q ^ i) • (G i).map res)
        (by simp : 3 ∈ Finset.range 6)]
    simp only [smul_smul, T, teichmullerMonomial_mul_teichmullerMonomial, zero_add]
  have hlt : ‖-(∑ i ∈ (Finset.range 6).erase 3, T ((3 - i) * n) (β * x ^ q ^ i) • (G i).map res +
      T 0 β • X.map res)‖ < 1 := by
    rw [norm_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_
      ((norm_teichmullerMonomial_zpow_smul_map_le hL hv hra hab hbq hμ h₁ h₂ hC (hG 0 (by simp))
        (hG 6 (by simp)) hX).trans_lt hCK))
    refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (C := c ^ μ * K) ?_ fun i hi ↦ ?_).trans_lt hK
    · exact mul_nonneg (Real.rpow_nonneg hc.1.le _) ((norm_nonneg _).trans (hG 0 (by simp)))
    rw [Finset.mem_erase, Finset.mem_range] at hi
    refine (norm_smul_le _ _).trans (mul_le_mul
      (norm_teichmullerMonomial_zpow_mul_pow_le hL hv hab hμ h₁ h₂ hi.1) ?_ (norm_nonneg _)
      (Real.rpow_nonneg hc.1.le _))
    exact ((G i).norm_map_le_mul_norm _ zero_le_one (by
      simpa using norm_intervalRingRestrict_le _ _ _)).trans
        ((one_mul _).trans_le (hG i (by omega)))
  have hunit := isUnit_one_sub_of_norm_lt_one hlt
  rw [← hP] at hunit
  obtain ⟨M, hM⟩ := hunit.exists_right_inv
  exact IsUnit.of_mul_eq_one (T 0 β • M) (by rwa [Matrix.mul_smul, ← Matrix.smul_mul])

end Estimates

/-- **Matrices of invariant vectors that are invertible on an annulus.** Let `G 0, …, G 6` be
matrices over the fundamental annulus with `G 3 = 1` and `ρ(U) φ(G i) = ρ(G (i + 1))`: these are the
images of the identity matrix under the powers of the Frobenius `U φ` with exponents from `-3` to
`3`, if all of them are defined on the fundamental annulus. Let `A` contain a pseudouniformizer `ϖ`
which is multiplicative for `f`, and let `[a, b]` be a subinterval of `[r, q r]` with `b < q a`. For
all sufficiently large `n` there is a matrix `P` over the fundamental annulus whose columns are
invariant under the twisted Frobenius `π ^ (-n) U φ`, and which is invertible on the annulus with
exponents in `[a, b]`. -/
theorem exists_forall_isUnit_map_intervalRingRestrict [DecidableEq κ] {U : Matrix κ κ B₁}
    {G : ℕ → Matrix κ κ B₁} (hG3 : G 3 = 1)
    (hG : ∀ i < 6, U.map ρ * (G i).map φ = (G (i + 1)).map ρ) {ϖ : A} (hϖ : IsUnit ϖ)
    (hmul : ∀ x, f (ϖ * x) = f ϖ * f x) (hϖ1 : f ϖ < 1) {a b : ℝ} (hra : r ≤ a)
    (hab : a ≤ b) (hbq : b ≤ q * r) (hba : b < q * a) :
    ∃ N : ℕ, ∀ n : ℤ, N ≤ n → ∃ P : Matrix κ κ B₁, u₀ ^ (-n) • (U.map ρ * P.map φ) = P.map ρ ∧
      IsUnit (P.map (intervalRingRestrict hpow hπ hc hr _ hra hab hbq)) := by
  obtain ⟨v, rfl⟩ := hϖ
  have ha := hr.trans_le hra
  have hb := ha.trans_le hab
  rcases eq_or_ne (f v) 0 with hv0 | hv0
  · have h1 : f 1 = 0 := by simpa [hv0] using hmul (v⁻¹ : Aˣ)
    have := (subsingleton_intervalRing_iff hpow hπ hc hr hr).2 h1
    have := (subsingleton_intervalRing_iff hpow hπ hc ha hb).2 h1
    exact ⟨0, fun _ _ ↦ ⟨0, Subsingleton.elim _ _, isUnit_of_subsingleton _⟩⟩
  have hU : IsUnit (U.map ρ) := .of_mul_eq_one _ ((hG 2 (by simp)).trans (by simp [hG3]))
  -- Write the seminorm of the powers of `ϖ` as powers of `c`.
  have hv0' : 0 < f v := (apply_nonneg f _).lt_of_ne' hv0
  have hL : 0 < Real.logb c (f v) := Real.logb_pos_of_base_lt_one hc.1 hc.2 hv0' hϖ1
  have hv (j : ℤ) : f ((v ^ j : Aˣ) : A) = c ^ (Real.logb c (f v) * j) := by
    have h1 : f 1 = 1 := by simpa [hv0] using hmul 1
    have h := apply_zpow_smul (f := f) (a := v) (b := Units.mk0 (f v) hv0)
      (by simpa only [Units.smul_def, smul_eq_mul, Units.val_mk0] using hmul) j 1
    simp only [Units.smul_def, smul_eq_mul, mul_one, h1, Units.val_zpow_eq_zpow_val,
      Units.val_mk0] at h
    rw [h, Real.rpow_mul hc.1.le, Real.rpow_logb hc.1 hc.2.ne hv0',
      Real.rpow_intCast]
  obtain ⟨N₁, C, hC, hX⟩ := exists_forall_mul_map_boundaryFrobenius_sub_eq_norm_le (J := κ) hU
  obtain ⟨K, hK⟩ : ∃ K, ∀ i < 7, ‖G i‖ ≤ K := ⟨∑ i ∈ Finset.range 7, ‖G i‖, fun i hi ↦
    Finset.single_le_sum (f := fun i ↦ ‖G i‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.2 hi)⟩
  -- Choose `m` such that an error of relative size `c ^ m` is smaller than all the constants.
  obtain ⟨m, hm⟩ := exists_mul_pow_lt (max K (C * K)) hc.2 one_pos
  rw [mul_comm, mul_max_of_nonneg _ _ (pow_nonneg hc.1.le m), max_lt_iff, ← Real.rpow_natCast] at hm
  obtain ⟨N₂, hN₂⟩ := exists_forall_exists_exponent (Q := q)
    (L := Real.logb c (f v) * q ^ 3) (κ := m) (Nat.one_lt_cast.2 Finite.one_lt_card)
    (mul_pos hL (pow_pos (Nat.cast_pos.2 Nat.card_pos) 3)) ha hb hba
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  push_cast at hn
  obtain ⟨k, h₁, h₂⟩ := hN₂ n (by exact_mod_cast (le_max_right _ _).trans hn)
  rw [mul_assoc (Real.logb c (f v)), mul_comm ((q : ℝ) ^ 3)] at h₁ h₂
  obtain ⟨X, hX, hX'⟩ := hX n ((le_max_left _ _).trans hn) _
  exact ⟨_, zpow_smul_mul_map_sum_add_eq hG n ((v ^ k : Aˣ) : A) hX,
    isUnit_map_sum_add hL.le hv hra hab hbq m.cast_nonneg h₁ h₂ hG3 hC hK hm.1 hm.2 hX'⟩

end TauCeti.RamifiedWittVector
