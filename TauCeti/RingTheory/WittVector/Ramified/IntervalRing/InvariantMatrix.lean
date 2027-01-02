/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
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

Let `U` be a square matrix over `B_[r,q r]`. Over the Robba ring, an invertible matrix defines the
Frobenius endomorphism `x ↦ U φ(x)` of the module of vectors. Over the fundamental annulus there is
only the boundary operator `x ↦ ρ(U) φ(x)`, which maps vectors over `B_[r,q r]` to vectors over
`B_[r,r]`, and a vector `x` is called invariant under the twist by `n` if
`π ^ (-n) ρ(U) φ(x) = ρ(x)`. The boundary operator cannot be iterated. In place of the iterates of
the identity matrix, this file assumes that there are seven matrices `G₀, …, G₆` over `B_[r,q r]`
with `G₃ = 1` which satisfy the six recurrence identities `ρ(U) φ(Gᵢ) = ρ(Gᵢ₊₁)` for `i < 6`. If `U`
comes from an invertible matrix over the Robba ring, then such matrices exist for some `r`: the
images of the identity matrix under the powers of the Frobenius endomorphism with exponents from
`-3` to `3` are defined on a common punctured disc; see
`TauCeti.RingTheory.WittVector.Ramified.RobbaRing.GlobalGeneration`.

Suppose that `A` contains a unit `ϖ` with `f ϖ < 1` and `f (ϖ x) = f ϖ * f x` for all `x`, and let
`[a, b] ⊆ [r, q r]` with `b < q a`. Then for all sufficiently large `n` there is a square matrix
over `B_[r,q r]` whose columns are invariant under the twist by `n`, and which is invertible on the
annulus with exponents in `[a, b]`. The condition `b < q a` excludes the whole fundamental annulus,
but two such annuli cover it.

## Proof

Let `x = ϖ ^ k` and `β = x ^ (q ^ 3)`, and consider the finite sum of the terms

`π ^ (-m n) [x ^ (q ^ (m + 3))] Gₘ₊₃` for `-3 ≤ m < 3`.

The term with `m = 0` is `[β]` times the identity matrix. The operator `π ^ (-n) ρ(U) φ` maps each
term to the restriction of the next one, so the sum is invariant up to an error on the boundary
circle with two summands, for `m = -3` and `m = 3`. This error is removed by adding a solution of
the Frobenius equation for the twist
(`TauCeti.RamifiedWittVector.exists_forall_mul_map_boundaryFrobenius_sub_eq_norm_le`), whose norm is
at most a constant multiple of that of the error. The constant does not depend on `n`.

If `k` is chosen in a suitable interval, whose length grows linearly in `n`, then on the annulus
with exponents in `[a, b]` the product of `[β]⁻¹` and any of the five terms with `m ≠ 0` is small.
The norm of `[β]⁻¹` on this annulus can grow with `n`, so it is not enough that the error on the
boundary circle is small. The choice of `k` bounds the error by a small multiple of the inverse of
the norm of `[β]⁻¹`. Therefore the product of `[β]⁻¹` and the correction is small as well. So
`[β]⁻¹` times the corrected sum differs from the identity matrix by a matrix of norm less than one,
and the corrected sum is invertible on this annulus. In the formulas below, the summation index is
`i = m + 3`.

## Main results

* `TauCeti.RamifiedWittVector.exists_forall_norm_smul_map_intervalRingRestrict_sub_one_lt`: for
  `ε > 0` and all large `n`, there is a matrix of invariant vectors which, multiplied by the
  Teichmüller element of a unit of `A`, differs from the identity matrix by less than `ε` on the
  annulus with exponents in `[a, b]`.
* `TauCeti.RamifiedWittVector.exists_forall_isUnit_map_intervalRingRestrict`: matrices of invariant
  vectors that are invertible on the annulus with exponents in `[a, b]`.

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

/-! ### Matrices of invariant vectors -/

variable {κ : Type*} [Fintype κ]

open scoped Matrix.Norms.Elementwise

/-- The sum of the terms `Wᵢ = π ^ (-(i - 3) n) [x ^ (qⁱ)] Gᵢ` for `i < 6`, corrected by a solution
`X` of the Frobenius equation, is invariant under the twisted Frobenius, which maps `Wᵢ` to
`Wᵢ₊₁`. -/
private theorem zpow_smul_mul_map_sum_add_eq {U : Matrix κ κ B₁} {G : Fin 7 → Matrix κ κ B₁}
    (hG : ∀ i : Fin 6, U.map ρ * (G i.castSucc).map φ = (G i.succ).map ρ) (n : ℤ) (x : A)
    {X : Matrix κ κ B₁} (hX : u₀ ^ (-n) • (U.map ρ * X.map φ) - X.map ρ =
      (t₁ (3 * n) x • G 0).map ρ - (t₁ (-(3 * n)) (x ^ q ^ 6) • G 6).map ρ) :
    u₀ ^ (-n) • (U.map ρ *
        (∑ i : Fin 6, t₁ ((3 - (i : ℕ)) * n) (x ^ q ^ (i : ℕ)) • G i.castSucc + X).map φ) =
      (∑ i : Fin 6, t₁ ((3 - (i : ℕ)) * n) (x ^ q ^ (i : ℕ)) • G i.castSucc + X).map ρ := by
  let W (i : Fin 7) : Matrix κ κ B₁ := t₁ ((3 - (i : ℕ)) * n) (x ^ q ^ (i : ℕ)) • G i
  have hmap (g : B₁ →ₐ[O] B₀) (a : B₁) (M : Matrix κ κ B₁) : (a • M).map g = g a • M.map g :=
    Matrix.map_smul' g a M (map_mul g)
  have hW (i : Fin 6) : u₀ ^ (-n) • (U.map ρ * (W i.castSucc).map φ) = (W i.succ).map ρ := by
    have hexp : -n + (3 - ((i : ℕ) : ℤ)) * n = (3 - ((i + 1 : ℕ) : ℤ)) * n := by push_cast; ring
    simp only [W, hmap, Matrix.mul_smul, hG i, boundaryFrobenius_teichmullerMonomial,
      boundaryRestrict_teichmullerMonomial, Units.smul_def, smul_smul, Fin.val_castSucc,
      Fin.val_succ, intervalRingUniformizer_zpow_mul_teichmullerMonomial, ← pow_mul, ← pow_succ,
      hexp]
  have hsum (g : B₁ →ₐ[O] B₀) : (∑ i : Fin 6, W i.castSucc + X).map g =
      ∑ i : Fin 6, (W i.castSucc).map g + X.map g := by
    simp only [W, hmap, Matrix.map_add _ (map_add g), Matrix.map_sum_smul]
  have h₀ : W 0 = t₁ (3 * n) x • G 0 := by simp [W]
  have h₆ : W 6 = t₁ (-(3 * n)) (x ^ q ^ 6) • G 6 := by
    have hexp : (3 - ((6 : ℕ) : ℤ)) * n = -(3 * n) := by push_cast; ring
    simp only [W, Fin.coe_ofNat_eq_mod, Nat.reduceMod, hexp]
  rw [← h₀, ← h₆, sub_eq_iff_eq_add] at hX
  have htel : (W 0).map ρ + ∑ i : Fin 6, (W i.succ).map ρ =
      ∑ i : Fin 6, (W i.castSucc).map ρ + (W 6).map ρ :=
    (Fin.sum_univ_succ fun i ↦ (W i).map ρ).symm.trans (Fin.sum_univ_castSucc _)
  have key : u₀ ^ (-n) • (U.map ρ * (∑ i : Fin 6, W i.castSucc + X).map φ) =
      (∑ i : Fin 6, W i.castSucc + X).map ρ := by
    rw [hsum, hsum, Matrix.mul_add, smul_add, Finset.mul_sum, Finset.smul_sum,
      Finset.sum_congr rfl fun i _ ↦ hW i, hX, eq_sub_of_add_eq' htel]
    abel
  simpa only [W, Fin.val_castSucc] using key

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
  have hx : ((v ^ (-(k * q ^ 3) : ℤ) : Aˣ) : A) * ((v ^ k : Aˣ) : A) ^ q ^ i =
      ((v ^ (-(k * q ^ 3) + k * q ^ i : ℤ) : Aˣ) : A) := by
    rw [zpow_add, Units.val_mul]
    norm_cast
    rw [pow_mul]
  have hexp (s : ℝ) : ((((3 - i) * n : ℤ)) : ℝ) + L * ((-(k * q ^ 3) + k * q ^ i : ℤ) : ℝ) * s =
      L * (k * q ^ 3) * s * (q : ℝ) ^ (i - 3 : ℤ) - ((i - 3 : ℤ) : ℝ) * n -
        L * (k * q ^ 3) * s := by
    rw [zpow_sub₀ hq0.ne', zpow_natCast]
    push_cast
    field_simp
    ring
  have hi' : (i - 3 : ℤ) ≠ 0 := by omega
  -- The estimate holds at every exponent `s` in `[a, b]`.
  have key (s : ℝ) (has : a ≤ s) (hsb : s ≤ b) :
      μ ≤ ((((3 - i) * n : ℤ)) : ℝ) + L * ((-(k * q ^ 3) + k * q ^ i : ℤ) : ℝ) * s := by
    have h₁' : n + μ ≤ L * (k * q ^ 3) * s * (q - 1) := h₁.trans (by gcongr)
    have h₂' : L * (k * q ^ 3) * s * (1 - (q : ℝ)⁻¹) ≤ n - μ := h₂.trans' (by
      gcongr
      exact sub_nonneg.2 (inv_le_one_of_one_le₀ hq.le))
    have := add_le_mul_zpow_sub_mul (T := L * (k * q ^ 3) * s) (n := n) hq0 hμ (by linarith)
      (by linarith) hi'
    rw [hexp]
    linarith
  exact norm_teichmullerMonomial_le_rpow (by rw [hx, hv]) (key a le_rfl hab) (key b hab le_rfl)

/-- The estimate for the error on the boundary circle. The bound contains the inverse of the norm of
`[β]⁻¹` on the annulus with exponents in `[a, b]`, for `β = v ^ (k q ^ 3)`. -/
private theorem norm_map_boundaryRestrict_sub_le (hb : 0 < b) (hL : 0 ≤ L)
    (hv : ∀ j : ℤ, f ((v ^ j : Aˣ) : A) = c ^ (L * j)) (haq : a ≤ q * r) (hbq : b ≤ q * r)
    (hμ : 0 ≤ μ) (h₁ : n + μ ≤ L * (k * q ^ 3) * a * (q - 1))
    (h₂ : L * (k * q ^ 3) * b * (1 - (q : ℝ)⁻¹) ≤ n - μ) (G : Fin 7 → Matrix κ κ B₁) :
    ‖(t₁ (3 * n) ((v ^ k : Aˣ) : A) • G 0).map ρ -
      (t₁ (-(3 * n)) (((v ^ k : Aˣ) : A) ^ q ^ 6) • G 6).map ρ‖ ≤
        c ^ (μ + L * (k * q ^ 3) * b) * ‖G‖ := by
  have hc0 := hc.1
  have hx (i : ℕ) : f (((v ^ k : Aˣ) : A) ^ i) = c ^ (L * (k * i)) := by
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, ← zpow_natCast, hv]
    norm_cast
  have hρ {i : ℤ} {y : A} (j : Fin 7)
      (hy : ‖teichmullerMonomial hpow hπ hc hr hr i y‖ ≤ c ^ (μ + L * (k * q ^ 3) * b)) :
      ‖(t₁ i y • G j).map ρ‖ ≤ c ^ (μ + L * (k * q ^ 3) * b) * ‖G‖ := by
    rw [Matrix.map_smul' _ _ _ (map_mul _), boundaryRestrict_teichmullerMonomial]
    refine (norm_smul_le _ _).trans (mul_le_mul hy ?_ (norm_nonneg _) (by positivity))
    exact ((G j).norm_map_le_of_forall_norm_le norm_boundaryRestrict_le).trans (norm_le_pi_norm G j)
  have hq : (2 : ℝ) ≤ q := by exact_mod_cast Finite.one_lt_card
  have hτ : 0 ≤ L * (k * (q : ℝ) ^ 3) := by positivity
  have hτb : 0 ≤ L * (k * q ^ 3) * b := mul_nonneg hτ hb.le
  refine (IsUltrametricDist.norm_sub_le_max _ _).trans (max_le ?_ ?_)
  · -- Since `1 - q⁻¹ ≥ 1 / 2`, the hypothesis `h₂` bounds the exponent of `[β]` at `b`
    -- by `2 (n - μ)`.
    have hq' : (q : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos hq
    have h₃ : L * (k * q ^ 3) * b ≤ 2 * (n - μ) := by
      linarith [mul_le_mul_of_nonneg_left hq' hτb]
    have h₄ : μ + L * (k * q ^ 3) * b ≤ 3 * n + L * k * r := by
      linarith [mul_nonneg (mul_nonneg hL k.cast_nonneg) hr.le]
    exact hρ 0 (norm_teichmullerMonomial_le_rpow (by simpa using (hx 1).le)
      (by simpa using h₄) (by simpa using h₄))
  · -- By `h₁`, `3 (n + μ)` is at most `(q ^ 2 - 1)` times the exponent of `[β]` at `q r`.
    have h₃ : 3 * (n + μ) ≤ (q + 1) * (L * (k * q ^ 3) * (q * r) * (q - 1)) := by
      have hq1 : 0 ≤ (q : ℝ) - 1 := by linarith
      have hS : 0 ≤ L * (k * q ^ 3) * (q * r) * (q - 1) := mul_nonneg (by positivity) hq1
      have hS' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haq hτ) hq1
      linarith [mul_le_mul_of_nonneg_right (by linarith : (3 : ℝ) ≤ q + 1) hS]
    have h₄ : μ + L * (k * q ^ 3) * b ≤ -(3 * n) + L * (k * q ^ 6) * r := by
      linarith [mul_le_mul_of_nonneg_left hbq hτ]
    exact hρ 6 (norm_teichmullerMonomial_le_rpow (hx _).le (by simpa using h₄)
      (by simpa using h₄))

/-- If the norm of `X` is at most `K` times the inverse of the norm of `[β]⁻¹` on the annulus with
exponents in `[a, b]`, for `β = v ^ (k q ^ 3)`, then the norm of `[β]⁻¹ X` there is at most `K`. -/
private theorem norm_teichmullerMonomial_zpow_smul_map_le {ha : 0 < a} {hb : 0 < b} (hL : 0 ≤ L)
    (hv : ∀ j : ℤ, f ((v ^ j : Aˣ) : A) = c ^ (L * j)) (hra : r ≤ a) (hab : a ≤ b)
    (hbq : b ≤ q * r) {X : Matrix κ κ B₁} {K : ℝ} (hX : ‖X‖ ≤ c ^ (L * (k * q ^ 3) * b) * K) :
    ‖teichmullerMonomial hpow hπ hc ha hb 0 ((v ^ (-(k * q ^ 3) : ℤ) : Aˣ) : A) •
      X.map (intervalRingRestrict hpow hπ hc hr _ hra hab hbq)‖ ≤ K := by
  have hc0 := hc.1
  have hτ : L * (k * (q : ℝ) ^ 3) * a ≤ L * (k * q ^ 3) * b := by gcongr
  have hβ : ‖teichmullerMonomial hpow hπ hc ha hb 0 ((v ^ (-(k * q ^ 3) : ℤ) : Aˣ) : A)‖ ≤
      c ^ (-(L * (k * q ^ 3) * b)) := by
    refine norm_teichmullerMonomial_le_rpow (hv _).le ?_ ?_ <;>
    · push_cast
      linarith
  have hX' := (X.norm_map_le_of_forall_norm_le (norm_intervalRingRestrict_le hra hab hbq)).trans hX
  refine (norm_smul_le _ _).trans ((mul_le_mul hβ hX' (norm_nonneg _) (by positivity)).trans_eq ?_)
  rw [← mul_assoc, ← Real.rpow_add hc0, neg_add_cancel, Real.rpow_zero, one_mul]

/-- After division by `[β]`, for `β = v ^ (k q ^ 3)`, the corrected sum of the terms `Wᵢ` is close
to the identity matrix on the annulus with exponents in `[a, b]`. -/
private theorem norm_smul_map_sum_add_sub_one_lt [DecidableEq κ] {ha : 0 < a} {hb : 0 < b}
    (hL : 0 ≤ L) (hv : ∀ j : ℤ, f ((v ^ j : Aˣ) : A) = c ^ (L * j)) (hra : r ≤ a) (hab : a ≤ b)
    (hbq : b ≤ q * r) (hμ : 0 ≤ μ) (h₁ : n + μ ≤ L * (k * q ^ 3) * a * (q - 1))
    (h₂ : L * (k * q ^ 3) * b * (1 - (q : ℝ)⁻¹) ≤ n - μ) {G : Fin 7 → Matrix κ κ B₁}
    (hG3 : G 3 = 1) {X : Matrix κ κ B₁} {C ε : ℝ} (hC : 0 ≤ C) (hK : c ^ μ * ‖G‖ < ε)
    (hCK : c ^ μ * (C * ‖G‖) < ε)
    (hX : ‖X‖ ≤ C * ‖(t₁ (3 * n) ((v ^ k : Aˣ) : A) • G 0).map ρ -
      (t₁ (-(3 * n)) (((v ^ k : Aˣ) : A) ^ q ^ 6) • G 6).map ρ‖) :
    ‖teichmullerMonomial hpow hπ hc ha hb 0 ((v ^ (-(k * q ^ 3) : ℤ) : Aˣ) : A) •
      (∑ i : Fin 6, t₁ ((3 - (i : ℕ)) * n) (((v ^ k : Aˣ) : A) ^ q ^ (i : ℕ)) • G i.castSucc +
        X).map (intervalRingRestrict hpow hπ hc hr _ hra hab hbq) - 1‖ < ε := by
  have hc0 := hc.1
  let res := intervalRingRestrict hpow hπ hc hr (ha.trans_le (hab.trans hbq)) hra hab hbq
  let T := teichmullerMonomial hpow hπ hc ha hb
  let β := ((v ^ (-(k * q ^ 3) : ℤ) : Aˣ) : A)
  let x := ((v ^ k : Aˣ) : A)
  let V (i : Fin 6) := T ((3 - (i : ℕ)) * n) (β * x ^ q ^ (i : ℕ)) • (G i.castSucc).map res
  -- The term with `i = 3` gives the identity matrix.
  have hV : V 3 = 1 := by
    have hβ : β * x ^ q ^ 3 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← pow_mul, ← zpow_natCast, ← zpow_add]
      simp
    simp [V, hG3, hβ, T]
  have hsum : T 0 β • (∑ i : Fin 6, t₁ ((3 - (i : ℕ)) * n) (x ^ q ^ (i : ℕ)) • G i.castSucc +
      X).map res = ∑ i, V i + T 0 β • X.map res := by
    simp only [Matrix.map_add _ (map_add res), Matrix.map_sum_smul, smul_add, Finset.smul_sum,
      res, T, V, intervalRingRestrict_teichmullerMonomial, smul_smul,
      teichmullerMonomial_mul_teichmullerMonomial, zero_add]
  have key : ‖T 0 β • (∑ i : Fin 6, t₁ ((3 - (i : ℕ)) * n) (x ^ q ^ (i : ℕ)) • G i.castSucc +
      X).map res - 1‖ < ε := by
    rw [hsum, ← Finset.add_sum_erase _ V (Finset.mem_univ 3), hV, add_assoc, add_sub_cancel_left]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (C := c ^ μ * ‖G‖) (by positivity) fun i hi ↦ ?_).trans_lt hK
      have hi3 : (i : ℕ) ≠ 3 := fun h ↦ (Finset.mem_erase.1 hi).1 (Fin.ext h)
      refine (norm_smul_le _ _).trans (mul_le_mul
        (norm_teichmullerMonomial_zpow_mul_pow_le hL hv hab hμ h₁ h₂ hi3) ?_ (norm_nonneg _)
        (by positivity))
      exact ((G i.castSucc).norm_map_le_of_forall_norm_le
        (norm_intervalRingRestrict_le hra hab hbq)).trans (norm_le_pi_norm G _)
    · refine (norm_teichmullerMonomial_zpow_smul_map_le hL hv hra hab hbq
        (hX.trans ((mul_le_mul_of_nonneg_left (norm_map_boundaryRestrict_sub_le hb hL hv
          (hab.trans hbq) hbq hμ h₁ h₂ G) hC).trans_eq ?_))).trans_lt hCK
      rw [Real.rpow_add hc0]
      ring
  exact key

end Estimates

/-- **Matrices of invariant vectors that are close to the identity matrix.** Let `G 0, …, G 6` be
seven matrices over the fundamental annulus with `G 3 = 1`, which satisfy the six identities
`ρ(U) φ(G i) = ρ(G (i + 1))`, `i < 6`, on the boundary circle. Let `A` contain a unit `ϖ` with
`f ϖ < 1` and `f (ϖ x) = f ϖ * f x` for all `x`, let `[a, b]` be a subinterval of `[r, q r]` with
`b < q a`, and let `ε > 0`. For all sufficiently large `n` there are a matrix `P` over the
fundamental annulus with `π ^ (-n) ρ(U) φ(P) = ρ(P)` and a unit `β` of `A` such that the entries of
`[β] P - 1` have norm less than `ε` on the annulus with exponents in `[a, b]`. -/
theorem exists_forall_norm_smul_map_intervalRingRestrict_sub_one_lt [DecidableEq κ]
    {U : Matrix κ κ B₁} {G : Fin 7 → Matrix κ κ B₁} (hG3 : G 3 = 1)
    (hG : ∀ i : Fin 6, U.map ρ * (G i.castSucc).map φ = (G i.succ).map ρ) {ϖ : A} (hϖ : IsUnit ϖ)
    (hmul : ∀ x, f (ϖ * x) = f ϖ * f x) (hϖ1 : f ϖ < 1) {a b : ℝ} (hra : r ≤ a) (hab : a ≤ b)
    (hbq : b ≤ q * r) (hba : b < q * a) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℤ, N ≤ n → ∃ (P : Matrix κ κ B₁) (β : Aˣ),
      u₀ ^ (-n) • (U.map ρ * P.map φ) = P.map ρ ∧
        ‖teichmullerMonomial hpow hπ hc (hr.trans_le hra) ((hr.trans_le hra).trans_le hab) 0
            (β : A) • P.map (intervalRingRestrict hpow hπ hc hr _ hra hab hbq) - 1‖ < ε := by
  obtain ⟨v, rfl⟩ := hϖ
  have ha := hr.trans_le hra
  have hb := ha.trans_le hab
  rcases eq_or_ne (f v) 0 with hv0 | hv0
  · have h1 : f 1 = 0 := by simpa [hv0] using hmul (v⁻¹ : Aˣ)
    have := (subsingleton_intervalRing_iff hpow hπ hc hr hr).2 h1
    have := (subsingleton_intervalRing_iff hpow hπ hc ha hb).2 h1
    exact ⟨0, fun _ _ ↦ ⟨0, 1, Subsingleton.elim _ _, by
      rwa [Subsingleton.elim (_ - _) (0 : Matrix κ κ _), norm_zero]⟩⟩
  have hU : IsUnit (U.map ρ) := .of_mul_eq_one _ ((hG 2).trans (by simp [hG3]))
  -- Write the seminorm of the powers of `ϖ` as powers of `c`.
  have hv0' : 0 < f v := (apply_nonneg f _).lt_of_ne' hv0
  have hL : 0 < Real.logb c (f v) := Real.logb_pos_of_base_lt_one hc.1 hc.2 hv0' hϖ1
  have hv (j : ℤ) : f ((v ^ j : Aˣ) : A) = c ^ (Real.logb c (f v) * j) := by
    have h1 : f 1 = 1 := by simpa [hv0] using hmul 1
    have h := apply_zpow_smul (f := f) (a := v) (b := Units.mk0 (f v) hv0)
      (by simpa only [Units.smul_def, smul_eq_mul, Units.val_mk0] using hmul) j 1
    simp only [Units.smul_def, smul_eq_mul, mul_one, h1, Units.val_zpow_eq_zpow_val,
      Units.val_mk0] at h
    rw [h, Real.rpow_mul hc.1.le, Real.rpow_logb hc.1 hc.2.ne hv0', Real.rpow_intCast]
  generalize Real.logb c (f v) = L at hL hv
  obtain ⟨N₁, C, hC, hX⟩ := exists_forall_mul_map_boundaryFrobenius_sub_eq_norm_le (J := κ) hU
  -- Choose `m` such that an error of relative size `c ^ m` is smaller than all the constants.
  obtain ⟨m, hm⟩ := exists_mul_pow_lt (max ‖G‖ (C * ‖G‖)) hc.2 hε
  rw [mul_comm, mul_max_of_nonneg _ _ (pow_nonneg hc.1.le m), max_lt_iff, ← Real.rpow_natCast] at hm
  -- For large `n`, the exponent `k` can be chosen such that all the estimates hold on `[a, b]`.
  have hq : (1 : ℝ) < q := Nat.one_lt_cast.2 Finite.one_lt_card
  have hq1 : 0 < (q : ℝ) - 1 := sub_pos.2 hq
  have hba' : L * q ^ 3 * b * (1 - (q : ℝ)⁻¹) < L * q ^ 3 * a * (q - 1) := by
    rw [show L * q ^ 3 * b * (1 - (q : ℝ)⁻¹) = L * q ^ 3 * (b / q) * (q - 1) by field_simp]
    gcongr
    exact (div_lt_iff₀' (one_pos.trans hq)).2 hba
  obtain ⟨T, hT⟩ := exists_forall_ge_exists_le_nsmul_and_nsmul_le_add
    (mul_pos (by positivity) hq1) hba'
    (-(2 * m))
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (T - m)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  push_cast at hn
  have hn₂ : (N₂ : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  obtain ⟨k, h₁, h₂⟩ := hT (n + m) (by linarith)
  rw [nsmul_eq_mul] at h₁ h₂
  obtain ⟨X, hX, hX'⟩ := hX n ((le_max_left _ _).trans hn) _
  exact ⟨_, _, zpow_smul_mul_map_sum_add_eq hG n ((v ^ k : Aˣ) : A) hX,
    norm_smul_map_sum_add_sub_one_lt hL.le hv hra hab hbq m.cast_nonneg (by linarith) (by linarith)
      hG3 hC hm.1 hm.2 hX'⟩

/-- **Matrices of invariant vectors that are invertible on an annulus.** Let `G 0, …, G 6` be seven
matrices over the fundamental annulus with `G 3 = 1`, which satisfy the six identities
`ρ(U) φ(G i) = ρ(G (i + 1))`, `i < 6`, on the boundary circle. Let `A` contain a unit `ϖ` with
`f ϖ < 1` and `f (ϖ x) = f ϖ * f x` for all `x`, and let `[a, b]` be a subinterval of `[r, q r]`
with `b < q a`. For all sufficiently large `n` there is a matrix `P` over the fundamental annulus
with `π ^ (-n) ρ(U) φ(P) = ρ(P)` which is invertible on the annulus with exponents in `[a, b]`. -/
theorem exists_forall_isUnit_map_intervalRingRestrict [DecidableEq κ] {U : Matrix κ κ B₁}
    {G : Fin 7 → Matrix κ κ B₁} (hG3 : G 3 = 1)
    (hG : ∀ i : Fin 6, U.map ρ * (G i.castSucc).map φ = (G i.succ).map ρ) {ϖ : A} (hϖ : IsUnit ϖ)
    (hmul : ∀ x, f (ϖ * x) = f ϖ * f x) (hϖ1 : f ϖ < 1) {a b : ℝ} (hra : r ≤ a)
    (hab : a ≤ b) (hbq : b ≤ q * r) (hba : b < q * a) :
    ∃ N : ℕ, ∀ n : ℤ, N ≤ n → ∃ P : Matrix κ κ B₁, u₀ ^ (-n) • (U.map ρ * P.map φ) = P.map ρ ∧
      IsUnit (P.map (intervalRingRestrict hpow hπ hc hr _ hra hab hbq)) := by
  obtain ⟨N, hN⟩ := exists_forall_norm_smul_map_intervalRingRestrict_sub_one_lt hG3 hG hϖ hmul hϖ1
    hra hab hbq hba one_pos
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨P, β, hP, hβ⟩ := hN n hn
  let _ : NormedRing (Matrix κ κ (IntervalRing hpow hπ hc (hr.trans_le hra)
    ((hr.trans_le hra).trans_le hab))) := Matrix.elementwiseNormedRing
  have : CompleteSpace (Matrix κ κ (IntervalRing hpow hπ hc (hr.trans_le hra)
    ((hr.trans_le hra).trans_le hab))) := Matrix.elementwiseCompleteSpace
  rw [norm_sub_rev] at hβ
  have hunit := isUnit_one_sub_of_norm_lt_one hβ
  rw [sub_sub_cancel] at hunit
  obtain ⟨M, hM⟩ := hunit.exists_right_inv
  rw [Matrix.smul_mul, ← Matrix.mul_smul] at hM
  exact ⟨P, hP, .of_mul_eq_one _ hM⟩

end TauCeti.RamifiedWittVector
