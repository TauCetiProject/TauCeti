/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Group.Units.Hom
import TauCeti.Algebra.Order.Ring.IsNonarchimedean
import TauCeti.Data.Finset.Jumps
import TauCeti.RingTheory.PrincipalIdealDomain.Basic

/-!
# Division with remainder for two-sided expansions in Teichmüller monomials

Let `R` be a commutative ring with a unit `u` and a multiplicative map `τ : K → R` from a field `K`,
such as the Teichmüller map of a ring of Witt vectors over `K`. We give a criterion for `R` to be a
principal ideal ring. Its assumptions say that `R` looks like the ring of functions on a closed
annulus with parameter `u`. There are two nonarchimedean absolute values `v` and `w` of `R`, one
for each boundary circle, with the following properties.

* `|u| < 1`, for `v` and for `w`.
* No term of a finite sum `∑ᵢ uⁱ τ(aᵢ)` with `i ∈ ℤ` is larger than the sum, for `v` and for `w`.
* The map `τ` need not be additive, but the defect `τ(a) - τ(b) - τ(a - b)` has absolute value at
  most `|u| max(|τ(a)|, |τ(b)|)`, for `v` and for `w`, as for Teichmüller representatives.
* `v` and `w` agree on the `τ(a)`.
* For the topology of the single norm `x ↦ max (v x) (w x)`, the finite sums of monomials `uⁱ τ(a)`
  are dense and principal ideals are closed.

The first three properties concern a single absolute value and are collected in
`Units.IsTeichmullerAbs`.

## The proof

Assume `w(u) ≤ v(u)`. Every nonzero `x` has a leading exponent `n(x)` for `v`, the largest exponent
of a monomial with the absolute value of `x` in an approximation of `x`, and a leading exponent
`m(x)` for `w`, the smallest such exponent. Then `m(x) ≤ n(x)`, and we prove division with remainder
for the function `x ↦ n(x) - m(x)`.

Given `x` and `y ≠ 0`, subtract multiples of `y` from `x` to remove the monomials with exponents
at least `n(y)`, and then those with exponents less than `m(y)`, up to errors that are smaller by a
factor `δ < 1` (`exists_isLed_and_isLed`). If the difference `z` is not itself smaller than `x` by
the factor `δ`, then the remaining monomials are the dominant part of `z` for `v` or for `w`, and a
further correction by a multiple of `y` achieves this for both (`exists_isLed_lt_and_isLed_lt`).
Then `m(y) ≤ m(z) ≤ n(z) < n(y)`, and `z` is the remainder. Otherwise, repeat with `z` instead of
`x`. If this does not stop, then `x` is a limit of multiples of `y`, so it is a multiple of `y`.

## Main definitions

* `Units.unitMonomial`: the monomial `uⁱ τ(a)`.
* `Units.IsTeichmullerAbs`: the compatibility of a nonarchimedean absolute value with `u` and `τ`.

## Main results

* `Units.IsTeichmullerAbs.isPrincipalIdealRing`: the criterion described above.

## References

The use of leading exponents for two norms to divide with remainder follows the proofs that the
rings of analytic functions on annuli over Witt vectors are principal ideal domains.

* K. S. Kedlaya, *Slope filtrations revisited*, Documenta Math. 10 (2005), 447–525, §2.6.
* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), Chapter 2.
-/

namespace Units

section Monomial

variable {R K : Type*} [CommMonoidWithZero R] [MonoidWithZero K]

/-- The **monomial** `uⁱ τ(a)`, for a unit `u` of `R`, a multiplicative map `τ : K → R`, an exponent
`i : ℤ` and a coefficient `a : K`. -/
public def unitMonomial (u : Rˣ) (τ : K →*₀ R) (i : ℤ) (a : K) : R := ((u ^ i : Rˣ) : R) * τ a

variable {u : Rˣ} {τ : K →*₀ R}

/-- The defining equation of `unitMonomial`. -/
public theorem unitMonomial_def (i : ℤ) (a : K) :
    u.unitMonomial τ i a = ((u ^ i : Rˣ) : R) * τ a := (rfl)

@[simp]
public theorem unitMonomial_zero_left (a : K) : u.unitMonomial τ 0 a = τ a := by
  simp [unitMonomial_def]

@[simp]
public theorem unitMonomial_zero_right (i : ℤ) : u.unitMonomial τ i 0 = 0 := by
  simp [unitMonomial_def]

@[simp]
public theorem unitMonomial_one_right (i : ℤ) : u.unitMonomial τ i 1 = ((u ^ i : Rˣ) : R) := by
  simp [unitMonomial_def]

/-- The product of two monomials is `uⁱ τ(a) * uʲ τ(b) = uⁱ⁺ʲ τ(a b)`. -/
public theorem unitMonomial_mul_unitMonomial (i j : ℤ) (a b : K) :
    u.unitMonomial τ i a * u.unitMonomial τ j b = u.unitMonomial τ (i + j) (a * b) := by
  simp only [unitMonomial_def, zpow_add, Units.val_mul, map_mul]
  exact mul_mul_mul_comm _ _ _ _

/-- The monomial `uⁱ τ(a)` with `a ≠ 0` is invertible, with inverse `u⁻ⁱ τ(a⁻¹)`. -/
public theorem unitMonomial_mul_unitMonomial_neg_inv {K : Type*} [GroupWithZero K] {τ : K →*₀ R}
    (i : ℤ) {a : K} (ha : a ≠ 0) : u.unitMonomial τ i a * u.unitMonomial τ (-i) a⁻¹ = 1 := by
  rw [unitMonomial_mul_unitMonomial]
  simp [ha]

end Monomial

/-- The value of a monomial `uⁱ τ(a)` for an absolute value `v` is `v(u)ⁱ v(τ(a))`. -/
@[simp]
public theorem _root_.AbsoluteValue.apply_unitMonomial {R K S : Type*} [CommSemiring R]
    [MonoidWithZero K] [DivisionRing S] [PartialOrder S] {u : Rˣ} {τ : K →*₀ R}
    (v : AbsoluteValue R S) (i : ℤ) (a : K) : v (u.unitMonomial τ i a) = v u ^ i * v (τ a) := by
  rcases subsingleton_or_nontrivial R
  · simp [Subsingleton.elim _ (0 : R)]
  · rw [unitMonomial_def, map_mul, map_units_zpow]

/-- A nonarchimedean absolute value `v` with `v u < 1` is a **Teichmüller absolute value** for the
unit `u` and the multiplicative map `τ : K → R` if no term of a finite sum `∑ᵢ uⁱ τ(dᵢ)` is larger
than the sum and if `τ` is additive up to the factor `v u`. The main example is a Gauss norm on a
ring of Witt vectors over `K` with the uniformizer inverted, where `τ` is the Teichmüller map. -/
public structure IsTeichmullerAbs {R K : Type*} [CommRing R] [Ring K] (u : Rˣ) (τ : K →*₀ R)
    (v : AbsoluteValue R ℝ) : Prop where
  /-- The absolute value is nonarchimedean. -/
  isNonarchimedean : IsNonarchimedean v
  /-- The unit `u` has absolute value less than one. -/
  apply_unit_lt_one : v u < 1
  /-- No term of a finite sum of monomials with different exponents is larger than the sum. -/
  apply_monomial_le_apply_sum (d : ℤ →₀ K) (i : ℤ) :
    v (u.unitMonomial τ i (d i)) ≤ v (d.sum (u.unitMonomial τ))
  /-- The map `τ` is additive up to the factor `v u`. -/
  apply_sub_sub_le (a b : K) : v (τ a - τ b - τ (a - b)) ≤ v u * max (v (τ a)) (v (τ b))

end Units

namespace TauCeti

open Set
open Units (unitMonomial unitMonomial_def unitMonomial_zero_right unitMonomial_mul_unitMonomial
  unitMonomial_mul_unitMonomial_neg_inv IsTeichmullerAbs)

variable {R K : Type*} [CommRing R]

section IsTeichmullerAbs

variable [Ring K] {u : Rˣ} {τ : K →*₀ R} {v : AbsoluteValue R ℝ}

local notation "t" => unitMonomial u τ

/-! ### Finite sums of monomials -/

private theorem sum_unitMonomial_eq {d : ℤ →₀ K} {T : Finset ℤ} (h : d.support ⊆ T) :
    d.sum t = ∑ i ∈ T, t i (d i) :=
  Finsupp.sum_of_support_subset _ h _ fun _ _ ↦ unitMonomial_zero_right _

/-- Finite sums of monomials are additive up to the factor `v u`. -/
private theorem apply_sum_sub_sum_sub_le (hv : IsTeichmullerAbs u τ v) {d e : ℤ →₀ K} {M : ℝ}
    (hd : v (d.sum t) ≤ M) (he : v (e.sum t) ≤ M) :
    v (d.sum t - e.sum t - (d - e).sum t) ≤ v u * M := by
  classical
  have hM : 0 ≤ M := (v.nonneg _).trans hd
  rw [sum_unitMonomial_eq (T := d.support ∪ e.support) Finset.subset_union_left,
    sum_unitMonomial_eq (T := d.support ∪ e.support) Finset.subset_union_right,
    sum_unitMonomial_eq (T := d.support ∪ e.support) Finsupp.support_sub, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine hv.isNonarchimedean.apply_sum_le_of_forall_le (by simpa using mul_nonneg (v.nonneg _) hM)
    fun i _ ↦ ?_
  have hi : t i (d i) - t i (e i) - t i ((d - e) i) =
      ((u ^ i : Rˣ) : R) * (τ (d i) - τ (e i) - τ (d i - e i)) := by
    simp only [unitMonomial_def, sub_apply]
    ring
  rw [hi, map_mul]
  refine (mul_le_mul_of_nonneg_left (hv.apply_sub_sub_le _ _) (v.nonneg _)).trans ?_
  rw [mul_left_comm, mul_max_of_nonneg _ _ (v.nonneg _), ← map_mul, ← map_mul]
  exact mul_le_mul_of_nonneg_left (max_le ((hv.apply_monomial_le_apply_sum d i).trans hd)
    ((hv.apply_monomial_le_apply_sum e i).trans he)) (v.nonneg _)

/-- A finite sum of monomials that approximates `x` is at most as large as the bound for `x`. -/
private theorem apply_sum_le (hv : IsTeichmullerAbs u τ v) {δ M : ℝ} (hδ1 : δ ≤ 1) {x : R}
    (hx : v x ≤ M) {d : ℤ →₀ K} (h : v (x - d.sum t) ≤ δ * M) : v (d.sum t) ≤ M := by
  rw [← sub_sub_cancel x (d.sum t)]
  exact (hv.isNonarchimedean.sub_le_max v.map_neg _ _).trans
    (max_le hx (h.trans (mul_le_of_le_one_left ((v.nonneg x).trans hx) hδ1)))

/-- If `x` and `y` are approximated by finite sums of monomials up to an error `δ M`, then so is
`x - y` by the sum with the differences of the coefficients. -/
private theorem apply_sub_sub_sum_sub_le (hv : IsTeichmullerAbs u τ v) {δ M : ℝ} (hδ : v u ≤ δ)
    (hδ1 : δ ≤ 1) {x y : R} {d e : ℤ →₀ K} (hx : v x ≤ M) (hxd : v (x - d.sum t) ≤ δ * M)
    (hy : v y ≤ M) (hye : v (y - e.sum t) ≤ δ * M) : v (x - y - (d - e).sum t) ≤ δ * M := by
  have hM := (v.nonneg x).trans hx
  have h := apply_sum_sub_sum_sub_le hv (apply_sum_le hv hδ1 hx hxd) (apply_sum_le hv hδ1 hy hye)
  rw [show x - y - (d - e).sum t = (x - d.sum t - (y - e.sum t)) +
    (d.sum t - e.sum t - (d - e).sum t) by ring]
  exact (hv.isNonarchimedean _ _).trans (max_le
    ((hv.isNonarchimedean.sub_le_max v.map_neg _ _).trans (max_le hxd hye))
    (h.trans (mul_le_mul_of_nonneg_right hδ hM)))

end IsTeichmullerAbs

variable [Field K] {u : Rˣ} {τ : K →*₀ R} {v w : AbsoluteValue R ℝ}

local notation "t" => unitMonomial u τ

/-! ### Elements with leading terms in a set of exponents -/

variable (u τ v) in
/-- `IsLed u τ v J δ M x` says that `v x ≤ M` and that, up to an error of absolute value at most
`δ M`, `x` is a finite sum of monomials `uⁱ τ(a)` with `i ∈ J`. -/
private def IsLed (J : Set ℤ) (δ M : ℝ) (x : R) : Prop :=
  v x ≤ M ∧ ∃ d : ℤ →₀ K, ↑d.support ⊆ J ∧ v (x - d.sum t) ≤ δ * M

namespace IsLed

variable {J J' J'' : Set ℤ} {δ δ' M M' : ℝ} {x y : R}

private theorem nonneg (hx : IsLed u τ v J δ M x) : 0 ≤ M := (v.nonneg x).trans hx.1

private theorem mono (hx : IsLed u τ v J δ M x) (hJ : J ⊆ J') : IsLed u τ v J' δ M x :=
  ⟨hx.1, hx.2.imp fun _ h ↦ ⟨h.1.trans hJ, h.2⟩⟩

private theorem mono_delta (hx : IsLed u τ v J δ M x) (h : δ ≤ δ') : IsLed u τ v J δ' M x :=
  ⟨hx.1, hx.2.imp fun _ hd ↦ ⟨hd.1, hd.2.trans (mul_le_mul_of_nonneg_right h hx.nonneg)⟩⟩

private theorem of_le (hδ : δ ≤ 1) (hM : 0 ≤ M) (hx : v x ≤ δ * M) : IsLed u τ v J δ M x :=
  ⟨hx.trans (mul_le_of_le_one_left hM hδ), 0, by simp, by simpa using hx⟩

private theorem monomial (hδ : 0 ≤ δ) {i : ℤ} (hi : i ∈ J) {a : K} (h : v (t i a) ≤ M) :
    IsLed u τ v J δ M (t i a) := by
  refine ⟨h, .single i a, ?_, ?_⟩
  · exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans (by simpa)
  · simpa using mul_nonneg hδ ((v.nonneg _).trans h)

variable (hv : IsTeichmullerAbs u τ v) (hδ : v u ≤ δ) (hδ1 : δ ≤ 1)

include hv hδ hδ1

private theorem sub (hx : IsLed u τ v J δ M x) (hy : IsLed u τ v J δ M y) :
    IsLed u τ v J δ M (x - y) := by
  classical
  obtain ⟨hx, d, hd, hxd⟩ := hx
  obtain ⟨hy, e, he, hye⟩ := hy
  refine ⟨(hv.isNonarchimedean.sub_le_max v.map_neg x y).trans (max_le hx hy), d - e, ?_,
    apply_sub_sub_sum_sub_le hv hδ hδ1 hx hxd hy hye⟩
  refine (Finset.coe_subset.2 Finsupp.support_sub).trans ?_
  simpa using ⟨hd, he⟩

private theorem add (hx : IsLed u τ v J δ M x) (hy : IsLed u τ v J δ M y) :
    IsLed u τ v J δ M (x + y) := by
  have h0 : IsLed u τ v J δ M (0 : R) :=
    of_le hδ1 hx.nonneg (by simpa using mul_nonneg ((v.nonneg _).trans hδ) hx.nonneg)
  simpa using sub hv hδ hδ1 hx (sub hv hδ hδ1 h0 hy)

private theorem sum (hM : 0 ≤ M) {ι : Type*} {T : Finset ι} {g : ι → R}
    (h : ∀ i ∈ T, IsLed u τ v J δ M (g i)) : IsLed u τ v J δ M (∑ i ∈ T, g i) :=
  Finset.sum_induction g (IsLed u τ v J δ M) (fun _ _ hx hy ↦ add hv hδ hδ1 hx hy)
    (of_le hδ1 hM (by simpa using mul_nonneg ((v.nonneg _).trans hδ) hM)) h

private theorem mul (hx : IsLed u τ v J δ M x) (hy : IsLed u τ v J' δ M' y)
    (hJ : ∀ i ∈ J, ∀ j ∈ J', i + j ∈ J'') : IsLed u τ v J'' δ (M * M') (x * y) := by
  have hδ0 : 0 ≤ δ := (v.nonneg _).trans hδ
  have hM := hx.nonneg
  have hMM := mul_nonneg hM hy.nonneg
  obtain ⟨hx, d, hd, hxd⟩ := hx
  obtain ⟨hy, e, he, hye⟩ := hy
  have hSd := apply_sum_le hv hδ1 hx hxd
  have hSe := apply_sum_le hv hδ1 hy hye
  rw [show x * y = (d.sum t * e.sum t + (x - d.sum t) * y) + d.sum t * (y - e.sum t) by ring]
  refine add hv hδ hδ1 (add hv hδ hδ1 ?_ (of_le hδ1 hMM ?_)) (of_le hδ1 hMM ?_)
  · rw [sum_unitMonomial_eq subset_rfl, sum_unitMonomial_eq subset_rfl,
      Finset.sum_mul_sum]
    refine sum hv hδ hδ1 hMM fun i hi ↦ sum hv hδ hδ1 hMM fun j hj ↦ ?_
    rw [unitMonomial_mul_unitMonomial]
    refine .monomial hδ0 (hJ i (hd hi) j (he hj)) ?_
    rw [← unitMonomial_mul_unitMonomial, map_mul]
    exact mul_le_mul ((hv.apply_monomial_le_apply_sum d i).trans hSd)
      ((hv.apply_monomial_le_apply_sum e j).trans hSe) (v.nonneg _) hM
  · rw [map_mul, ← mul_assoc]
    exact mul_le_mul hxd hy (v.nonneg _) (mul_nonneg hδ0 hM)
  · rw [map_mul, mul_left_comm]
    exact mul_le_mul hSd hye (v.nonneg _) hM

/-- Multiplication by a monomial shifts the exponents. -/
private theorem monomial_mul (hx : IsLed u τ v J δ M x) {i : ℤ} {a : K}
    (hJ : ∀ j ∈ J, i + j ∈ J') : IsLed u τ v J' δ (v (t i a) * M) (t i a * x) :=
  mul hv hδ hδ1 (.monomial ((v.nonneg _).trans hδ) (mem_singleton i) le_rfl) hx (by simpa)

/-- In any approximation of `x` by a finite sum of monomials, the terms with exponents outside `J`
are small. -/
private theorem apply_monomial_le_of_notMem (hx : IsLed u τ v J δ M x) {d : ℤ →₀ K}
    (hd : v (x - d.sum t) ≤ δ * M) {i : ℤ} (hi : i ∉ J) : v (t i (d i)) ≤ δ * M := by
  obtain ⟨hx, e, he, hxe⟩ := hx
  have hei : e i = 0 := by simpa using mt (@he i) hi
  have h := apply_sub_sub_sum_sub_le hv hδ hδ1 hx hd hx hxe
  rw [sub_self, zero_sub, v.map_neg] at h
  simpa [hei] using (hv.apply_monomial_le_apply_sum (d - e) i).trans h

end IsLed

/-! ### Division with remainder -/

variable (u τ v w) in
/-- Every element can be approximated by finite sums of monomials `uⁱ τ(a)`, for `v` and `w` at
once. -/
private def SumsDense : Prop :=
  ∀ (x : R) (ε : ℝ), 0 < ε → ∃ d : ℤ →₀ K, v (x - d.sum t) ≤ ε ∧ w (x - d.sum t) ≤ ε

private theorem SumsDense.symm (hd : SumsDense u τ v w) : SumsDense u τ w v :=
  fun x ε hε ↦ (hd x ε hε).imp fun _ ↦ And.symm

section Division

variable {J : Set ℤ} {δ M : ℝ} {x y z : R}

/-- **Elimination of the terms on one side.** Let `e = ±1` be a direction. If the leading term of
`y` in this direction is `1`, then a multiple of `y` can be subtracted from `x` so that only terms
with `e i < k` remain. -/
private theorem exists_isLed_sub_mul (hv : IsTeichmullerAbs u τ v) (hw : IsTeichmullerAbs u τ w)
    (hδv : v u ≤ δ) (hδw : w u ≤ δ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hd : SumsDense u τ v w) {e : ℤ} (he : e = 1 ∨ e = -1) (k : ℕ)
    (hvw : ∀ i a, 0 ≤ e * i → w (t i a) ≤ v (t i a))
    (hy : IsLed u τ v {i | e * i < 0} δ 1 (y - 1)) (hM : 0 < M) (hx : v x ≤ M) :
    ∃ q, IsLed u τ w {i | k ≤ e * i} δ M q ∧ IsLed u τ v {i | e * i < k} δ M (x - q * y) := by
  have hee (i : ℤ) : e * (e * i) = i := by rcases he with rfl | rfl <;> ring
  have key (n : ℕ) : ∀ x, IsLed u τ v {i | e * i < k + n} δ M x →
      ∃ q, IsLed u τ w {i | k ≤ e * i} δ M q ∧ IsLed u τ v {i | e * i < k} δ M (x - q * y) := by
    induction n with
    | zero =>
      exact fun x hx ↦ ⟨0, .of_le hδ1 hM.le (by simpa using by positivity), by simpa using hx⟩
    | succ n ih =>
      rintro x ⟨hxM, d, hdJ, hxd⟩
      obtain ⟨j, hj⟩ : ∃ j, e * j = k + n := ⟨e * (k + n), hee _⟩
      have hq : v (t j (d j)) ≤ M :=
        (hv.apply_monomial_le_apply_sum d j).trans (apply_sum_le hv hδ1 hxM hxd)
      have h1 : IsLed u τ v {i | e * i < k + n} δ M (x - t j (d j)) := by
        refine ⟨(hv.isNonarchimedean.sub_le_max v.map_neg _ _).trans (max_le hxM hq), d.erase j,
          fun i hi ↦ ?_, ?_⟩
        · simp only [Finsupp.support_erase, Finset.coe_erase, mem_sdiff, mem_singleton_iff] at hi
          have h := hdJ hi.1
          have hij : e * i ≠ e * j := fun h ↦ hi.2 (by rw [← hee i, h, hee])
          simp only [mem_ofPred_eq, Nat.cast_add, Nat.cast_one] at h ⊢
          omega
        · rwa [sub_sub, Finsupp.add_sum_erase' _ _ _ unitMonomial_zero_right]
      have h2 : IsLed u τ v {i | e * i < k + n} δ (M * 1) (t j (d j) * (y - 1)) :=
        .mul hv hδv hδ1 (.monomial hδ0.le (mem_singleton j) hq) hy fun i hi l hl ↦ by
          simp only [mem_singleton_iff, mem_ofPred_eq] at hi hl ⊢
          rw [hi, mul_add]
          omega
      obtain ⟨q, hqw, h⟩ := ih (x - t j (d j) * y) (by
        rw [show x - t j (d j) * y = x - t j (d j) - t j (d j) * (y - 1) by ring]
        exact .sub hv hδv hδ1 h1 (by rwa [mul_one] at h2))
      refine ⟨t j (d j) + q, ?_, ?_⟩
      · exact .add hw hδw hδ1 (.monomial hδ0.le (by simp [hj]) ((hvw j _ (by omega)).trans hq)) hqw
      · rwa [add_mul, ← sub_sub]
  obtain ⟨d, hdx, -⟩ := hd x (δ * M) (mul_pos hδ0 hM)
  refine key (d.support.sup fun i ↦ (e * i).toNat + 1) x ⟨hx, d, fun i hi ↦ ?_, hdx⟩
  have := Finset.le_sup (f := fun i ↦ (e * i).toNat + 1) hi
  simp only [mem_ofPred_eq]
  omega

/-- If the terms with exponents in `J` have a dominant part for `v`, then `v x` is bounded by any
other absolute value that bounds these terms. -/
private theorem apply_le_mul_of_isLed (hv : IsTeichmullerAbs u τ v) (hw : IsTeichmullerAbs u τ w)
    (hδv : v u ≤ δ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hd : SumsDense u τ v w)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ i ∈ J, ∀ a, v (t i a) ≤ C * w (t i a))
    (hx : IsLed u τ v J δ M x) (hlt : δ * M < v x) : v x ≤ C * w x := by
  by_contra! hcon
  have hM : 0 < M := by
    by_contra! h
    exact (h.antisymm hx.nonneg ▸ hlt).not_ge (by simpa [h.antisymm hx.nonneg] using hx.1)
  have hx0 : x ≠ 0 := v.pos_iff.1 ((mul_pos hδ0 hM).trans hlt)
  obtain ⟨d, hdv, hdw⟩ := hd x _ (lt_min (mul_pos hδ0 hM) (w.pos_iff.2 hx0))
  have hdv := hdv.trans (min_le_left _ _)
  have hsum : w (d.sum t) ≤ w x := by
    rw [← sub_sub_cancel x (d.sum t)]
    exact (hw.isNonarchimedean.sub_le_max w.map_neg _ _).trans
      (max_le le_rfl (hdw.trans (min_le_right _ _)))
  have h : v (d.sum t) ≤ max (δ * M) (C * w x) := by
    refine hv.isNonarchimedean.apply_sum_le_of_forall_le
      (by simpa using Or.inl (mul_pos hδ0 hM).le) fun i _ ↦ ?_
    by_cases hi : i ∈ J
    · exact le_max_of_le_right ((hC i hi _).trans (mul_le_mul_of_nonneg_left
        ((hw.apply_monomial_le_apply_sum d i).trans hsum) hC0))
    · exact le_max_of_le_left (hx.apply_monomial_le_of_notMem hv hδv hδ1 hdv hi)
  have h1 := hv.isNonarchimedean (x - d.sum t) (d.sum t)
  rw [sub_add_cancel] at h1
  exact (h1.trans (max_le (le_max_of_le_left hdv) h)).not_gt (max_lt hlt hcon)

/-- **Correction at one end.** Suppose that the terms of `z` with exponents in `J` dominate for `w`.
If `z` is small for `v`, then a multiple of `y` that does not change `z` much for `w` can be
subtracted, so that the terms with `e i < k` dominate for `v`. -/
private theorem exists_isLed_lt (hv : IsTeichmullerAbs u τ v) (hw : IsTeichmullerAbs u τ w)
    (hδv : v u ≤ δ) (hδw : w u ≤ δ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hd : SumsDense u τ v w) {e : ℤ} (he : e = 1 ∨ e = -1)
    (k : ℕ) (hvw : ∀ i a, 0 ≤ e * i → w (t i a) ≤ v (t i a))
    (hy : IsLed u τ v {i | e * i < 0} δ 1 (y - 1)) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ i ∈ J, ∀ a, w (t i a) ≤ C * v (t i a)) (hz : IsLed u τ w J δ M z)
    (hlt : δ * M < w z) (hsmall : v z * w y ≤ δ * M) :
    ∃ q M', w (q * y) ≤ δ * M ∧ IsLed u τ v {i | e * i < k} δ M' (z - q * y) ∧
      δ * M' < v (z - q * y) := by
  have hδM : 0 ≤ δ * M := mul_nonneg hδ0.le hz.nonneg
  have hv0 : 0 < v z := v.pos_iff.2 (w.pos_iff.1 (hδM.trans_lt hlt))
  -- a small change of `z` for `w` does not change its value
  have hwq {q : R} (hq : w (q * y) ≤ δ * M) : w z ≤ C * v (z - q * y) := by
    have h1 := (hw.isNonarchimedean.sub_eq_left_of_lt w.map_neg (hq.trans_lt hlt)).ge
    exact h1.trans (apply_le_mul_of_isLed hw hv hδw hδ0 hδ1.le
      hd.symm hC0 hC
      (hz.sub hw hδw hδ1.le (.of_le hδ1.le hz.nonneg hq)) (hlt.trans_le h1))
  by_contra! hcon
  -- otherwise `z - q y` could be made arbitrarily small for `v`
  have key (n : ℕ) : ∃ q, w (q * y) ≤ δ * M ∧ v (z - q * y) ≤ δ ^ n * v z := by
    induction n with
    | zero => exact ⟨0, by simpa using hδM, by simp⟩
    | succ n ih =>
      obtain ⟨q, hq, hqv⟩ := ih
      obtain ⟨q', hq'w, hq'⟩ := exists_isLed_sub_mul hv hw hδv hδw hδ0 hδ1.le hd he k hvw hy
        (mul_pos (pow_pos hδ0 n) hv0) hqv
      have h : w ((q + q') * y) ≤ δ * M := by
        rw [add_mul]
        refine (hw.isNonarchimedean _ _).trans (max_le hq ?_)
        rw [map_mul]
        refine (mul_le_mul_of_nonneg_right hq'w.1 (w.nonneg _)).trans (le_trans ?_ hsmall)
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_left hv0.le (pow_le_one₀ hδ0.le hδ1.le)) (w.nonneg _)
      rw [sub_sub, ← add_mul] at hq'
      exact ⟨q + q', h, (hcon _ _ h hq').trans_eq (by ring)⟩
  have hwz : 0 < w z := hδM.trans_lt hlt
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hwz (by positivity : 0 < C * v z + 1)) hδ1
  obtain ⟨q, hq, hqv⟩ := key n
  rw [lt_div_iff₀ (by positivity)] at hn
  refine hn.not_ge ((hwq hq).trans ((mul_le_mul_of_nonneg_left hqv hC0).trans ?_))
  nlinarith [pow_pos hδ0 n]

/-- The absolute values of a monomial for `v` and `w` differ by a factor that depends only on the
exponent. -/
private theorem apply_unitMonomial_eq_zpow_mul [Nontrivial R] (hτ : ∀ a, v (τ a) = w (τ a)) (i : ℤ)
    (a : K) : v (t i a) = (v u / w u) ^ i * w (t i a) := by
  have hw0 : w u ^ i ≠ 0 := zpow_ne_zero _ (w.ne_zero_iff.2 u.ne_zero)
  rw [v.apply_unitMonomial, w.apply_unitMonomial, hτ, div_zpow, ← mul_assoc, div_mul_cancel₀ _ hw0]

section Comparison

variable [Nontrivial R] (huv : w u ≤ v u) (hτ : ∀ a, v (τ a) = w (τ a))

include huv in
private theorem one_le_div_apply_unit : 1 ≤ v u / w u := (one_le_div (w.pos u.ne_zero)).2 huv

include huv hτ

private theorem apply_unitMonomial_le_zpow_mul {i m : ℤ} (hi : i ≤ m) (a : K) :
    v (t i a) ≤ (v u / w u) ^ m * w (t i a) := by
  rw [apply_unitMonomial_eq_zpow_mul hτ]
  exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (one_le_div_apply_unit huv) hi)
    (w.nonneg _)

private theorem apply_unitMonomial_le_zpow_mul' {i m : ℤ} (hi : -m ≤ i) (a : K) :
    w (t i a) ≤ (v u / w u) ^ m * v (t i a) := by
  have hρ := one_le_div_apply_unit huv
  rw [apply_unitMonomial_eq_zpow_mul hτ, ← mul_assoc, ← zpow_add₀ (one_pos.trans_le hρ).ne']
  exact le_mul_of_one_le_left (w.nonneg _) (one_le_zpow₀ hρ (by omega))

private theorem apply_unitMonomial_le_of_nonpos {i : ℤ} (hi : i ≤ 0) (a : K) :
    v (t i a) ≤ w (t i a) := by
  simpa using apply_unitMonomial_le_zpow_mul huv hτ hi a

private theorem apply_unitMonomial_le_of_nonneg {i : ℤ} (hi : 0 ≤ i) (a : K) :
    w (t i a) ≤ v (t i a) := by
  simpa using apply_unitMonomial_le_zpow_mul' huv hτ (m := 0) (by simpa) a

end Comparison

section Normalized

/-! In this section, the leading term of `y` for `v` is `1`, with all other terms in negative
exponents, and the leading term of `uᵐ τ(b) y` for `w` is `1`, with all other terms in positive
exponents. So the leading exponents of `y` are `0` for `v` and `-m` for `w`. -/

variable [Nontrivial R] (hv : IsTeichmullerAbs u τ v) (hw : IsTeichmullerAbs u τ w)
  (huv : w u ≤ v u) (hτ : ∀ a, v (τ a) = w (τ a)) (hδv : v u ≤ δ) (hδ1 : δ < 1)
  (hd : SumsDense u τ v w)
  (hy : IsLed u τ v {i | i < 0} δ 1 (y - 1)) {m : ℤ} {b : K} (hb : b ≠ 0)
  (hgy : IsLed u τ w {i | 0 < i} δ 1 (unitMonomial u τ m b * y - 1))

private theorem apply_le_one_of_isLed_sub_one (hv : IsTeichmullerAbs u τ v)
    (hy : IsLed u τ v J δ 1 (y - 1)) : v y ≤ 1 := by
  simpa using (hv.isNonarchimedean (y - 1) 1).trans (max_le hy.1 v.map_one.le)

include hw hb hgy in
private theorem apply_le_apply_unitMonomial_inv : w y ≤ w (t (-m) b⁻¹) := by
  have h : y = t (-m) b⁻¹ * (t m b * y) := by
    linear_combination -y * unitMonomial_mul_unitMonomial_neg_inv (u := u) (τ := τ) m hb
  rw [h, map_mul]
  exact (mul_le_of_le_one_right (w.nonneg _) (apply_le_one_of_isLed_sub_one hw hgy))

include hv hw huv hτ hδv hδ1 hd hy hb hgy

/-- Elimination of the terms of `x` with exponents outside `[-m, 0)`, up to small errors. -/
private theorem exists_isLed_and_isLed (hM : 0 < M) (hxv : v x ≤ M)
    (hxw : w x ≤ w (t (-m) b⁻¹) * M) :
    ∃ q, IsLed u τ v {i | i < 0} δ M (x - q * y) ∧
      IsLed u τ w {i | -m ≤ i} δ (w (t (-m) b⁻¹) * M) (x - q * y) := by
  have hδ0 : 0 < δ := (v.pos u.ne_zero).trans_le hδv
  have hδw := huv.trans hδv
  have hinv := unitMonomial_mul_unitMonomial_neg_inv (u := u) (τ := τ) m hb
  obtain ⟨q₁, hq₁, h₁⟩ := exists_isLed_sub_mul hv hw hδv hδw hδ0 hδ1.le hd (.inl rfl) 0
    (fun i a hi ↦ apply_unitMonomial_le_of_nonneg huv hτ (by omega) a)
    (hy.mono fun i ↦ by simp) hM hxv
  have hx₁ : w (t m b * (x - q₁ * y)) ≤ M := by
    have h : w (x - q₁ * y) ≤ w (t (-m) b⁻¹) * M := by
      refine (hw.isNonarchimedean.sub_le_max w.map_neg _ _).trans (max_le hxw ?_)
      rw [map_mul, mul_comm]
      exact mul_le_mul (apply_le_apply_unitMonomial_inv hw hb hgy) hq₁.1 (w.nonneg _) (w.nonneg _)
    rw [map_mul]
    refine (mul_le_mul_of_nonneg_left h (w.nonneg _)).trans_eq ?_
    rw [← mul_assoc, ← map_mul, hinv, w.map_one, one_mul]
  obtain ⟨q₂, hq₂, h₂⟩ := exists_isLed_sub_mul hw hv hδw hδv hδ0 hδ1.le
    hd.symm (.inr rfl) 1
    (fun i a hi ↦ apply_unitMonomial_le_of_nonpos huv hτ (by omega) a)
    (y := t m b * y) (hgy.mono fun i ↦ by simp) hM hx₁
  refine ⟨q₁ + q₂, ?_, ?_⟩
  · have hy' : IsLed u τ v {i | i ≤ 0} δ 1 y := by
      rw [← sub_add_cancel y 1]
      refine .add hv hδv hδ1.le (hy.mono fun i (hi : i < 0) ↦ hi.le) ?_
      have h1 : t 0 1 = 1 := by simp [unitMonomial_def]
      rw [← h1]
      exact .monomial hδ0.le (by simp) (by rw [h1, v.map_one])
    have h := IsLed.mul hv hδv hδ1.le hq₂ hy' (J'' := {i | i < 0}) fun i hi j hj ↦ by
      simp only [mem_ofPred_eq] at hi hj ⊢
      omega
    rw [add_mul, ← sub_sub]
    exact .sub hv hδv hδ1.le (h₁.mono fun i ↦ by simp) (by rwa [mul_one] at h)
  · have h := h₂.monomial_mul hw hδw hδ1.le (i := -m) (a := b⁻¹) (J' := {i | -m ≤ i})
      fun j hj ↦ by
        simp only [mem_ofPred_eq] at hj ⊢
        omega
    convert h using 1
    linear_combination (q₁ * y + q₂ * y - x) * hinv

/-- If the terms of `z` with exponents in `[-m, 0)` dominate for `v` but not for `w`, then this can
be corrected by subtracting a multiple of `y`. -/
private theorem exists_isLed_lt_right (hzv : IsLed u τ v {i | i < 0} δ M z)
    (hlt : δ * M < v z) (hle : w z ≤ δ * (w (t (-m) b⁻¹) * M)) :
    ∃ q M', v (q * y) ≤ δ * M ∧ IsLed u τ w {i | -m ≤ i} δ M' (z - q * y) ∧
      δ * M' < w (z - q * y) := by
  have hδ0 : 0 < δ := (v.pos u.ne_zero).trans_le hδv
  have hδw := huv.trans hδv
  have hinv := unitMonomial_mul_unitMonomial_neg_inv (u := u) (τ := τ) m hb
  have hρ0 := one_pos.trans_le (one_le_div_apply_unit huv)
  have hg : 0 < v (t m b) := v.pos_iff.2 (left_ne_zero_of_mul_eq_one hinv)
  have hsmall : w (t m b * z) * v (t m b * y) ≤ δ * (v (t m b) * M) := by
    have h1 : w (t m b * z) ≤ δ * M := by
      rw [map_mul]
      refine (mul_le_mul_of_nonneg_left hle (w.nonneg _)).trans_eq ?_
      have h := congrArg w hinv
      rw [map_mul, w.map_one] at h
      linear_combination (δ * M) * h
    rw [map_mul v, mul_left_comm δ, mul_comm]
    exact mul_le_mul (mul_le_of_le_one_right hg.le (apply_le_one_of_isLed_sub_one hv hy)) h1
      (w.nonneg _) hg.le
  obtain ⟨q, M', hq, h₁, h₂⟩ := exists_isLed_lt hw hv hδw hδv hδ0 hδ1 hd.symm (.inr rfl) 1
    (fun i a hi ↦ apply_unitMonomial_le_of_nonpos huv hτ (by omega) a)
    (y := t m b * y) (hgy.mono fun i ↦ by simp) (zpow_nonneg hρ0.le m)
    (fun i hi a ↦ apply_unitMonomial_le_zpow_mul huv hτ (le_of_lt hi) a)
    (hzv.monomial_mul hv hδv hδ1.le (i := m) (a := b) (J' := {i | i < m}) fun j hj ↦ by
      simp only [mem_ofPred_eq] at hj ⊢
      omega)
    (by rw [map_mul, mul_left_comm]; exact mul_lt_mul_of_pos_left hlt hg) hsmall
  have hz' : z - q * y = t (-m) b⁻¹ * (t m b * z - q * (t m b * y)) := by
    linear_combination (q * y - z) * hinv
  refine ⟨q, w (t (-m) b⁻¹) * M', ?_, ?_, ?_⟩
  · rw [mul_left_comm, map_mul, mul_left_comm δ] at hq
    exact le_of_mul_le_mul_left hq hg
  · rw [hz']
    refine h₁.monomial_mul hw hδw hδ1.le fun j hj ↦ ?_
    simp only [mem_ofPred_eq] at hj ⊢
    omega
  · rw [hz', map_mul, mul_left_comm]
    exact mul_lt_mul_of_pos_left h₂ (w.pos_iff.2 (right_ne_zero_of_mul_eq_one hinv))

/-- If the terms of `z` with exponents in `[-m, 0)` dominate for `v` or for `w`, then this can be
achieved for `v` and `w` at once by subtracting a multiple of `y`. -/
private theorem exists_isLed_lt_and_isLed_lt (hzv : IsLed u τ v {i | i < 0} δ M z)
    (hzw : IsLed u τ w {i | -m ≤ i} δ (w (t (-m) b⁻¹) * M) z)
    (h : δ * M < v z ∨ δ * (w (t (-m) b⁻¹) * M) < w z) :
    ∃ q M₁ M₂, (IsLed u τ v {i | i < 0} δ M₁ (z - q * y) ∧ δ * M₁ < v (z - q * y)) ∧
      IsLed u τ w {i | -m ≤ i} δ M₂ (z - q * y) ∧ δ * M₂ < w (z - q * y) := by
  have hδw := huv.trans hδv
  have hρ0 := one_pos.trans_le (one_le_div_apply_unit huv)
  by_cases hv' : δ * M < v z
  · by_cases hw' : δ * (w (t (-m) b⁻¹) * M) < w z
    · exact ⟨0, M, _, by simpa using ⟨hzv, hv'⟩, by simpa using ⟨hzw, hw'⟩⟩
    obtain ⟨q, M', hq, h'⟩ := exists_isLed_lt_right hv hw huv hτ hδv hδ1 hd hy hb hgy hzv hv'
      (not_lt.1 hw')
    exact ⟨q, M, M', ⟨hzv.sub hv hδv hδ1.le (.of_le hδ1.le hzv.nonneg hq),
      hv'.trans_eq (hv.isNonarchimedean.sub_eq_left_of_lt v.map_neg (hq.trans_lt hv')).symm⟩, h'⟩
  · have hw' := h.resolve_left hv'
    obtain ⟨q, M', hq, h₁, h₂⟩ := exists_isLed_lt hv hw hδv hδw ((v.pos u.ne_zero).trans_le hδv) hδ1
      hd (.inl rfl) 0 (fun i a hi ↦ apply_unitMonomial_le_of_nonneg huv hτ (by omega) a)
      (hy.mono fun i ↦ by simp) (zpow_nonneg hρ0.le m)
      (fun i hi a ↦ apply_unitMonomial_le_zpow_mul' huv hτ hi a) hzw hw' (by
        rw [mul_left_comm, mul_comm]
        exact mul_le_mul (apply_le_apply_unitMonomial_inv hw hb hgy) (not_lt.1 hv') (v.nonneg _)
          (w.nonneg _))
    exact ⟨q, M', _, ⟨h₁.mono fun i ↦ by simp, h₂⟩,
      hzw.sub hw hδw hδ1.le (.of_le hδ1.le hzw.nonneg hq),
      hw'.trans_eq (hw.isNonarchimedean.sub_eq_left_of_lt w.map_neg (hq.trans_lt hw')).symm⟩

/-- **Division with remainder**, in normalized form: every `x` is congruent modulo `y` to `0` or to
an element whose leading exponent for `v` is negative and whose leading exponent for `w` is at
least `-m`. -/
private theorem exists_remainder
    (hclosed : (∀ ε > 0, ∃ q, v (x - q * y) ≤ ε ∧ w (x - q * y) ≤ ε) → y ∣ x) :
    ∃ q, x - q * y = 0 ∨ ∃ M₁ M₂,
      (IsLed u τ v {i | i < 0} δ M₁ (x - q * y) ∧ δ * M₁ < v (x - q * y)) ∧
        IsLed u τ w {i | -m ≤ i} δ M₂ (x - q * y) ∧ δ * M₂ < w (x - q * y) := by
  have hδ0 : 0 < δ := (v.pos u.ne_zero).trans_le hδv
  set G := w (t (-m) b⁻¹)
  have hG : 0 < G := w.pos_iff.2 fun h ↦ by
    simpa [h] using unitMonomial_mul_unitMonomial_neg_inv (u := u) (τ := τ) m hb
  by_contra! H
  obtain ⟨M, hM, hxv, hxw⟩ : ∃ M > 0, v x ≤ M ∧ w x ≤ G * M :=
    ⟨max 1 (max (v x) (w x / G)), by positivity, by simp,
      (div_le_iff₀' hG).1 ((le_max_right _ _).trans (le_max_right _ _))⟩
  -- otherwise the remainder could be made arbitrarily small
  have key (n : ℕ) : ∃ q, v (x - q * y) ≤ δ ^ n * M ∧ w (x - q * y) ≤ G * (δ ^ n * M) := by
    induction n with
    | zero => exact ⟨0, by simpa using hxv, by simpa using hxw⟩
    | succ n ih =>
      obtain ⟨q, hqv, hqw⟩ := ih
      obtain ⟨q', hv', hw'⟩ := exists_isLed_and_isLed hv hw huv hτ hδv hδ1 hd hy hb hgy
        (mul_pos (pow_pos hδ0 n) hM) hqv hqw
      refine ⟨q + q', ?_⟩
      rw [add_mul, ← sub_sub]
      by_contra hcon
      rw [not_and_or, not_le, not_le] at hcon
      obtain ⟨q'', M₁, M₂, ⟨h₁, h₁'⟩, h₂, h₂'⟩ := exists_isLed_lt_and_isLed_lt hv hw huv hτ hδv hδ1
        hd hy hb hgy hv' hw' (hcon.imp (fun h ↦ by convert h using 1; ring)
          fun h ↦ by convert h using 1; ring)
      rw [show x - q * y - q' * y - q'' * y = x - (q + q' + q'') * y by ring] at h₁ h₁' h₂ h₂'
      exact ((H _).2 _ _ ⟨h₁, h₁'⟩ h₂).not_gt h₂'
  obtain ⟨q, rfl⟩ := hclosed fun ε hε ↦ by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε (by positivity : 0 < max 1 G * M)) hδ1
    rw [lt_div_iff₀ (by positivity)] at hn
    obtain ⟨q, hqv, hqw⟩ := key n
    have hnM : 0 ≤ δ ^ n * M := by positivity
    refine ⟨q, hqv.trans (le_trans ?_ hn.le), hqw.trans (le_trans ?_ hn.le)⟩
    · nlinarith [le_max_left 1 G]
    · nlinarith [le_max_right 1 G]
  exact (H q).1 (by ring)

end Normalized

/-! ### Leading exponents -/

/-- The terms of a finite sum of monomials that are smaller than `M` are uniformly smaller, by a
factor `δ < 1`. -/
private theorem exists_forall_apply_unitMonomial_le (hv : IsTeichmullerAbs u τ v) (hM : 0 < M)
    (d : ℤ →₀ K) : ∃ δ, v u ≤ δ ∧ δ < 1 ∧
      ∀ i ∈ d.support, v (t i (d i)) < M → v (t i (d i)) ≤ δ * M := by
  obtain ⟨m, hum, hmM, hm⟩ := (d.support.image fun i ↦ v (t i (d i))).exists_left_gap
    (mul_lt_of_lt_one_left hM hv.apply_unit_lt_one)
  obtain ⟨δ, rfl⟩ : ∃ δ, δ * M = m := ⟨m / M, div_mul_cancel₀ m hM.ne'⟩
  exact ⟨δ, (lt_of_mul_lt_mul_right hum hM.le).le, lt_of_mul_lt_mul_right (by rwa [one_mul]) hM.le,
    fun i hi h ↦ (hm _ (Finset.mem_image_of_mem _ hi) h).le⟩

/-- For a finite approximation `∑ᵢ uⁱ τ(dᵢ)` of `z ≠ 0`, there is a last term in the direction
`e = ±1` that has the absolute value of `z`. After division by this term, all other terms of `z` lie
in the opposite direction, up to small errors. -/
private theorem exists_leading [Nontrivial R] (hv : IsTeichmullerAbs u τ v) {e : ℤ}
    (he : e = 1 ∨ e = -1) (hz : z ≠ 0) {d : ℤ →₀ K} (hzd : v (z - d.sum t) ≤ v u * v z) :
    ∃ n, d n ≠ 0 ∧ v (t n (d n)) = v z ∧ (∀ i, e * n < e * i → v (t i (d i)) < v z) ∧
      ∃ δ < 1, v u ≤ δ ∧ IsLed u τ v {i | e * i < 0} δ 1 (t (-n) (d n)⁻¹ * z - 1) := by
  have hz0 : 0 < v z := v.pos_iff.2 hz
  have hu0 : 0 < v u := v.pos_iff.2 u.ne_zero
  have hu1 := hv.apply_unit_lt_one
  have hlt : v (z - d.sum t) < v z := hzd.trans_lt (mul_lt_of_lt_one_left hz0 hu1)
  have hsum : v (d.sum t) = v z := by
    simpa using hv.isNonarchimedean.sub_eq_left_of_lt v.map_neg hlt
  obtain ⟨δ, hδu, hδ1, hδ⟩ := exists_forall_apply_unitMonomial_le hv hz0 d
  have hle (i : ℤ) : v (t i (d i)) ≤ v z := (hv.apply_monomial_le_apply_sum d i).trans_eq hsum
  have hT : (d.support.filter fun i ↦ v (t i (d i)) = v z).Nonempty := by
    have hd : d.support.Nonempty := Finsupp.support_nonempty_iff.2 fun h ↦
      hz0.ne (by simpa [h] using hsum)
    obtain ⟨i, hi, h⟩ := hv.isNonarchimedean.finset_image_add_of_nonempty (fun i ↦ t i (d i)) hd
    rw [← sum_unitMonomial_eq subset_rfl, hsum] at h
    exact ⟨i, Finset.mem_filter.2 ⟨hi, (hle i).antisymm h⟩⟩
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image _ (fun i ↦ e * i) hT
  have hnz := (Finset.mem_filter.1 hn).2
  have hdn : d n ≠ 0 := fun h ↦ hz0.ne (by simpa [h] using hnz)
  have hlt' (i : ℤ) (hi : e * n < e * i) : v (t i (d i)) < v z := by
    refine (hle i).lt_of_ne fun h ↦ hi.not_ge (hmax i (Finset.mem_filter.2 ⟨?_, h⟩))
    exact Finsupp.mem_support_iff.2 fun h0 ↦ hz0.ne (by simpa [h0] using h)
  refine ⟨n, hdn, hnz, hlt', δ, hδ1, hδu, ?_⟩
  have hinv := unitMonomial_mul_unitMonomial_neg_inv (u := u) (τ := τ) n hdn
  have hδ0 := hu0.trans_le hδu
  have hrest : IsLed u τ v {i | e * i < e * n} δ (v z) (z - t n (d n)) := by
    rw [← Finsupp.add_sum_erase d n _ (Finset.mem_filter.1 hn).1] at hzd
    rw [show z - t n (d n) = (z - (t n (d n) + (d.erase n).sum t)) + (d.erase n).sum t by ring]
    refine .add hv hδu hδ1.le (.of_le hδ1.le hz0.le
      (hzd.trans (mul_le_mul_of_nonneg_right hδu hz0.le)))
      (.sum hv hδu hδ1.le hz0.le fun i hi ↦ ?_)
    obtain ⟨hin, hi⟩ := Finset.mem_erase.1 (by simpa using hi : i ∈ d.support.erase n)
    rw [Finsupp.erase_ne hin]
    rcases lt_or_ge (e * i) (e * n) with h | h
    · exact .monomial hδ0.le (show i ∈ {i | e * i < e * n} from h) (hle i)
    · exact .of_le hδ1.le hz0.le (hδ i hi (hlt' i (h.lt_of_ne fun h ↦ hin (by
        rcases he with rfl | rfl <;> omega))))
  have h := hrest.monomial_mul hv hδu hδ1.le (i := -n) (a := (d n)⁻¹) (J' := {i | e * i < 0})
    fun j hj ↦ by
      simp only [mem_ofPred_eq, mul_add, mul_neg] at hj ⊢
      omega
  have h1 := congrArg v hinv
  rw [map_mul, hnz, v.map_one, mul_comm] at h1
  rw [h1] at h
  convert h using 1
  linear_combination hinv

/-- The exponent of a leading term lies in every set of exponents whose terms dominate. -/
private theorem IsLed.mem_of_apply_eq (hv : IsTeichmullerAbs u τ v) (hδ : v u ≤ δ) (hδ1 : δ ≤ 1)
    (hz : IsLed u τ v J δ M z) (hlt : δ * M < v z) {d : ℤ →₀ K}
    (hzd : v (z - d.sum t) ≤ v u * v z) {n : ℤ} (hn : v (t n (d n)) = v z) : n ∈ J := by
  by_contra h
  refine (hz.apply_monomial_le_of_notMem hv hδ hδ1 (hzd.trans ?_) h).not_gt (hn ▸ hlt)
  exact mul_le_mul hδ hz.1 (v.nonneg _) ((v.nonneg _).trans hδ)

/-- The leading exponents `m ≤ n` of `z ≠ 0` for the two absolute values. -/
private theorem exists_leading_pair [Nontrivial R] (hv : IsTeichmullerAbs u τ v)
    (hw : IsTeichmullerAbs u τ w) (huv : w u ≤ v u) (hτ : ∀ a, v (τ a) = w (τ a))
    (hd : SumsDense u τ v w) (hz : z ≠ 0) :
    ∃ (m n : ℤ) (a b : K) (δ : ℝ), m ≤ n ∧ a ≠ 0 ∧ b ≠ 0 ∧ v u ≤ δ ∧ δ < 1 ∧
      IsLed u τ v {i | i < 0} δ 1 (t (-n) a⁻¹ * z - 1) ∧
      IsLed u τ w {i | 0 < i} δ 1 (t (-m) b⁻¹ * z - 1) ∧
      (∀ J δ M, v u ≤ δ → δ ≤ 1 → IsLed u τ v J δ M z → δ * M < v z → n ∈ J) ∧
      ∀ J δ M, w u ≤ δ → δ ≤ 1 → IsLed u τ w J δ M z → δ * M < w z → m ∈ J := by
  have hρ := one_le_div_apply_unit huv
  obtain ⟨d, hdv, hdw⟩ := hd z (min (v u * v z) (w u * w z)) (lt_min
    (mul_pos (v.pos u.ne_zero) (v.pos hz)) (mul_pos (w.pos u.ne_zero) (w.pos hz)))
  replace hdv := hdv.trans (min_le_left _ _)
  replace hdw := hdw.trans (min_le_right _ _)
  obtain ⟨n, hn0, hn, hn', δ₁, hδ₁, hδ₁v, h₁⟩ := exists_leading hv (.inl rfl) hz hdv
  obtain ⟨m, hm0, hm, hm', δ₂, hδ₂, -, h₂⟩ := exists_leading hw (.inr rfl) hz hdw
  refine ⟨m, n, d n, d m, max δ₁ δ₂, ?_, hn0, hm0, le_max_of_le_left hδ₁v, max_lt hδ₁ hδ₂,
    (h₁.mono fun i ↦ by simp).mono_delta (le_max_left _ _),
    (h₂.mono fun i ↦ by simp).mono_delta (le_max_right _ _),
    fun J δ M hδ hδ1 h hlt ↦ h.mem_of_apply_eq hv hδ hδ1 hlt hdv hn,
    fun J δ M hδ hδ1 h hlt ↦ h.mem_of_apply_eq hw hδ hδ1 hlt hdw hm⟩
  by_contra! hnm
  have h1 := hn' m (by omega)
  have h2 := hm' n (by omega)
  rw [← hn, apply_unitMonomial_eq_zpow_mul hτ, apply_unitMonomial_eq_zpow_mul hτ, hm] at h1
  exact h1.not_ge (mul_le_mul (zpow_le_zpow_right₀ hρ hnm.le) h2.le (w.nonneg _)
    (zpow_nonneg (zero_le_one.trans hρ) _))

/-- Division with remainder by `y ≠ 0`, where the leading exponents of `y` are `m` and `n`. -/
private theorem exists_sub_mul_eq_zero_or [Nontrivial R] (hv : IsTeichmullerAbs u τ v)
    (hw : IsTeichmullerAbs u τ w) (huv : w u ≤ v u) (hτ : ∀ a, v (τ a) = w (τ a))
    (hδv : v u ≤ δ) (hδ1 : δ < 1)
    (hd : SumsDense u τ v w)
    (hclosed : ∀ x y, (∀ ε > 0, ∃ q, v (x - q * y) ≤ ε ∧ w (x - q * y) ≤ ε) → y ∣ x)
    {m n : ℤ} {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hyv : IsLed u τ v {i | i < 0} δ 1 (t (-n) a⁻¹ * y - 1))
    (hyw : IsLed u τ w {i | 0 < i} δ 1 (t (-m) b⁻¹ * y - 1)) (x : R) :
    ∃ q, x - q * y = 0 ∨ ∃ M₁ M₂,
      (IsLed u τ v {i | i < n} δ M₁ (x - q * y) ∧ δ * M₁ < v (x - q * y)) ∧
        IsLed u τ w {i | m ≤ i} δ M₂ (x - q * y) ∧ δ * M₂ < w (x - q * y) := by
  have hδw := huv.trans hδv
  have hinv := unitMonomial_mul_unitMonomial_neg_inv (u := u) (τ := τ) n ha
  have hg : t (n - m) (b⁻¹ * a) * (t (-n) a⁻¹ * y) = t (-m) b⁻¹ * y := by
    rw [← mul_assoc, unitMonomial_mul_unitMonomial, mul_assoc, mul_inv_cancel₀ ha, mul_one]
    congr 2
    ring
  obtain ⟨q, h⟩ := exists_remainder hv hw huv hτ hδv hδ1 hd hyv
    (mul_ne_zero (inv_ne_zero hb) ha) (hg ▸ hyw) (x := t (-n) a⁻¹ * x) (hclosed _ _)
  have hr : x - q * y = t n a * (t (-n) a⁻¹ * x - q * (t (-n) a⁻¹ * y)) := by
    linear_combination (q * y - x) * hinv
  refine ⟨q, h.imp (fun h ↦ by rw [hr, h, mul_zero]) ?_⟩
  rintro ⟨M₁, M₂, ⟨h₁, h₁'⟩, h₂, h₂'⟩
  refine ⟨v (t n a) * M₁, w (t n a) * M₂, ⟨hr ▸ h₁.monomial_mul hv hδv hδ1.le fun j hj ↦ ?_, ?_⟩,
    hr ▸ h₂.monomial_mul hw hδw hδ1.le fun j hj ↦ ?_, ?_⟩
  · simp only [mem_ofPred_eq] at hj ⊢
    omega
  · rw [hr, map_mul, mul_left_comm]
    exact mul_lt_mul_of_pos_left h₁' (v.pos_iff.2 (left_ne_zero_of_mul_eq_one hinv))
  · simp only [mem_ofPred_eq] at hj ⊢
    omega
  · rw [hr, map_mul, mul_left_comm]
    exact mul_lt_mul_of_pos_left h₂' (w.pos_iff.2 (left_ne_zero_of_mul_eq_one hinv))

end Division

/-- **A criterion for principal ideal rings.** Let `v` and `w` be Teichmüller absolute values of `R`
for the unit `u` and the multiplicative map `τ : K → R` from a field `K`. Suppose that `v` and `w`
agree on the image of `τ`. Suppose also that, for the topology of the single norm
`x ↦ max (v x) (w x)`, finite sums of monomials `uⁱ τ(a)` are dense and principal ideals are closed:
approximations are for `v` and `w` at once. Then `R` is a principal ideal ring. -/
public theorem _root_.Units.IsTeichmullerAbs.isPrincipalIdealRing (hv : IsTeichmullerAbs u τ v)
    (hw : IsTeichmullerAbs u τ w) (hτ : ∀ a, v (τ a) = w (τ a))
    (hd : ∀ (x : R) (ε : ℝ), 0 < ε →
      ∃ d : ℤ →₀ K, v (x - d.sum t) ≤ ε ∧ w (x - d.sum t) ≤ ε)
    (hclosed : ∀ x y, (∀ ε > 0, ∃ q, v (x - q * y) ≤ ε ∧ w (x - q * y) ≤ ε) → y ∣ x) :
    IsPrincipalIdealRing R := by
  classical
  wlog huv : w u ≤ v u generalizing v w
  · exact this hw hv (fun a ↦ (hτ a).symm) (fun x ε hε ↦ (hd x ε hε).imp fun _ h ↦ h.symm)
      (fun x y h ↦ hclosed x y fun ε hε ↦ (h ε hε).imp fun _ h ↦ h.symm) (le_of_not_ge huv)
  rcases subsingleton_or_nontrivial R
  · exact ⟨fun I ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  choose! m n a b δ hmn ha hb hδv hδ1 hyv hyw hn hm using
    fun (z : R) (hz : z ≠ 0) ↦ exists_leading_pair hv hw huv hτ hd hz
  refine isPrincipalIdealRing_of_forall_exists_sub_mul_lt
    (fun z ↦ if z = 0 then 0 else (n z - m z).toNat + 1) fun x y hy ↦ ?_
  obtain ⟨q, h⟩ := exists_sub_mul_eq_zero_or hv hw huv hτ (hδv y hy) (hδ1 y hy) hd hclosed
    (ha y hy) (hb y hy) (hyv y hy) (hyw y hy) x
  refine ⟨q, ?_⟩
  by_cases hr : x - q * y = 0
  · simp [hr, hy]
  obtain ⟨M₁, M₂, ⟨h₁, h₁'⟩, h₂, h₂'⟩ := h.resolve_left hr
  have h1 : n (x - q * y) < n y := hn _ hr _ _ _ (hδv y hy) (hδ1 y hy).le h₁ h₁'
  have h2 : m y ≤ m (x - q * y) := hm _ hr _ _ _ (huv.trans (hδv y hy)) (hδ1 y hy).le h₂ h₂'
  have := hmn _ hr
  simp only [hr, hy, ite_false]
  omega

end TauCeti
