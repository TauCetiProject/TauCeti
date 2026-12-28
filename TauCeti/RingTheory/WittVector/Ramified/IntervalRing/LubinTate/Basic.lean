/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.TeichmullerMonomial

import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import TauCeti.RingTheory.Robba.Basic
import TauCeti.Topology.MetricSpace.Ultra.Completion

/-!
# The Teichmüller series attached to the Lubin–Tate universal cover

Let `O` be a local ring with finite residue field of cardinality `q` and maximal ideal generated
by a nonzerodivisor `π`. Let `A` be a commutative `O`-algebra with `π = 0` and a
power-multiplicative ring seminorm `f`. For a family `x : ℤ → A` with `x (i + 1) ^ q = x i`
and `f (x 0) < 1`, take the series `∑ᵢ πⁱ [x i]` with Teichmüller representatives. If `A` is
perfect, such a family is determined by `a = x 0`, and the series is

```text
Θ(a) = ∑ᵢ πⁱ [a ^ (q⁻ⁱ)],    i ∈ ℤ.
```

In Proposition II.2.2, Fargues and Scholze use this series to identify the Lubin–Tate
universal cover with the global sections of `O(1)` on the relative Fargues–Fontaine curve.
This file proves that the series converges on every annulus, that it is an eigenvector of the
Frobenius for the eigenvalue `π`, and estimates for its norm. They are used in
`TauCeti.RingTheory.WittVector.Ramified.IntervalRing.LubinTate.Eigenspace` to show that these series
are all eigenvectors if `A` is perfect and complete.

The map `Θ` is not additive for the addition of `A`. It is an isometry on `{f < 1}` in the following
sense: if `f(a), f(b) < 1`, then `‖Θ(a) - Θ(b)‖ = ‖Θ(a - b)‖`.

## Main definitions

* `TauCeti.RamifiedWittVector.lubinTateSeries`: the series `Θ(a)` in `B_[r,s]`, for perfect `A`.

## Main results

* `IsPowMul.summable_teichmullerMonomial_iff`: the series of a family `x` is summable in the
  interval ring if and only if `f (x 0) < 1`.
* `IsPowMul.intervalRingFrobenius_tsum_teichmullerMonomial`: it has the eigenvalue `π` under the
  Frobenius from `[q r, q s]` to `[r, s]`.
* `TauCeti.RamifiedWittVector.norm_lubinTateSeries_eq_iSup`: `‖Θ(a)‖` is the supremum of the
  norms of the terms.
* `TauCeti.RamifiedWittVector.exists_apply_le_of_norm_lubinTateSeries_le`: for `f(a) < 1`, a bound
  for `‖Θ(a)‖` gives a uniform bound `m < 1` for `f(a)`.
* `TauCeti.RamifiedWittVector.exists_norm_lubinTateSeries_add_sub_sub_le`: a uniform estimate for
  `Θ(a + b) - Θ(a) - Θ(b)`.
* `TauCeti.RamifiedWittVector.norm_lubinTateSeries_sub_lubinTateSeries`:
  `‖Θ(a) - Θ(b)‖ = ‖Θ(a - b)‖` for `f(a), f(b) < 1`.
* `TauCeti.RamifiedWittVector.lubinTateSeries_injOn`: if `f` is a norm, then `Θ` is injective on
  `{f < 1}`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition II.2.2, p. 60.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing Filter Topology

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c r s : ℝ}
  (hpow : IsPowMul f) (hπ : algebraMap O A π = 0) (hc : c ∈ Set.Ioo 0 1)
  (hr : 0 < r) (hs : 0 < s)

local notation "q" => Nat.card (ResidueField O)
local notation "B" => IntervalRing hpow hπ hc hr hs
local notation "t" => teichmullerMonomial hpow hπ hc hr hs

/-! ### The series of a compatible family -/

section Family

variable (x : ℤ → A)

/-- If `x (i + 1) ^ q = x i` for all `i`, the Teichmüller series `∑ᵢ πⁱ [x i]` over `i : ℤ` is
summable in the interval ring if and only if `f (x 0) < 1`. -/
theorem _root_.IsPowMul.summable_teichmullerMonomial_iff (hx : ∀ i, x (i + 1) ^ q = x i) :
    (Summable fun i : ℤ ↦ t i (x i)) ↔ f (x 0) < 1 := by
  refine ⟨fun h ↦ ?_, fun hx₀ ↦ ?_⟩
  · -- If `1 ≤ f (x 0)`, the terms of index `-n` have norm at least `1`.
    by_contra! hx₀
    have hx' (n : ℕ) : 1 ≤ f (x (-n)) := by
      induction n with
      | zero => simpa using hx₀
      | succ n ih =>
        rw [← hx, Nat.cast_succ, neg_add, neg_add_cancel_right, hpow _ Nat.card_pos]
        exact one_le_pow₀ ih
    have h' := (h.comp_injective (i := fun n : ℕ ↦ -(n : ℤ)) fun m n hmn ↦ by
      simpa using hmn).tendsto_atTop_zero.norm
    rw [norm_zero] at h'
    obtain ⟨n, hn⟩ := (h'.eventually_lt_const one_pos).exists
    refine hn.not_ge ?_
    rw [Function.comp_apply, norm_teichmullerMonomial]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_zpow_of_nonpos₀ hc.1 hc.2.le (by omega))
      (le_max_of_le_left (Real.one_le_rpow (hx' n) hr.le))
  have hq : 1 < q := Finite.one_lt_card
  have ht : ‖t 0 (x 0)‖ < 1 := by
    rw [norm_teichmullerMonomial, zpow_zero, one_mul]
    exact max_lt (Real.rpow_lt_one (apply_nonneg f _) hx₀ hr)
      (Real.rpow_lt_one (apply_nonneg f _) hx₀ hs)
  have ha : (fun i ↦ t 0 (x i)) ∈ TauCeti.annularCoeff B 0 := by
    refine TauCeti.mem_annularCoeff_of_pow_eq (d := 1)
      (isPowMul_norm_intervalRing hpow hπ hc hr hs) hq ?_ ?_
    · intro i
      have h := hx (i - 1)
      rw [sub_add_cancel] at h
      simp [← h]
    · intro j
      rw [Subsingleton.elim j 0]
      exact ht
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (TauCeti.laurentConvergesAt_iff.mp
    (TauCeti.mem_annularCoeff.mp ha c hc.1 hc.1 hc.2)).congr fun i ↦ ?_
  simp only [norm_teichmullerMonomial, zpow_zero, one_mul, mul_comm]

local notation "hr'" => (mul_pos (Nat.cast_pos.mpr Nat.card_pos) hr : 0 < (q : ℝ) * r)
local notation "hs'" => (mul_pos (Nat.cast_pos.mpr Nat.card_pos) hs : 0 < (q : ℝ) * s)

/-- The Frobenius on the rescaled interval sends the Teichmüller series to `π` times the
series on the original interval. -/
theorem _root_.IsPowMul.intervalRingFrobenius_tsum_teichmullerMonomial
    (hx : ∀ i, x (i + 1) ^ q = x i) :
    intervalRingFrobenius hpow hπ hc hr hs
        (∑' i : ℤ, teichmullerMonomial hpow hπ hc hr' hs' i (x i)) =
      algebraMap O B π * ∑' i : ℤ, t i (x i) := by
  by_cases hx₀ : f (x 0) < 1
  · have h := (hpow.summable_teichmullerMonomial_iff hπ hc hr hs x hx).2 hx₀
    rw [((hpow.summable_teichmullerMonomial_iff hπ hc hr' hs' x hx).2 hx₀).map_tsum _
      continuous_intervalRingFrobenius, ← h.tsum_mul_left]
    refine (Equiv.addRight (1 : ℤ)).tsum_eq _ |>.symm.trans (tsum_congr fun i ↦ ?_)
    rw [Equiv.coe_addRight, intervalRingFrobenius_teichmullerMonomial, hx,
      algebraMap_self_mul_teichmullerMonomial]
  · rw [tsum_eq_zero_of_not_summable
        (hx₀ ∘ (hpow.summable_teichmullerMonomial_iff hπ hc hr' hs' x hx).1),
      tsum_eq_zero_of_not_summable
        (hx₀ ∘ (hpow.summable_teichmullerMonomial_iff hπ hc hr hs x hx).1),
      map_zero, mul_zero]

end Family

/-! ### The series of an element of a perfect algebra -/

variable [PerfectRing A (Nat.card (ResidueField O))]

/-- The iterated `q`-th powers and `q`-th roots on `A`. -/
local notation "ψ" => powMulEquiv A q

omit [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [Algebra O A] in
/-- The `q`-th power of the `(i + 1)`-st iterated `q`-th root is the `i`-th one, for `i : ℤ`. -/
theorem zpow_powMulEquiv_neg_add_one_pow (a : A) (i : ℤ) :
    ((ψ ^ (-(i + 1))) a) ^ q = (ψ ^ (-i)) a := by
  rw [← powMulEquiv_apply, ← MulAut.mul_apply, ← zpow_one_add]
  congr 2
  ring

/-- **The Teichmüller series** `Θ(a) = ∑ᵢ πⁱ [a ^ (q⁻ⁱ)]` over `i : ℤ` in the interval ring
`B_[r,s]`, for an element `a` of a perfect algebra. It converges for `f(a) < 1`. -/
noncomputable def lubinTateSeries (a : A) : B :=
  ∑' i : ℤ, t i ((ψ ^ (-i)) a)

local notation "Θ" => lubinTateSeries hpow hπ hc hr hs

theorem lubinTateSeries_def (a : A) : Θ a = ∑' i : ℤ, t i ((ψ ^ (-i)) a) :=
  (rfl)

@[simp]
theorem lubinTateSeries_zero : Θ 0 = 0 := by
  simp [lubinTateSeries_def]

variable {hpow hπ hc hr hs} {a b : A}

variable (hpow hπ hc hr hs) in
/-- The series `Θ(a)` converges if and only if `f(a) < 1`. -/
theorem summable_lubinTateSeries_iff :
    (Summable fun i : ℤ ↦ t i ((ψ ^ (-i)) a)) ↔ f a < 1 := by
  have h := hpow.summable_teichmullerMonomial_iff hπ hc hr hs (fun i ↦ (ψ ^ (-i)) a)
    (zpow_powMulEquiv_neg_add_one_pow a)
  rwa [neg_zero, zpow_zero, MulAut.one_apply] at h

variable (hpow hπ hc hr hs) in
theorem summable_lubinTateSeries (ha : f a < 1) :
    Summable fun i : ℤ ↦ t i ((ψ ^ (-i)) a) :=
  (summable_lubinTateSeries_iff hpow hπ hc hr hs).2 ha

/-- For `f(a) ≥ 1` the series does not converge, and `Θ(a)` is zero by convention. -/
theorem lubinTateSeries_eq_zero_of_one_le (ha : 1 ≤ f a) : Θ a = 0 :=
  tsum_eq_zero_of_not_summable (ha.not_gt ∘ (summable_lubinTateSeries_iff hpow hπ hc hr hs).1)

/-- The restriction of the series `Θ(a)` to a smaller annulus is the series `Θ(a)`. -/
@[simp]
theorem intervalRingRestrict_lubinTateSeries {r' s' : ℝ} (h₁ : r ≤ r') (h₁₂ : r' ≤ s')
    (h₂ : s' ≤ s) (a : A) :
    intervalRingRestrict hpow hπ hc hr hs h₁ h₁₂ h₂ (Θ a) = lubinTateSeries hpow hπ hc _ _ a := by
  rcases lt_or_ge (f a) 1 with ha | ha
  · rw [lubinTateSeries_def, (summable_lubinTateSeries hpow hπ hc hr hs ha).map_tsum _
      (continuous_intervalRingRestrict h₁ h₁₂ h₂), lubinTateSeries_def]
    simp only [intervalRingRestrict_teichmullerMonomial]
  · rw [lubinTateSeries_eq_zero_of_one_le ha, lubinTateSeries_eq_zero_of_one_le ha, map_zero]

/-- **The series `Θ(a)` is an eigenvector of the Frobenius for the eigenvalue `π`.** -/
@[simp]
theorem intervalRingFrobenius_lubinTateSeries (a : A) :
    intervalRingFrobenius hpow hπ hc hr hs (lubinTateSeries hpow hπ hc _ _ a) =
      algebraMap O B π * Θ a :=
  hpow.intervalRingFrobenius_tsum_teichmullerMonomial hπ hc hr hs _
    (zpow_powMulEquiv_neg_add_one_pow a)

/-- Multiplication by `π` on the series corresponds to the `q`-th power on `A`. -/
theorem lubinTateSeries_pow (a : A) : Θ (a ^ q) = algebraMap O B π * Θ a := by
  rw [← intervalRingFrobenius_lubinTateSeries]
  rcases lt_or_ge (f a) 1 with ha | ha
  · rw [lubinTateSeries_def, lubinTateSeries_def,
      (summable_lubinTateSeries hpow hπ hc _ _ ha).map_tsum _ continuous_intervalRingFrobenius]
    simp only [intervalRingFrobenius_teichmullerMonomial, map_pow]
  · rw [lubinTateSeries_eq_zero_of_one_le ha, map_zero, lubinTateSeries_eq_zero_of_one_le]
    rw [hpow a Nat.card_pos]
    exact one_le_pow₀ ha

/-- For `f(a) < 1` the series `Θ(a)` is natural in the coefficient algebra. -/
theorem intervalRingMap_lubinTateSeries {A' : Type*} [CommRing A'] [Algebra O A'] {F' : Type*}
    [FunLike F' A' ℝ] [RingSeminormClass F' A' ℝ] {f' : F'} {hpow' : IsPowMul f'}
    {hπ' : algebraMap O A' π = 0} [PerfectRing A' q] {g : A →ₐ[O] A'} (hg : ∀ a, f' (g a) ≤ f a)
    (ha : f a < 1) :
    intervalRingMap hpow hπ hc hr hs hpow' hπ' g hg (Θ a) =
      lubinTateSeries hpow' hπ' hc hr hs (g a) := by
  have h (i : ℤ) : g ((ψ ^ (-i)) a) = (powMulEquiv A' q ^ (-i)) (g a) := by
    obtain ⟨n, rfl | rfl⟩ := i.eq_nat_or_neg
    · refine (powMulEquiv A' q ^ n).injective ?_
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, MulAut.apply_inv_self, ← powMulEquiv_pow,
        ← powMulEquiv_pow, powMulEquiv_apply, ← map_pow, ← powMulEquiv_apply A (q ^ n),
        MulAut.apply_inv_self]
    · rw [neg_neg, zpow_natCast, zpow_natCast, ← powMulEquiv_pow, ← powMulEquiv_pow,
        powMulEquiv_apply, powMulEquiv_apply, map_pow]
  rw [lubinTateSeries_def, (summable_lubinTateSeries hpow hπ hc hr hs ha).map_tsum _
    (continuous_intervalRingMap hg), lubinTateSeries_def]
  simp only [intervalRingMap_teichmullerMonomial, h]

/-! ### The norm of the series -/

/-- The norm of a term of the series `Θ(a)`. -/
theorem norm_teichmullerMonomial_zpow_powMulEquiv (i : ℤ) (a : A) :
    ‖t i ((ψ ^ (-i)) a)‖ =
      c ^ i * max (f a ^ (r * (q : ℝ) ^ (-i))) (f a ^ (s * (q : ℝ) ^ (-i))) := by
  rw [norm_teichmullerMonomial, hpow.apply_zpow_powMulEquiv Nat.card_pos (apply_nonneg f),
    ← Real.rpow_mul (apply_nonneg f a), ← Real.rpow_mul (apply_nonneg f a), mul_comm r, mul_comm s]

/-- For `f(a) < 1` the norm of `Θ(a)` is at least the norm of each term. -/
theorem norm_teichmullerMonomial_le_norm_lubinTateSeries (ha : f a < 1) (i : ℤ) :
    ‖t i ((ψ ^ (-i)) a)‖ ≤ ‖Θ a‖ := by
  refine ge_of_tendsto (summable_lubinTateSeries hpow hπ hc hr hs ha).hasSum.norm ?_
  filter_upwards [eventually_ge_atTop {i}] with S hS
  exact norm_teichmullerMonomial_le_norm_sum hpow hπ hc hr hs (fun i ↦ (ψ ^ (-i)) a)
    (hS (Finset.mem_singleton_self i))

/-- **The norm of `Θ(a)`** is the supremum of the norms of its terms. For `f(a) ≥ 1` the terms are
unbounded, and both sides are zero by convention. -/
theorem norm_lubinTateSeries_eq_iSup (a : A) : ‖Θ a‖ = ⨆ i : ℤ, ‖t i ((ψ ^ (-i)) a)‖ := by
  rcases lt_or_ge (f a) 1 with ha | ha
  · exact (IsUltrametricDist.norm_tsum_le _).antisymm <|
      ciSup_le (norm_teichmullerMonomial_le_norm_lubinTateSeries ha)
  rw [lubinTateSeries_eq_zero_of_one_le ha, norm_zero, Real.iSup_of_not_bddAbove]
  rintro ⟨K, hK⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt K ((one_lt_inv₀ hc.1).2 hc.2)
  refine ((hK ⟨-n, rfl⟩).trans_lt hn).not_ge ?_
  beta_reduce
  rw [norm_teichmullerMonomial_zpow_powMulEquiv, zpow_neg, zpow_natCast, inv_pow]
  exact le_mul_of_one_le_right (inv_nonneg.2 (pow_nonneg hc.1.le n))
    (le_max_of_le_left (Real.one_le_rpow ha (mul_nonneg hr.le (by positivity))))

/-- For `f(a) < 1` the term of index `0` gives a lower bound for the norm of `Θ(a)`. -/
theorem max_rpow_le_norm_lubinTateSeries (ha : f a < 1) : max (f a ^ r) (f a ^ s) ≤ ‖Θ a‖ := by
  have h := norm_teichmullerMonomial_le_norm_lubinTateSeries (hpow := hpow) (hπ := hπ) (hc := hc)
    (hr := hr) (hs := hs) ha 0
  rwa [norm_teichmullerMonomial, zpow_zero, one_mul, neg_zero, zpow_zero, MulAut.one_apply] at h

variable (hpow hπ hc hr hs) in
/-- For `f(a) < 1`, a bound for the norm of `Θ(a)` gives a uniform bound for `f(a)` which is less
than one. -/
theorem exists_apply_le_of_norm_lubinTateSeries_le (K : ℝ) :
    ∃ m ∈ Set.Ioo (0 : ℝ) 1, ∀ a, f a < 1 → ‖Θ a‖ ≤ K → f a ≤ m := by
  have hc0 := hc.1
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / 2 / (|K| + 1) by positivity) hc.2
  have he : 0 < r * (q : ℝ) ^ n := mul_pos hr (pow_pos (Nat.cast_pos.2 Nat.card_pos) n)
  refine ⟨(1 / 2) ^ (r * (q : ℝ) ^ n)⁻¹, ⟨by positivity, Real.rpow_lt_one (by norm_num)
    (by norm_num) (inv_pos.2 he)⟩, fun a ha hK ↦ ?_⟩
  -- Use the term of index `-n` of the series.
  have h := (norm_teichmullerMonomial_le_norm_lubinTateSeries (hpow := hpow) (hπ := hπ) (hc := hc)
    (hr := hr) (hs := hs) ha (-n)).trans hK
  rw [norm_teichmullerMonomial_zpow_powMulEquiv, neg_neg, zpow_natCast, zpow_neg, zpow_natCast,
    inv_mul_le_iff₀ (by positivity)] at h
  rw [Real.le_rpow_inv_iff_of_pos (apply_nonneg f a) (by norm_num) he]
  rw [lt_div_iff₀ (by positivity)] at hn
  calc f a ^ (r * (q : ℝ) ^ n) ≤ c ^ n * K := (le_max_left _ _).trans h
    _ ≤ c ^ n * (|K| + 1) := by
      gcongr
      exact (le_abs_self K).trans (by simp)
    _ ≤ 1 / 2 := hn.le

/-! ### Additivity up to a smaller error -/

/-- The estimate for the coordinates of a term of `Θ(a + b) - Θ(a) - Θ(b)`. -/
private theorem lubinTateSeries_defect_term_le {c m x y r ρ Q : ℝ} {i J : ℤ} {k : ℕ} {T : ℝ}
    (hc : c ∈ Set.Ioo 0 1) (hm : m ∈ Set.Ioo 0 1) (hQ : 1 < Q) (hk : k ≠ 0) (hx : 0 ≤ x)
    (hxm : x ≤ m) (hy : 0 ≤ y) (hym : y ≤ m) (hr : 0 < r) (hrρ : r ≤ ρ)
    (hT : c ^ (i + k) * y ^ (ρ * Q ^ (-(i + k))) ≤ T) :
    c ^ (i + k) * ((y ^ Q ^ (-i)) ^ (ρ / Q ^ k) *
      max (x ^ Q ^ (-i)) (y ^ Q ^ (-i)) ^ (ρ * (1 - 1 / Q ^ k))) ≤
    max (c ^ J) (m ^ (Q ^ (-J) * (r * (1 - 1 / Q))) * T) := by
  have hQ0 : 0 < Q := by positivity
  have hρ := hr.trans_le hrρ
  have hck := zpow_pos hc.1 (i + k)
  have hkQ : 1 - 1 / Q ≤ 1 - 1 / Q ^ k :=
    sub_le_sub_left (one_div_le_one_div_of_le hQ0 (le_self_pow₀ hQ.le hk)) 1
  have hQ1 : 0 < 1 - 1 / Q := sub_pos.2 ((div_lt_one hQ0).2 hQ)
  have hmax : max (x ^ Q ^ (-i)) (y ^ Q ^ (-i)) ≤ m ^ Q ^ (-i) := by
    apply max_le <;> gcongr
  have hy' : (y ^ Q ^ (-i)) ^ (ρ / Q ^ k) = y ^ (ρ * Q ^ (-(i + k))) := by
    rw [← Real.rpow_mul hy, neg_add, zpow_add₀ hQ0.ne', zpow_neg Q k, zpow_natCast]
    congr 1
    ring
  have hexp : 0 ≤ ρ * (1 - 1 / Q ^ k) := mul_nonneg hρ.le (hQ1.le.trans hkQ)
  rcases le_or_gt J (i + k) with h | h
  · refine le_max_of_le_left (le_trans ?_ (zpow_le_zpow_right_of_le_one₀ hc.1 hc.2.le h))
    refine mul_le_of_le_one_right hck.le ((mul_le_of_le_one_left (by positivity) ?_).trans ?_)
    · rw [hy']
      exact Real.rpow_le_one hy (hym.trans hm.2.le) (by positivity)
    · exact Real.rpow_le_one (by positivity)
        (hmax.trans (Real.rpow_le_one hm.1.le hm.2.le (by positivity))) hexp
  · refine le_max_of_le_right ?_
    rw [hy', ← mul_assoc, mul_comm]
    refine mul_le_mul ?_ hT (by positivity) (by have := hm.1; positivity)
    refine (Real.rpow_le_rpow (by positivity) hmax hexp).trans ?_
    rw [← Real.rpow_mul hm.1.le]
    refine Real.rpow_le_rpow_of_exponent_ge hm.1 hm.2.le ?_
    gcongr
    · exact hQ.le
    · omega

/-- **The defect of additivity of `Θ`.** For `m < 1` and `J : ℤ` there is a constant `η < 1` such
that the norm of `Θ(a + b) - Θ(a) - Θ(b)` is at most `max (c ^ J) (η * ‖Θ(b)‖)` for all `a, b`
with `f(a), f(b) ≤ m`. -/
theorem exists_norm_lubinTateSeries_add_sub_sub_le (hpow : IsPowMul f) (hπ : algebraMap O A π = 0)
    (hc : c ∈ Set.Ioo 0 1) (hr : 0 < r) (hs : 0 < s) {m : ℝ} (hm : m < 1) (J : ℤ) :
    ∃ η ∈ Set.Ico (0 : ℝ) 1, ∀ a b : A, f a ≤ m → f b ≤ m →
      ‖Θ (a + b) - Θ a - Θ b‖ ≤ max (c ^ J) (η * ‖Θ b‖) := by
  wlog hm0 : 0 < m generalizing m
  · obtain ⟨η, hη, h⟩ := this one_half_lt_one one_half_pos
    have hm' : m ≤ 1 / 2 := (not_lt.1 hm0).trans one_half_pos.le
    exact ⟨η, hη, fun a b ha hb ↦ h a b (ha.trans hm') (hb.trans hm')⟩
  replace hm : m ∈ Set.Ioo 0 1 := ⟨hm0, hm⟩
  have hq : (1 : ℝ) < q := Nat.one_lt_cast.2 Finite.one_lt_card
  have hq0 : (0 : ℝ) < q := by positivity
  have hq1 : 0 < 1 - 1 / (q : ℝ) := sub_pos.2 ((div_lt_one hq0).2 hq)
  have hf : IsNonarchimedean f :=
    hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ
  refine ⟨m ^ ((q : ℝ) ^ (-J) * (min r s * (1 - 1 / (q : ℝ)))), ⟨by positivity [hm.1], ?_⟩,
    fun a b ha hb ↦ ?_⟩
  · exact Real.rpow_lt_one hm.1.le hm.2 (by have := lt_min hr hs; positivity)
  have ha1 := ha.trans_lt hm.2
  have hb1 := hb.trans_lt hm.2
  have hab1 : f (a + b) < 1 := (hf a b).trans_lt (max_lt ha1 hb1)
  rw [lubinTateSeries_def, lubinTateSeries_def, lubinTateSeries_def,
    ← (summable_lubinTateSeries hpow hπ hc hr hs hab1).tsum_sub
      (summable_lubinTateSeries hpow hπ hc hr hs ha1),
    ← ((summable_lubinTateSeries hpow hπ hc hr hs hab1).sub
      (summable_lubinTateSeries hpow hπ hc hr hs ha1)).tsum_sub
      (summable_lubinTateSeries hpow hπ hc hr hs hb1), ← lubinTateSeries_def]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
    (le_max_of_le_left (zpow_nonneg hc.1.le J)) fun i ↦ ?_
  rw [IsLocalRing.zpow_powMulEquiv_add (R := O)
    ((le_of_eq Fact.out).trans ((Ideal.span_singleton_le_iff_mem _).2 hπ))]
  refine norm_teichmullerMonomial_add_sub_sub_le_of_forall i _ _ fun k hk ρ hρ ↦ ?_
  have hT := norm_teichmullerMonomial_le_norm_lubinTateSeries (hpow := hpow) (hπ := hπ) (hc := hc)
    (hr := hr) (hs := hs) hb1 (i + k)
  rw [norm_teichmullerMonomial_zpow_powMulEquiv,
    mul_max_of_nonneg _ _ (zpow_nonneg hc.1.le _)] at hT
  rw [hpow.apply_zpow_powMulEquiv Nat.card_pos (apply_nonneg f),
    hpow.apply_zpow_powMulEquiv Nat.card_pos (apply_nonneg f)]
  refine lubinTateSeries_defect_term_le hc hm hq hk (apply_nonneg f a) ha (apply_nonneg f b) hb
    (lt_min hr hs) ?_ ?_
  · rcases hρ with rfl | rfl <;> simp
  · rcases hρ with rfl | rfl
    · exact (le_max_left _ _).trans hT
    · exact (le_max_right _ _).trans hT

/-- **`Θ` is an isometry for the differences**: `‖Θ(a) - Θ(b)‖ = ‖Θ(a - b)‖` if
`f(a), f(b) < 1`. -/
theorem norm_lubinTateSeries_sub_lubinTateSeries (ha : f a < 1) (hb : f b < 1) :
    ‖Θ a - Θ b‖ = ‖Θ (a - b)‖ := by
  have hf : IsNonarchimedean f :=
    hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ
  have hab : f (a - b) ≤ max (f a) (f b) := by simpa [sub_eq_add_neg] using hf a (-b)
  by_contra hne
  have hpos : 0 < max ‖Θ a - Θ b‖ ‖Θ (a - b)‖ := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact lt_max_of_lt_right ((norm_nonneg _).trans_lt h)
    · exact lt_max_of_lt_left ((norm_nonneg _).trans_lt h)
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one hpos hc.2
  obtain ⟨η, hη, h⟩ := exists_norm_lubinTateSeries_add_sub_sub_le hpow hπ hc hr hs
    (max_lt ha hb) J
  have h := h b (a - b) (le_max_right _ _) hab
  rw [add_sub_cancel, zpow_natCast] at h
  refine hne ((IsUltrametricDist.norm_eq_of_add_norm_lt_max (y := -Θ (a - b)) ?_).trans
    (norm_neg _))
  rw [norm_neg, ← sub_eq_add_neg]
  refine h.trans_lt (max_lt hJ ?_)
  calc η * ‖Θ (a - b)‖ ≤ η * max ‖Θ a - Θ b‖ ‖Θ (a - b)‖ :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hη.1
    _ < _ := mul_lt_of_lt_one_left hpos hη.2

variable (hpow hπ hc hr hs) in
/-- If `f` is a norm, then `Θ` is injective on `{f < 1}`. -/
theorem lubinTateSeries_injOn (hdef : ∀ a, f a = 0 → a = 0) :
    Set.InjOn (lubinTateSeries hpow hπ hc hr hs) {a | f a < 1} := by
  intro a ha b hb hab
  have hf : IsNonarchimedean f :=
    hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ
  have hd : f (a - b) < 1 := lt_of_le_of_lt (by simpa [sub_eq_add_neg] using hf a (-b))
    (max_lt ha hb)
  have h := (le_max_left _ _).trans (max_rpow_le_norm_lubinTateSeries (hpow := hpow) (hπ := hπ)
    (hc := hc) (hr := hr) (hs := hs) hd)
  rw [← norm_lubinTateSeries_sub_lubinTateSeries ha hb, hab, sub_self, norm_zero] at h
  refine sub_eq_zero.1 (hdef _ ?_)
  exact (Real.rpow_eq_zero (apply_nonneg f _) hr.ne').1
    (h.antisymm (Real.rpow_nonneg (apply_nonneg f _) r))

end TauCeti.RamifiedWittVector
