/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.TeichmullerMonomial

import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Analysis.Normed.Ring.PowerRecursion
import TauCeti.Analysis.Normed.Ring.Quotient.Principal
import TauCeti.Analysis.Normed.Ring.Units
import TauCeti.RingTheory.Ideal.Span.Basic
import TauCeti.RingTheory.Perfect.Basic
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
Frobenius for the eigenvalue `π`, and estimates for its norm. It also gives conditions on `a` under
which the series is a nonzerodivisor or, for suitable exponents, a unit. The estimates are used in
`TauCeti.RingTheory.WittVector.Ramified.IntervalRing.LubinTate.Eigenspace` to show that, if `A` is
perfect and complete, every eigenvector for the eigenvalue `π` is such a series.

The map `Θ` need not be additive for the addition of `A`. It is an isometry on `{f < 1}` in the
following sense: if `f(a), f(b) < 1`, then `‖Θ(a) - Θ(b)‖ = ‖Θ(a - b)‖`. Under additional
hypotheses, namely for a formal `O`-module `ρ` such that `[π]` is the Lubin–Tate series with
logarithm `∑ X ^ qⁿ / πⁿ`, and a subalgebra `A⁺ ⊆ {f ≤ 1}` of `A` which is complete and Hausdorff
for the topology of `f`, it is additive on the points over `A⁺` for the formal group law of `ρ`, see
`TauCeti.FormalModule.teichmullerSeriesPointHom`.

## Main definitions

* `TauCeti.RamifiedWittVector.teichmullerSeries`: the series `Θ(a)` in `B_[r,s]`, for perfect `A`.

## Main results

* `IsPowMul.summable_teichmullerMonomial_iff`: the series of a family `x` is summable in the
  interval ring if and only if `f (x 0) < 1`.
* `IsPowMul.intervalRingFrobenius_tsum_teichmullerMonomial`: it has the eigenvalue `π` under the
  Frobenius from `[q r, q s]` to `[r, s]`.
* `TauCeti.RamifiedWittVector.norm_teichmullerSeries_eq_iSup`: `‖Θ(a)‖` is the supremum of the
  norms of the terms.
* `IsPowMul.exists_apply_le_of_norm_teichmullerSeries_le`: for `f(a) < 1`, a bound for `‖Θ(a)‖`
  gives a uniform bound `m < 1` for `f(a)`.
* `IsPowMul.exists_norm_teichmullerSeries_add_sub_sub_le`: a uniform estimate for
  `Θ(a + b) - Θ(a) - Θ(b)`.
* `TauCeti.RamifiedWittVector.norm_teichmullerSeries_sub_teichmullerSeries`:
  `‖Θ(a) - Θ(b)‖ = ‖Θ(a - b)‖` for `f(a), f(b) < 1`.
* `TauCeti.RamifiedWittVector.teichmullerSeries_injOn`: if `f` is a norm, then `Θ` is injective on
  `{f < 1}`.
* `TauCeti.RamifiedWittVector.teichmullerSeries_mem_nonZeroDivisors`: `Θ(y)` is a nonzerodivisor if
  `f` is multiplicative at `y` and `0 < f(y) < 1`.
* `TauCeti.RamifiedWittVector.isUnit_teichmullerSeries`: if `y` is a unit at which `f` is
  multiplicative and `f(y) ^ ((q - 1) ρ)` is the value `c` of `π`, then `Θ(y)` is a unit for
  exponents strictly between `ρ / q` and `ρ`.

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
  have hx' (i : ℤ) : t 0 (x i) ^ q = t 0 (x (i - (1 : ℕ))) := by
    have h := hx (i - 1)
    rw [sub_add_cancel] at h
    simp [← h]
  -- Summability is the convergence of the family `i ↦ [x i]` at the radius `c`.
  have hsum : (Summable fun i : ℤ ↦ t i (x i)) ↔
      TauCeti.LaurentConvergesAt c fun i ↦ t 0 (x i) := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
      tendsto_zero_iff_norm_tendsto_zero, TauCeti.laurentConvergesAt_iff]
    simp only [norm_teichmullerMonomial, zpow_zero, one_mul, mul_comm]
  have hlt : f (x 0) < 1 ↔ ‖t 0 (x 0)‖ < 1 := by
    rw [norm_teichmullerMonomial, zpow_zero, one_mul, max_lt_iff,
      Real.rpow_lt_one_iff' (apply_nonneg f _) hr, Real.rpow_lt_one_iff' (apply_nonneg f _) hs,
      and_self_iff]
  have hB := isPowMul_norm_intervalRing hpow hπ hc hr hs
  rw [hsum, hlt]
  refine ⟨fun h ↦ TauCeti.norm_lt_one_of_pow_eq_of_tendsto_atBot hB one_pos hx'
    (h.tendsto_atBot hc.1 hc.2.le) 0, fun h ↦ ?_⟩
  refine TauCeti.mem_annularCoeff.1 (TauCeti.mem_annularCoeff_of_pow_eq (d := 1) hB
    Finite.one_lt_card hx' fun j ↦ ?_) c hc.1 hc.1 hc.2
  rwa [Subsingleton.elim j 0]

local notation "hr'" => (mul_pos (Nat.cast_pos.mpr Nat.card_pos) hr : 0 < (q : ℝ) * r)
local notation "hs'" => (mul_pos (Nat.cast_pos.mpr Nat.card_pos) hs : 0 < (q : ℝ) * s)

/-- The Frobenius on the rescaled interval sends the Teichmüller series to `π` times the
series on the original interval. The series converge if and only if `f (x 0) < 1`
(`IsPowMul.summable_teichmullerMonomial_iff`). -/
theorem _root_.IsPowMul.intervalRingFrobenius_tsum_teichmullerMonomial
    (hx : ∀ i, x (i + 1) ^ q = x i) :
    intervalRingFrobenius hpow hπ hc hr hs
        (∑' i : ℤ, teichmullerMonomial hpow hπ hc hr' hs' i (x i)) =
      algebraMap O B π * ∑' i : ℤ, t i (x i) := by
  -- The Frobenius is a homeomorphism and `π` is a unit, so both commute with infinite sums.
  rw [Function.LeftInverse.map_tsum _ continuous_intervalRingFrobenius
    continuous_intervalRingFrobeniusEquiv_symm
    intervalRingFrobeniusEquiv_symm_intervalRingFrobenius,
    ← coe_intervalRingUniformizer, ← smul_eq_mul (intervalRingUniformizer hpow hπ hc hr hs : B),
    ← Units.smul_def, ← tsum_const_smul']
  refine (Equiv.addRight (1 : ℤ)).tsum_eq _ |>.symm.trans (tsum_congr fun i ↦ ?_)
  rw [Equiv.coe_addRight, intervalRingFrobenius_teichmullerMonomial, hx, Units.smul_def,
    smul_eq_mul, coe_intervalRingUniformizer, algebraMap_self_mul_teichmullerMonomial]

end Family

/-! ### The series of an element of a perfect algebra -/

variable [PerfectRing A (Nat.card (ResidueField O))]

/-- The iterated `q`-th powers and `q`-th roots on `A`. -/
local notation "ψ" => powMulEquiv A q

/-- **The Teichmüller series** `Θ(a) = ∑ᵢ πⁱ [a ^ (q⁻ⁱ)]` over `i : ℤ` in the interval ring
`B_[r,s]`, for an element `a` of a perfect algebra. It converges for `f(a) < 1`. -/
noncomputable def teichmullerSeries (a : A) : B :=
  ∑' i : ℤ, t i ((ψ ^ (-i)) a)

local notation "Θ" => teichmullerSeries hpow hπ hc hr hs

variable {hpow hπ hc hr hs} {a b : A}

/-- The defining equation of the series `Θ(a)`. -/
theorem teichmullerSeries_def (a : A) : Θ a = ∑' i : ℤ, t i ((ψ ^ (-i)) a) :=
  (rfl)

@[simp]
theorem teichmullerSeries_zero : Θ 0 = 0 := by
  simp [teichmullerSeries_def]

variable (hpow hπ hc hr hs) in
/-- The series `Θ(a)` converges if and only if `f(a) < 1`. -/
theorem _root_.IsPowMul.summable_teichmullerSeries_iff :
    (Summable fun i : ℤ ↦ t i ((ψ ^ (-i)) a)) ↔ f a < 1 := by
  have h := hpow.summable_teichmullerMonomial_iff hπ hc hr hs (fun i ↦ (ψ ^ (-i)) a)
    (zpow_powMulEquiv_neg_add_one_pow a)
  rwa [neg_zero, zpow_zero, MulAut.one_apply] at h

variable (hpow hπ hc hr hs) in
/-- The series `Θ(a)` converges for `f(a) < 1`. -/
theorem _root_.IsPowMul.summable_teichmullerSeries (ha : f a < 1) :
    Summable fun i : ℤ ↦ t i ((ψ ^ (-i)) a) :=
  (hpow.summable_teichmullerSeries_iff hπ hc hr hs).2 ha

/-- For `f(a) ≥ 1` the series does not converge, and `Θ(a)` is zero by convention. -/
theorem teichmullerSeries_eq_zero_of_one_le (ha : 1 ≤ f a) : Θ a = 0 :=
  tsum_eq_zero_of_not_summable (ha.not_gt ∘ (hpow.summable_teichmullerSeries_iff hπ hc hr hs).1)

/-- The restriction of the series `Θ(a)` to a smaller annulus is the series `Θ(a)`. -/
@[simp]
theorem intervalRingRestrict_teichmullerSeries {r' s' : ℝ} (h₁ : r ≤ r') (h₁₂ : r' ≤ s')
    (h₂ : s' ≤ s) (a : A) :
    intervalRingRestrict hpow hπ hc hr hs h₁ h₁₂ h₂ (Θ a) = teichmullerSeries hpow hπ hc _ _ a := by
  rcases lt_or_ge (f a) 1 with ha | ha
  · rw [teichmullerSeries_def, (hpow.summable_teichmullerSeries hπ hc hr hs ha).map_tsum _
      (continuous_intervalRingRestrict h₁ h₁₂ h₂), teichmullerSeries_def]
    simp only [intervalRingRestrict_teichmullerMonomial]
  · rw [teichmullerSeries_eq_zero_of_one_le ha, teichmullerSeries_eq_zero_of_one_le ha, map_zero]

/-- **The series `Θ(a)` is an eigenvector of the Frobenius for the eigenvalue `π`.** -/
@[simp]
theorem intervalRingFrobenius_teichmullerSeries (a : A) :
    intervalRingFrobenius hpow hπ hc hr hs (teichmullerSeries hpow hπ hc _ _ a) =
      algebraMap O B π * Θ a :=
  hpow.intervalRingFrobenius_tsum_teichmullerMonomial hπ hc hr hs _
    (zpow_powMulEquiv_neg_add_one_pow a)

/-- Multiplication by `π` on the series corresponds to the `q`-th power on `A`. -/
theorem teichmullerSeries_pow_natCard_residueField (a : A) :
    Θ (a ^ q) = algebraMap O B π * Θ a := by
  rw [← intervalRingFrobenius_teichmullerSeries, teichmullerSeries_def, teichmullerSeries_def,
    Function.LeftInverse.map_tsum _ continuous_intervalRingFrobenius
      continuous_intervalRingFrobeniusEquiv_symm
      intervalRingFrobeniusEquiv_symm_intervalRingFrobenius]
  simp only [intervalRingFrobenius_teichmullerMonomial, map_pow]

/-- For `f(a) < 1` the series `Θ(a)` is natural in the coefficient algebra. -/
theorem intervalRingMap_teichmullerSeries {A' : Type*} [CommRing A'] [Algebra O A'] {F' : Type*}
    [FunLike F' A' ℝ] [RingSeminormClass F' A' ℝ] {f' : F'} {hpow' : IsPowMul f'}
    {hπ' : algebraMap O A' π = 0} [PerfectRing A' q] {g : A →ₐ[O] A'} (hg : ∀ a, f' (g a) ≤ f a)
    (ha : f a < 1) :
    intervalRingMap hpow hπ hc hr hs hpow' hπ' g hg (Θ a) =
      teichmullerSeries hpow' hπ' hc hr hs (g a) := by
  have h (i : ℤ) : g ((ψ ^ (-i)) a) = (powMulEquiv A' q ^ (-i)) (g a) := by
    simpa only [MulAut.smul_def] using apply_zpow_smul (f := g) (a := ψ) (b := powMulEquiv A' q)
      (fun x ↦ by simp) (-i) a
  rw [teichmullerSeries_def, (hpow.summable_teichmullerSeries hπ hc hr hs ha).map_tsum _
    (continuous_intervalRingMap hg), teichmullerSeries_def]
  simp only [intervalRingMap_teichmullerMonomial, h]

/-! ### The norm of the series -/

/-- The norm of a term of the series `Θ(a)`. -/
theorem norm_teichmullerMonomial_zpow_powMulEquiv (i : ℤ) (a : A) :
    ‖t i ((ψ ^ (-i)) a)‖ =
      c ^ i * max (f a ^ (r * (q : ℝ) ^ (-i))) (f a ^ (s * (q : ℝ) ^ (-i))) := by
  rw [norm_teichmullerMonomial, hpow.apply_zpow_powMulEquiv Nat.card_pos (apply_nonneg f),
    ← Real.rpow_mul (apply_nonneg f a), ← Real.rpow_mul (apply_nonneg f a), mul_comm r, mul_comm s]

/-- For `f(a) < 1` the norm of `Θ(a)` is at least the norm of each term. -/
theorem norm_teichmullerMonomial_le_norm_teichmullerSeries (ha : f a < 1) (i : ℤ) :
    ‖t i ((ψ ^ (-i)) a)‖ ≤ ‖Θ a‖ :=
  norm_teichmullerMonomial_le_norm_tsum (hpow.summable_teichmullerSeries hπ hc hr hs ha) i

/-- **The norm of `Θ(a)`** is the supremum of the norms of its terms. For `f(a) ≥ 1` the terms are
unbounded, and both sides are zero by convention. -/
theorem norm_teichmullerSeries_eq_iSup (a : A) : ‖Θ a‖ = ⨆ i : ℤ, ‖t i ((ψ ^ (-i)) a)‖ := by
  rcases lt_or_ge (f a) 1 with ha | ha
  · exact norm_tsum_teichmullerMonomial (hpow.summable_teichmullerSeries hπ hc hr hs ha)
  rw [teichmullerSeries_eq_zero_of_one_le ha, norm_zero, Real.iSup_of_not_bddAbove]
  rintro ⟨K, hK⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt K ((one_lt_inv₀ hc.1).2 hc.2)
  refine ((hK ⟨-n, rfl⟩).trans_lt hn).not_ge ?_
  beta_reduce
  rw [norm_teichmullerMonomial_zpow_powMulEquiv, zpow_neg, zpow_natCast, inv_pow]
  exact le_mul_of_one_le_right (inv_nonneg.2 (pow_nonneg hc.1.le n))
    (le_max_of_le_left (Real.one_le_rpow ha (mul_nonneg hr.le (by positivity))))

/-- For `f(a) < 1` the term of index `0` gives a lower bound for the norm of `Θ(a)`. -/
theorem max_rpow_le_norm_teichmullerSeries (ha : f a < 1) : max (f a ^ r) (f a ^ s) ≤ ‖Θ a‖ := by
  have h := norm_teichmullerMonomial_le_norm_teichmullerSeries (hpow := hpow) (hπ := hπ) (hc := hc)
    (hr := hr) (hs := hs) ha 0
  rwa [norm_teichmullerMonomial, zpow_zero, one_mul, neg_zero, zpow_zero, MulAut.one_apply] at h

variable (hpow hπ hc hr hs) in
/-- For `f(a) < 1`, a bound for the norm of `Θ(a)` gives a uniform bound for `f(a)` which is less
than one. -/
theorem _root_.IsPowMul.exists_apply_le_of_norm_teichmullerSeries_le (K : ℝ) :
    ∃ m ∈ Set.Ioo (0 : ℝ) 1, ∀ a, f a < 1 → ‖Θ a‖ ≤ K → f a ≤ m := by
  have hc0 := hc.1
  obtain ⟨n, hn⟩ := exists_mul_pow_lt K hc.2 one_half_pos
  have he : 0 < r * (q : ℝ) ^ n := mul_pos hr (pow_pos (Nat.cast_pos.2 Nat.card_pos) n)
  refine ⟨(1 / 2) ^ (r * (q : ℝ) ^ n)⁻¹, ⟨by positivity, Real.rpow_lt_one (by norm_num)
    (by norm_num) (inv_pos.2 he)⟩, fun a ha hK ↦ ?_⟩
  -- Use the term of index `-n` of the series.
  have h := (norm_teichmullerMonomial_le_norm_teichmullerSeries (hpow := hpow) (hπ := hπ) (hc := hc)
    (hr := hr) (hs := hs) ha (-n)).trans hK
  rw [norm_teichmullerMonomial_zpow_powMulEquiv, neg_neg, zpow_natCast, zpow_neg, zpow_natCast,
    inv_mul_le_iff₀ (by positivity)] at h
  rw [Real.le_rpow_inv_iff_of_pos (apply_nonneg f a) (by norm_num) he]
  exact (le_max_left _ _).trans (h.trans_lt (by rwa [mul_comm])).le

/-! ### Additivity up to a smaller error -/

/-- The estimate for the coordinates of a term of `Θ(a + b) - Θ(a) - Θ(b)`. -/
private theorem teichmullerSeries_defect_term_le {c m x y r ρ Q : ℝ} {i J : ℤ} {k : ℕ} {T : ℝ}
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

variable (hpow hπ hc hr hs) in
/-- **The defect of additivity of `Θ`.** For `m < 1` and `J : ℤ` there is a constant `η < 1` such
that the norm of `Θ(a + b) - Θ(a) - Θ(b)` is at most `max (c ^ J) (η * ‖Θ(b)‖)` for all `a, b`
with `f(a), f(b) ≤ m`. -/
theorem _root_.IsPowMul.exists_norm_teichmullerSeries_add_sub_sub_le {m : ℝ} (hm : m < 1) (J : ℤ) :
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
  have hsab := hpow.summable_teichmullerSeries hπ hc hr hs hab1
  have hsa := hpow.summable_teichmullerSeries hπ hc hr hs ha1
  have hsb := hpow.summable_teichmullerSeries hπ hc hr hs hb1
  have hdefect : Θ (a + b) - Θ a - Θ b = ∑' i : ℤ,
      (t i ((ψ ^ (-i)) (a + b)) - t i ((ψ ^ (-i)) a) - t i ((ψ ^ (-i)) b)) := by
    simp only [teichmullerSeries_def, (hsab.sub hsa).tsum_sub hsb, hsab.tsum_sub hsa]
  rw [hdefect]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
    (le_max_of_le_left (zpow_nonneg hc.1.le J)) fun i ↦ ?_
  rw [IsLocalRing.zpow_powMulEquiv_add (R := O)
    (Ideal.le_ker_of_le_span_singleton (le_of_eq Fact.out) hπ)]
  refine norm_teichmullerMonomial_add_sub_sub_le_of_forall i _ _ fun k hk ρ hρ ↦ ?_
  have hT := norm_teichmullerMonomial_le_norm_teichmullerSeries (hpow := hpow) (hπ := hπ) (hc := hc)
    (hr := hr) (hs := hs) hb1 (i + k)
  rw [norm_teichmullerMonomial_zpow_powMulEquiv,
    mul_max_of_nonneg _ _ (zpow_nonneg hc.1.le _)] at hT
  rw [hpow.apply_zpow_powMulEquiv Nat.card_pos (apply_nonneg f),
    hpow.apply_zpow_powMulEquiv Nat.card_pos (apply_nonneg f)]
  refine teichmullerSeries_defect_term_le hc hm hq hk (apply_nonneg f a) ha (apply_nonneg f b) hb
    (lt_min hr hs) ?_ ?_
  · rcases hρ with rfl | rfl <;> simp
  · rcases hρ with rfl | rfl
    · exact (le_max_left _ _).trans hT
    · exact (le_max_right _ _).trans hT

/-- **`Θ` is an isometry for the differences**: `‖Θ(a) - Θ(b)‖ = ‖Θ(a - b)‖` if
`f(a), f(b) < 1`. -/
theorem norm_teichmullerSeries_sub_teichmullerSeries (ha : f a < 1) (hb : f b < 1) :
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
  obtain ⟨η, hη, h⟩ := hpow.exists_norm_teichmullerSeries_add_sub_sub_le hπ hc hr hs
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

/-- If `f` is a norm, then `Θ` is injective on `{f < 1}`. -/
theorem teichmullerSeries_injOn (hdef : ∀ a, f a = 0 → a = 0) :
    Set.InjOn (teichmullerSeries hpow hπ hc hr hs) {a | f a < 1} := by
  intro a ha b hb hab
  have hf : IsNonarchimedean f :=
    hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ
  have hd : f (a - b) < 1 := lt_of_le_of_lt (by simpa [sub_eq_add_neg] using hf a (-b))
    (max_lt ha hb)
  have h := (le_max_left _ _).trans (max_rpow_le_norm_teichmullerSeries (hpow := hpow) (hπ := hπ)
    (hc := hc) (hr := hr) (hs := hs) hd)
  rw [← norm_teichmullerSeries_sub_teichmullerSeries ha hb, hab, sub_self, norm_zero] at h
  refine sub_eq_zero.1 (hdef _ ?_)
  exact (Real.rpow_eq_zero (apply_nonneg f _) hr.ne').1
    (h.antisymm (Real.rpow_nonneg (apply_nonneg f _) r))

/-- **The series `Θ(y)` is a nonzerodivisor** on every annulus, if `f` is multiplicative at `y` and
`0 < f(y) < 1`. -/
theorem teichmullerSeries_mem_nonZeroDivisors {y : A} (hmul : ∀ a, f (y * a) = f y * f a)
    (hy₀ : 0 < f y) (hy₁ : f y < 1) : Θ y ∈ nonZeroDivisors B := by
  have h := min_mul_norm_le_norm_tsum_teichmullerMonomial_mul (i := 0)
    (hpow.summable_teichmullerSeries hπ hc hr hs hy₁)
    (by simpa only [neg_zero, zpow_zero, MulAut.one_apply] using hmul)
  simp only [← teichmullerSeries_def, neg_zero, zpow_zero, MulAut.one_apply, one_mul] at h
  exact isRegular_iff_mem_nonZeroDivisors.1 <| isRegular_of_bound
    (lt_min (Real.rpow_pos_of_pos hy₀ r) (Real.rpow_pos_of_pos hy₀ s)) h

/-! ### The dominant term of the series -/

section DominantTerm

/-- If the term of index `0` of the family `i ↦ cⁱ x ^ (Q⁻ⁱ)` is at least as large as the terms of
index `1` and `-1`, then all terms of nonzero index are bounded by these two. -/
private theorem zpow_mul_rpow_zpow_neg_le {c x Q : ℝ} (hc : c ∈ Set.Ioo 0 1) (hx : 0 ≤ x)
    (hQ : 1 ≤ Q) (h₁ : c * x ^ Q⁻¹ ≤ x) (h₂ : c⁻¹ * x ^ Q ≤ x) {i : ℤ} (hi : i ≠ 0) :
    c ^ i * x ^ Q ^ (-i) ≤ max (c * x ^ Q⁻¹) (c⁻¹ * x ^ Q) := by
  have hQ₀ := one_pos.trans_le hQ
  have hc₀ := hc.1
  -- Raise the bound for the index `±n` to the power `Q⁻¹` or `Q`.
  have step {d e : ℝ} (hd : 0 < d) (he : 0 < e) (n : ℕ) (hde : d ^ n ≤ (d ^ n) ^ e)
      (h : d ^ n * x ^ e ^ n ≤ x) : d ^ (n + 1) * x ^ e ^ (n + 1) ≤ d * x ^ e := by
    have h := Real.rpow_le_rpow (by positivity) h he.le
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx, ← pow_succ] at h
    rw [pow_succ', mul_assoc]
    gcongr
    exact (mul_le_mul_of_nonneg_right hde (by positivity)).trans h
  have key {d e : ℝ} (hd : 0 < d) (he : 0 < e) (hde : ∀ n : ℕ, d ^ n ≤ (d ^ n) ^ e)
      (h : d * x ^ e ≤ x) (n : ℕ) : d ^ (n + 1) * x ^ e ^ (n + 1) ≤ d * x ^ e := by
    induction n with
    | zero => simp
    | succ n ih => exact step hd he _ (hde _) (ih.trans h)
  obtain ⟨n, rfl | rfl⟩ : ∃ n : ℕ, i = (n + 1 : ℕ) ∨ i = -(n + 1 : ℕ) :=
    ⟨i.natAbs - 1, by omega⟩
  · refine le_max_of_le_left ?_
    rw [zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow]
    exact key hc₀ (inv_pos.2 hQ₀) (fun n ↦ Real.self_le_rpow_of_le_one (by positivity)
      (pow_le_one₀ hc₀.le hc.2.le) (inv_le_one_of_one_le₀ hQ)) h₁ n
  · refine le_max_of_le_right ?_
    rw [neg_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow]
    exact key (inv_pos.2 hc₀) hQ₀ (fun n ↦ Real.self_le_rpow_of_one_le
      (one_le_pow₀ ((one_le_inv₀ hc₀).2 hc.2.le)) hQ) h₂ n

/-- A bound for the product of `[b]` and the sum of the terms of nonzero index of `Θ(z)`. -/
private theorem norm_teichmullerMonomial_mul_teichmullerSeries_sub_le (b : A) {z : A} (hz : f z < 1)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i : ℤ, i ≠ 0 → ∀ σ ∈ ({r, s} : Set ℝ), c ^ i * f (b * (ψ ^ (-i)) z) ^ σ ≤ C) :
    ‖t 0 b * (Θ z - t 0 z)‖ ≤ C := by
  have hsum := hpow.summable_teichmullerSeries hπ hc hr hs hz
  have h₀ := (hsum.hasSum_iff.2 (teichmullerSeries_def z).symm).update 0 0
  rw [neg_zero, zpow_zero, MulAut.one_apply, zero_sub, neg_add_eq_sub] at h₀
  rw [← (h₀.mul_left (t 0 b)).tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hC fun i ↦ ?_
  rcases eq_or_ne i 0 with rfl | hi
  · rwa [Function.update_self, mul_zero, norm_zero]
  rw [Function.update_of_ne hi, teichmullerMonomial_mul_teichmullerMonomial, zero_add,
    norm_teichmullerMonomial, mul_max_of_nonneg _ _ (zpow_nonneg hc.1.le i)]
  exact max_le (h i hi r (by simp)) (h i hi s (by simp))

variable {y : A} {ρ : ℝ}

omit [Algebra O A] [PerfectRing A (Nat.card (ResidueField O))] in
/-- If `f(y) ^ ((q - 1) ρ) = c` for some `ρ > 0`, then `0 < f(y) < 1`. -/
private theorem apply_mem_Ioo (hc : c ∈ Set.Ioo 0 1) (hρ : f y ^ ((q - 1 : ℕ) * ρ) = c)
    (hρ₀ : 0 < ρ) : f y ∈ Set.Ioo 0 1 := by
  have hexp : 0 < ((q - 1 : ℕ) : ℝ) * ρ :=
    mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt Finite.one_lt_card)) hρ₀
  refine ⟨(apply_nonneg f y).lt_of_ne' fun h ↦ hc.1.ne' ?_,
    (Real.rpow_lt_one_iff' (apply_nonneg f y) hexp).1 (hρ ▸ hc.2)⟩
  rw [← hρ, h, Real.zero_rpow hexp.ne']

omit [Algebra O A] in
/-- If `f(y) ^ ((q - 1) ρ) = c`, then for exponents strictly between `ρ / q` and `ρ` the terms of
nonzero index of `Θ(y ^ q)` are smaller than the term `[y ^ q]`, by a uniform factor. -/
private theorem exists_zpow_mul_rpow_le (hr : 0 < r) (hpow : IsPowMul f)
    (hc : c ∈ Set.Ioo 0 1) (hρ : f y ^ ((q - 1 : ℕ) * ρ) = c) (hρr : ρ < q * r)
    (hrρ : r < ρ) : ∃ η ∈ Set.Ioo (0 : ℝ) 1, ∀ i : ℤ, i ≠ 0 →
        c ^ i * f ((ψ ^ (-i)) (y ^ q)) ^ r ≤ η * f (y ^ q) ^ r := by
  have hq : (1 : ℝ) < q := Nat.one_lt_cast.2 Finite.one_lt_card
  have ⟨hy₀, hy₁⟩ := apply_mem_Ioo hc hρ (hr.trans hrρ)
  have hcast : ((q - 1 : ℕ) : ℝ) = q - 1 := Nat.cast_pred Nat.card_pos
  have hfy : f (y ^ q) ^ r = f y ^ (q * r) := by
    rw [hpow y Nat.card_pos, Real.rpow_natCast_mul hy₀.le]
  have hpos : 0 < f (y ^ q) ^ r := hfy ▸ Real.rpow_pos_of_pos hy₀ _
  have h₁ : c * (f (y ^ q) ^ r) ^ (q : ℝ)⁻¹ < f (y ^ q) ^ r := by
    rw [hfy, ← Real.rpow_mul hy₀.le, ← hρ, ← Real.rpow_add hy₀, hcast]
    refine Real.rpow_lt_rpow_of_exponent_gt hy₀ hy₁ ?_
    rw [mul_comm (q : ℝ) r, mul_inv_cancel_right₀ (one_pos.trans hq).ne']
    nlinarith
  have h₂ : c⁻¹ * (f (y ^ q) ^ r) ^ (q : ℝ) < f (y ^ q) ^ r := by
    rw [inv_mul_lt_iff₀ hc.1, hfy, ← Real.rpow_mul hy₀.le, ← hρ, ← Real.rpow_add hy₀, hcast]
    refine Real.rpow_lt_rpow_of_exponent_gt hy₀ hy₁ ?_
    nlinarith
  refine ⟨_, ⟨div_pos (lt_max_of_lt_left (mul_pos hc.1 (Real.rpow_pos_of_pos hpos _))) hpos,
    (div_lt_one hpos).2 (max_lt h₁ h₂)⟩, fun i hi ↦ ?_⟩
  rw [div_mul_cancel₀ _ hpos.ne', hpow.apply_zpow_powMulEquiv Nat.card_pos (apply_nonneg f),
    ← Real.rpow_mul (apply_nonneg f _), mul_comm _ r, Real.rpow_mul (apply_nonneg f _)]
  exact zpow_mul_rpow_zpow_neg_le hc hpos.le hq.le h₁.le h₂.le hi

/-- **The series `Θ(y)` has no zeros for exponents strictly between `ρ / q` and `ρ`**, if `y` is a
unit at which `f` is multiplicative and `f(y) ^ ((q - 1) ρ)` is the value `c` of `π`. For these
exponents `π⁻¹ [y ^ q]` is the dominant term of the series. -/
theorem isUnit_teichmullerSeries (hy : IsUnit y) (hmul : ∀ a, f (y * a) = f y * f a)
    (hρ : f y ^ ((q - 1 : ℕ) * ρ) = c) (hρr : ρ < q * r) (hρs : ρ < q * s) (hrρ : r < ρ)
    (hsρ : s < ρ) : IsUnit (Θ y) := by
  have ⟨hy₀, hy₁⟩ := apply_mem_Ioo hc hρ (hr.trans hrρ)
  have hyq : f (y ^ q) = f y ^ q := hpow y Nat.card_pos
  have hz₀ : 0 < f (y ^ q) := hyq ▸ pow_pos hy₀ q
  obtain ⟨b, hb⟩ := (hy.pow q).exists_right_inv
  have hfb (a : A) : f (b * a) = f a / f (y ^ q) := by
    rw [eq_div_iff hz₀.ne', mul_comm, hyq, ← pow_mul_apply_eq_pow_mul f hmul, ← mul_assoc, hb,
      one_mul]
  have hu : t 0 (y ^ q) * t 0 b = 1 := by
    rw [teichmullerMonomial_mul_teichmullerMonomial, hb, add_zero, teichmullerMonomial_one_right,
      zpow_zero, Units.val_one]
  obtain ⟨η, hη, hr'⟩ := exists_zpow_mul_rpow_le hr hpow hc hρ hρr hrρ
  obtain ⟨θ, hθ, hs'⟩ := exists_zpow_mul_rpow_le hs hpow hc hρ hρs hsρ
  refine isUnit_of_mul_isUnit_right (x := algebraMap O B π) ?_
  rw [← teichmullerSeries_pow_natCard_residueField, ← add_sub_cancel (t 0 (y ^ q)) (Θ (y ^ q))]
  refine NormedRing.isUnit_add_of_norm_inv_mul_lt_one (.mk _ _ hu ((mul_comm _ _).trans hu)) ?_
  rw [Units.inv_mk]
  refine (norm_teichmullerMonomial_mul_teichmullerSeries_sub_le b
    (hyq ▸ pow_lt_one₀ hy₀.le hy₁ Nat.card_pos.ne') (le_max_of_le_left hη.1.le)
    fun i hi σ hσ ↦ ?_).trans_lt (max_lt hη.2 hθ.2)
  rw [hfb, Real.div_rpow (apply_nonneg f _) hz₀.le, ← mul_div_assoc,
    div_le_iff₀ (Real.rpow_pos_of_pos hz₀ σ)]
  rcases hσ with rfl | rfl
  · exact (hr' i hi).trans (by gcongr; exact le_max_left _ _)
  · exact (hs' i hi).trans (by gcongr; exact le_max_right _ _)

end DominantTerm

end TauCeti.RamifiedWittVector
