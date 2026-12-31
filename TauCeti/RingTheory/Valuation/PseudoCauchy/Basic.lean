/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Finset.Order
public import Mathlib.RingTheory.Valuation.Extension

/-!
# Pseudo-Cauchy sequences and pseudolimits

Let `v` be a valuation on a ring `R`, written multiplicatively, and let `a : ι → R` be a family
indexed by a linear order. The family is *pseudo-Cauchy* (`Valuation.IsPseudoCauchy`) when
eventually `v (a k - a j) < v (a j - a i)` for `i < j < k`, and `x` is a *pseudolimit* of it
(`Valuation.IsPseudoLimit`) when `v (x - a i)` is eventually strictly decreasing. These are the
sequences of Kaplansky's theory of immediate extensions of valued fields: where Cauchy sequences
detect completeness, pseudo-Cauchy sequences detect maximality.

## Main results

* `Valuation.IsPseudoLimit.isPseudoCauchy`: a family with a pseudolimit is pseudo-Cauchy.
* `Valuation.IsPseudoLimit.isPseudoLimit_iff`: if `x` is a pseudolimit of `a`, then `y` is one
  exactly when `v (x - y)` is eventually below every distance `v (x - a i)`.
* `Valuation.IsPseudoCauchy.exists_valuation_eq_or_isPseudoLimit_zero`: the values `v (a i)` of
  a pseudo-Cauchy family are eventually constant, or eventually strictly decreasing.
* `Valuation.IsPseudoLimit.exists_valuation_eval_sub_eval_eq`: if `x` is a pseudolimit of `a` in a
  valued field and `f` is a nonconstant polynomial, then eventually
  `v (f (a i) - f x) = v ((hasseDeriv k f).eval x) * v (a i - x) ^ k` for a fixed `k ≥ 1`, provided
  the index order has no largest element. Here `hasseDeriv k f` is the `k`-th Hasse derivative,
  which is `f⁽ᵏ⁾ / k!` in characteristic `0`.
* `Valuation.IsPseudoLimit.polynomial_eval`: consequently `f x` is a pseudolimit of `f (a i)`.
* `Valuation.isPseudoLimit_geom_sum`: for `0 < v t < 1`, the partial sums of `∑ tⁿ` have the
  pseudolimit `(1 - t)⁻¹`.

## References

* L. van den Dries, *Lectures on the model theory of valued fields*, in *Model Theory in Algebra,
  Analysis and Arithmetic*, Lecture Notes in Math. 2111, Springer, 2014, §4.1 (Lemma 4.1,
  Corollary 4.4 and the proof of Proposition 4.7).
* I. Kaplansky, *Maximal fields with valuations*, Duke Math. J. 9 (1942), 303–321.
-/

public section

open Finset Polynomial

namespace Valuation

variable {R Γ₀ ι : Type*} [Ring R] [LinearOrderedCommMonoidWithZero Γ₀] [LinearOrder ι]
  (v : Valuation R Γ₀)

/-- A family `a` is *pseudo-Cauchy* for `v` when, from some index on, `v (a k - a j)` is strictly
less than `v (a j - a i)` whenever `i < j < k`. -/
def IsPseudoCauchy (a : ι → R) : Prop :=
  ∃ i₀, ∀ i j k, i₀ ≤ i → i < j → j < k → v (a k - a j) < v (a j - a i)

/-- An element `x` is a *pseudolimit* of a family `a` for `v` when the distances `v (x - a i)` are
eventually strictly decreasing. -/
def IsPseudoLimit (a : ι → R) (x : R) : Prop :=
  ∃ i₀, ∀ i j, i₀ ≤ i → i < j → v (x - a j) < v (x - a i)

variable {v} {a : ι → R} {x : R}

/-- Unfolding lemma for `Valuation.IsPseudoCauchy`. -/
theorem isPseudoCauchy_def :
    v.IsPseudoCauchy a ↔ ∃ i₀, ∀ i j k, i₀ ≤ i → i < j → j < k → v (a k - a j) < v (a j - a i) :=
  .rfl

/-- Unfolding lemma for `Valuation.IsPseudoLimit`. -/
theorem isPseudoLimit_def :
    v.IsPseudoLimit a x ↔ ∃ i₀, ∀ i j, i₀ ≤ i → i < j → v (x - a j) < v (x - a i) :=
  .rfl

/-- `0` is a pseudolimit of `a` exactly when the values `v (a i)` are eventually strictly
decreasing. -/
theorem isPseudoLimit_zero_iff :
    v.IsPseudoLimit a 0 ↔ ∃ i₀, ∀ i j, i₀ ≤ i → i < j → v (a j) < v (a i) := by
  simp [isPseudoLimit_def]

/-- A family indexed by a linear order with a maximal index has every element as a pseudolimit:
the condition only concerns pairs of indices above that index. -/
theorem isPseudoLimit_of_isMax {i₀ : ι} (h : IsMax i₀) : v.IsPseudoLimit a x :=
  isPseudoLimit_def.mpr ⟨i₀, fun _ _ hi hij ↦ absurd (hi.trans_lt hij) h.not_lt⟩

/-- Translating a family and a candidate pseudolimit by the same element does not change whether
it is a pseudolimit: `x` is a pseudolimit of `a` exactly when `0` is one of `a i - x`. -/
@[simp]
theorem isPseudoLimit_sub_const_zero_iff :
    v.IsPseudoLimit (fun i ↦ a i - x) 0 ↔ v.IsPseudoLimit a x := by
  simp [isPseudoLimit_def]

/-- Pulling a valuation back along a ring homomorphism: a family is pseudo-Cauchy for the
pulled-back valuation exactly when its image is pseudo-Cauchy. -/
@[simp]
theorem isPseudoCauchy_comap_iff {S : Type*} [Ring S] (f : S →+* R) {b : ι → S} :
    (v.comap f).IsPseudoCauchy b ↔ v.IsPseudoCauchy (fun i ↦ f (b i)) := by
  simp [isPseudoCauchy_def]

/-- Pulling a valuation back along a ring homomorphism: `y` is a pseudolimit of `b` for the
pulled-back valuation exactly when `f y` is a pseudolimit of the image of `b`. -/
@[simp]
theorem isPseudoLimit_comap_iff {S : Type*} [Ring S] (f : S →+* R) {b : ι → S} {y : S} :
    (v.comap f).IsPseudoLimit b y ↔ v.IsPseudoLimit (fun i ↦ f (b i)) (f y) := by
  simp [isPseudoLimit_def]

/-- Equivalent valuations have the same pseudo-Cauchy families. -/
theorem IsEquiv.isPseudoCauchy_iff {Γ'₀ : Type*} [LinearOrderedCommMonoidWithZero Γ'₀]
    {v' : Valuation R Γ'₀} (h : v.IsEquiv v') : v.IsPseudoCauchy a ↔ v'.IsPseudoCauchy a := by
  simp only [isPseudoCauchy_def, h.lt_iff_lt]

/-- Equivalent valuations have the same pseudolimits. -/
theorem IsEquiv.isPseudoLimit_iff {Γ'₀ : Type*} [LinearOrderedCommMonoidWithZero Γ'₀]
    {v' : Valuation R Γ'₀} (h : v.IsEquiv v') : v.IsPseudoLimit a x ↔ v'.IsPseudoLimit a x := by
  simp only [isPseudoLimit_def, h.lt_iff_lt]

section HasExtension

variable {S Γ'₀ : Type*} [CommRing S] [Algebra S R] [LinearOrderedCommMonoidWithZero Γ'₀]
  {u : Valuation S Γ'₀} [u.HasExtension v] {b : ι → S}

/-- A family is pseudo-Cauchy exactly when its image is pseudo-Cauchy for an extension of the
valuation. -/
theorem isPseudoCauchy_algebraMap_iff :
    v.IsPseudoCauchy (fun i ↦ algebraMap S R (b i)) ↔ u.IsPseudoCauchy b := by
  rw [← isPseudoCauchy_comap_iff]
  exact HasExtension.val_isEquiv_comap.isPseudoCauchy_iff.symm

/-- An element is a pseudolimit of a family exactly when its image is a pseudolimit of the image
of the family for an extension of the valuation. -/
theorem isPseudoLimit_algebraMap_iff {y : S} :
    v.IsPseudoLimit (fun i ↦ algebraMap S R (b i)) (algebraMap S R y) ↔ u.IsPseudoLimit b y := by
  rw [← isPseudoLimit_comap_iff]
  exact HasExtension.val_isEquiv_comap.isPseudoLimit_iff.symm

end HasExtension

/-- For a pseudolimit `x` of `a`, eventually the distance from `a i` to any later term `a j` is the
distance `v (x - a i)` from `a i` to `x`. -/
theorem IsPseudoLimit.exists_valuation_sub_eq (hx : v.IsPseudoLimit a x) :
    ∃ i₀, ∀ i j, i₀ ≤ i → i < j → v (a j - a i) = v (x - a i) := by
  obtain ⟨i₀, h⟩ := isPseudoLimit_def.mp hx
  refine ⟨i₀, fun i j hi hij ↦ ?_⟩
  rw [show a j - a i = (x - a i) - (x - a j) by abel]
  exact v.map_sub_eq_of_lt_left (h i j hi hij)

/-- A family with a pseudolimit is pseudo-Cauchy. -/
theorem IsPseudoLimit.isPseudoCauchy (hx : v.IsPseudoLimit a x) : v.IsPseudoCauchy a := by
  obtain ⟨i₁, he⟩ := hx.exists_valuation_sub_eq
  obtain ⟨i₀, h⟩ := isPseudoLimit_def.mp hx
  refine isPseudoCauchy_def.mpr ⟨max i₀ i₁, fun i j k hi hij hjk ↦ ?_⟩
  rw [max_le_iff] at hi
  have hj : max i₀ i₁ ≤ j := max_le (hi.1.trans hij.le) (hi.2.trans hij.le)
  rw [max_le_iff] at hj
  rw [he j k hj.2 hjk, he i j hi.2 hij]
  exact h i j hi.1 hij

/-- In a pseudo-Cauchy family, eventually the distance `v (a j - a i)` from `a i` to a later term
`a j` does not depend on `j`. -/
theorem IsPseudoCauchy.exists_valuation_sub_eq (ha : v.IsPseudoCauchy a) :
    ∃ i₀, ∀ i j k, i₀ ≤ i → i < j → i < k → v (a j - a i) = v (a k - a i) := by
  obtain ⟨i₀, h⟩ := isPseudoCauchy_def.mp ha
  -- For `i < j < k`, the step from `a j` to `a k` is smaller than the step from `a i` to `a j`.
  have key : ∀ i j k, i₀ ≤ i → i < j → j < k → v (a k - a i) = v (a j - a i) := by
    intro i j k hi hij hjk
    rw [show a k - a i = (a k - a j) + (a j - a i) by abel]
    exact v.map_add_eq_of_lt_right (h i j k hi hij hjk)
  refine ⟨i₀, fun i j k hi hij hik ↦ ?_⟩
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · exact (key i j k hi hij hjk).symm
  · rfl
  · exact key i k j hi hik hkj

/-- **Lemma 4.1 of van den Dries.** Let `x` be a pseudolimit of a family `a` indexed by a linear
order without a largest element. Then `y` is also a pseudolimit of `a` exactly when `v (x - y)` is
eventually below `v (x - a i)`. -/
theorem IsPseudoLimit.isPseudoLimit_iff [NoMaxOrder ι] (hx : v.IsPseudoLimit a x) (y : R) :
    v.IsPseudoLimit a y ↔ ∃ i₀, ∀ i, i₀ ≤ i → v (x - y) < v (x - a i) := by
  obtain ⟨i₁, he⟩ := hx.exists_valuation_sub_eq
  obtain ⟨i₀, h⟩ := isPseudoLimit_def.mp hx
  constructor
  · intro hy
    obtain ⟨i₃, hey⟩ := hy.exists_valuation_sub_eq
    obtain ⟨i₂, hy⟩ := isPseudoLimit_def.mp hy
    refine ⟨max (max i₀ i₁) (max i₂ i₃), fun i hi ↦ ?_⟩
    simp only [max_le_iff] at hi
    obtain ⟨j, hij⟩ := exists_gt i
    -- Both `x` and `y` are at distance `v (a j - a i)` from `a i`, and closer to `a j`.
    have hyx : v (y - a i) = v (x - a i) := (hey i j hi.2.2 hij).symm.trans (he i j hi.1.2 hij)
    rw [show x - y = (x - a j) - (y - a j) by abel]
    exact v.map_sub_lt (h i j hi.1.1 hij) (hyx ▸ hy i j hi.2.1 hij)
  · rintro ⟨i₂, hxy⟩
    -- From `i₂` on, `y` is at the same distance from `a i` as `x`.
    have hyx : ∀ i, i₂ ≤ i → v (y - a i) = v (x - a i) := by
      intro i hi
      rw [show y - a i = (y - x) + (x - a i) by abel]
      exact v.map_add_eq_of_lt_right (v.map_sub_swap x y ▸ hxy i hi)
    refine isPseudoLimit_def.mpr ⟨max i₀ i₂, fun i j hi hij ↦ ?_⟩
    rw [max_le_iff] at hi
    rw [hyx i hi.2, hyx j (hi.2.trans hij.le)]
    exact h i j hi.1 hij

/-- If `x` is a pseudolimit of `a`, indexed by a linear order without a largest element, then
for every `g`, the distances `v (x - a i)` are eventually all below `g` or eventually all
above it. -/
theorem IsPseudoLimit.exists_forall_lt_or_forall_gt [NoMaxOrder ι] (hx : v.IsPseudoLimit a x)
    (g : Γ₀) :
    ∃ i₀, (∀ i, i₀ ≤ i → v (x - a i) < g) ∨ ∀ i, i₀ ≤ i → g < v (x - a i) := by
  obtain ⟨i₀, h⟩ := isPseudoLimit_def.mp hx
  by_cases hc : ∃ i, i₀ ≤ i ∧ v (x - a i) < g
  · obtain ⟨i, hi, hig⟩ := hc
    refine ⟨i, Or.inl fun j hj ↦ ?_⟩
    rcases hj.eq_or_lt with rfl | hij
    · exact hig
    · exact (h i j hi hij).trans hig
  · push Not at hc
    refine ⟨i₀, Or.inr fun i hi ↦ ?_⟩
    obtain ⟨j, hij⟩ := exists_gt i
    exact (hc j (hi.trans hij.le)).trans_lt (h i j hi hij)

/-- **Corollary 4.4 of van den Dries.** The values `v (a i)` of a pseudo-Cauchy family are
eventually constant, or eventually strictly decreasing, that is, `0` is a pseudolimit. -/
theorem IsPseudoCauchy.exists_valuation_eq_or_isPseudoLimit_zero (ha : v.IsPseudoCauchy a) :
    (∃ i₀, ∀ i, i₀ ≤ i → v (a i) = v (a i₀)) ∨ v.IsPseudoLimit a 0 := by
  obtain ⟨i₁, he⟩ := ha.exists_valuation_sub_eq
  obtain ⟨i₀, h⟩ := isPseudoCauchy_def.mp ha
  set i₂ := max i₀ i₁
  -- Some term `a i` is farther from `0` than from the later terms: the values are constant.
  by_cases hc : ∃ i j, i₂ ≤ i ∧ i < j ∧ v (a j - a i) < v (a i)
  · obtain ⟨i, j, hi, hij, hlt⟩ := hc
    refine Or.inl ⟨i, fun k hk ↦ ?_⟩
    rcases hk.eq_or_lt with rfl | hik
    · rfl
    · exact v.map_eq_of_sub_lt (he i k j (le_of_max_le_right hi) hik hij ▸ hlt)
  -- Some index has no successor: the family is eventually constant, trivially.
  by_cases hm : ∃ j, i₂ ≤ j ∧ ∀ k, ¬ j < k
  · obtain ⟨j, -, hj⟩ := hm
    exact Or.inl ⟨j, fun k hk ↦ by rw [(hk.lt_or_eq.resolve_left (hj k)).symm]⟩
  -- Otherwise `v (a i)` is the distance from `a i` to the later terms, which decreases.
  push Not at hc hm
  refine Or.inr (isPseudoLimit_zero_iff.mpr ⟨i₂, fun i j hi hij ↦ ?_⟩)
  obtain ⟨k, hjk⟩ := hm j (hi.trans hij.le)
  have hj : v (a j) < v (a j - a i) :=
    (hc j k (hi.trans hij.le) hjk).trans_lt (h i j k (le_of_max_le_left hi) hij hjk)
  rw [show a i = a j - (a j - a i) by abel, v.map_sub_eq_of_lt_right hj]
  exact hj

/-- The values of a family with eventually constant values are not eventually strictly decreasing:
the two cases of `Valuation.IsPseudoCauchy.exists_valuation_eq_or_isPseudoLimit_zero` exclude each
other when the index order has no largest element. -/
theorem not_isPseudoLimit_zero_of_forall_valuation_eq [NoMaxOrder ι] {i₀ : ι} {γ : Γ₀}
    (h : ∀ i, i₀ ≤ i → v (a i) = γ) : ¬ v.IsPseudoLimit a 0 := by
  intro ha
  obtain ⟨i₁, h₁⟩ := isPseudoLimit_zero_iff.1 ha
  obtain ⟨j, hj⟩ := exists_gt (i₀ ⊔ i₁)
  exact (h₁ _ j le_sup_right hj).ne ((h j (le_sup_left.trans hj.le)).trans (h _ le_sup_left).symm)

end Valuation

/-! ### Examples and polynomials -/

namespace Valuation

variable {K Γ₀ ι : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] [LinearOrder ι]
  {v : Valuation K Γ₀}

/-- For `t ≠ 0` with `v t < 1`, the partial sums of the geometric series `∑ tⁿ` have the
pseudolimit `(1 - t)⁻¹`. For the `p`-adic valuation on `ℚ` and `t = p` this is the pseudo-Cauchy
sequence of partial sums of `∑ pⁿ`. -/
theorem isPseudoLimit_geom_sum {t : K} (ht₀ : t ≠ 0) (ht : v t < 1) :
    v.IsPseudoLimit (fun n : ℕ ↦ ∑ m ∈ range n, t ^ m) (1 - t)⁻¹ := by
  have h1 : v (1 - t) = 1 := v.map_one_sub_of_lt ht
  have h1t : (1 - t) ≠ 0 := fun h ↦ by simp [h] at h1
  -- The distance from the `n`-th partial sum to `(1 - t)⁻¹` is `v t ^ n`.
  have hd : ∀ n, v ((1 - t)⁻¹ - ∑ m ∈ range n, t ^ m) = v t ^ n := by
    intro n
    have hs : ∑ m ∈ range n, t ^ m = (1 - t ^ n) * (1 - t)⁻¹ :=
      (eq_mul_inv_iff_mul_eq₀ h1t).2 ((mul_comm _ _).trans (mul_neg_geom_sum t n))
    rw [hs, show (1 - t)⁻¹ - (1 - t ^ n) * (1 - t)⁻¹ = t ^ n * (1 - t)⁻¹ by ring]
    simp [h1]
  refine isPseudoLimit_def.mpr ⟨0, fun i j _ hij ↦ ?_⟩
  rw [hd, hd]
  exact pow_lt_pow_right_of_lt_one₀ (v.pos_iff.2 ht₀) ht hij

variable {a : ι → K} {x : K}

/-- Scaling a family and a candidate pseudolimit by the same nonzero element does not change
whether it is a pseudolimit. -/
@[simp]
theorem isPseudoLimit_const_mul_iff {c : K} (hc : c ≠ 0) :
    v.IsPseudoLimit (fun i ↦ c * a i) (c * x) ↔ v.IsPseudoLimit a x := by
  simp only [isPseudoLimit_def, ← mul_sub, map_mul, mul_lt_mul_iff_right₀ (v.pos_iff.2 hc)]

/-- If `0` is a pseudolimit of `y`, then for nonzero `c`, `d` and `m < n`, the term `d * y i ^ n`
is eventually always smaller, or eventually always larger, than `c * y i ^ m`. -/
private theorem exists_forall_valuation_monomial_lt_or_gt [NoMaxOrder ι] {y : ι → K}
    (hy : v.IsPseudoLimit y 0) {c d : K} (hc : c ≠ 0) (hd : d ≠ 0) {m n : ℕ} (hmn : m < n) :
    ∃ t, (∀ i, t ≤ i → v (d * y i ^ n) < v (c * y i ^ m)) ∨
      ∀ i, t ≤ i → v (c * y i ^ m) < v (d * y i ^ n) := by
  obtain ⟨i₀, h⟩ := isPseudoLimit_zero_iff.mp hy
  -- The ratio `d / c * y i ^ (n - m)` of the two terms has eventually decreasing values.
  set z : ι → K := fun i ↦ d / c * y i ^ (n - m)
  have hcd : 0 < v (d / c) := v.pos_iff.2 (div_ne_zero hd hc)
  have hz : v.IsPseudoLimit z 0 := by
    refine isPseudoLimit_zero_iff.mpr ⟨i₀, fun i j hi hij ↦ ?_⟩
    simp only [z, map_mul, map_pow]
    exact mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ (h i j hi hij) zero_le (Nat.sub_ne_zero_of_lt hmn)) hcd
  -- From `i₀` on, `y i ≠ 0`, so the term `c * y i ^ m` has a nonzero value.
  have hpos : ∀ i, i₀ ≤ i → 0 < v (c * y i ^ m) := by
    intro i hi
    obtain ⟨j, hij⟩ := exists_gt i
    rw [map_mul, map_pow]
    exact mul_pos (v.pos_iff.2 hc)
      (pow_pos (zero_le.trans_lt (h i j hi hij)) m)
  have hdz : ∀ i, v (d * y i ^ n) = v (z i) * v (c * y i ^ m) := by
    intro i
    rw [← map_mul]
    congr 1
    simp only [z]
    rw [show d * y i ^ n = d / c * c * (y i ^ (n - m) * y i ^ m) by
      rw [div_mul_cancel₀ d hc, ← pow_add, Nat.sub_add_cancel hmn.le]]
    ring
  obtain ⟨t, ht⟩ := hz.exists_forall_lt_or_forall_gt 1
  simp only [zero_sub, map_neg] at ht
  refine ⟨max t i₀, ht.imp (fun ht i hi ↦ ?_) (fun ht i hi ↦ ?_)⟩ <;> rw [max_le_iff] at hi <;>
    rw [hdz]
  · exact mul_lt_of_lt_one_left (hpos i hi.2) (ht i hi.1)
  · exact lt_mul_of_one_lt_left (hpos i hi.2) (ht i hi.1)

/-- If `0` is a pseudolimit of `y`, indexed by a linear order without a largest element, then for
every nonzero polynomial `g` one monomial of `g` eventually dominates: for some `k` in the support
of `g`, eventually `v (g (y i)) = v (g.coeff k) * v (y i) ^ k`. -/
theorem IsPseudoLimit.exists_valuation_eval_eq [NoMaxOrder ι] {y : ι → K}
    (hy : v.IsPseudoLimit y 0) {g : K[X]} (hg : g ≠ 0) :
    ∃ k ∈ g.support, ∃ i₀, ∀ i, i₀ ≤ i → v (g.eval (y i)) = v (g.coeff k) * v (y i) ^ k := by
  classical
  obtain ⟨i₀, -⟩ := isPseudoLimit_def.mp hy
  have : Nonempty ι := ⟨i₀⟩
  set s := g.support
  set T : ℕ → ι → Γ₀ := fun m i ↦ v (g.coeff m * y i ^ m)
  -- Any two monomials are eventually strictly comparable, always in the same way.
  have hpair : ∀ p ∈ s ×ˢ s, ∃ t, p.1 ≠ p.2 →
      (∀ i, t ≤ i → T p.1 i < T p.2 i) ∨ ∀ i, t ≤ i → T p.2 i < T p.1 i := by
    rintro ⟨m, n⟩ hp
    rw [mem_product] at hp
    have hm := mem_support_iff.mp hp.1
    have hn := mem_support_iff.mp hp.2
    by_cases hmn : m = n
    · exact ⟨i₀, fun h ↦ (h hmn).elim⟩
    rcases lt_or_gt_of_ne hmn with hlt | hlt
    · obtain ⟨t, ht⟩ := exists_forall_valuation_monomial_lt_or_gt hy hm hn hlt
      exact ⟨t, fun _ ↦ ht.symm⟩
    · obtain ⟨t, ht⟩ := exists_forall_valuation_monomial_lt_or_gt hy hn hm hlt
      exact ⟨t, fun _ ↦ ht⟩
  choose! t ht using hpair
  obtain ⟨M, hM⟩ := ((s ×ˢ s).image t).exists_le
  -- The monomial that is largest at `M` stays strictly largest from `M` on.
  obtain ⟨k, hk, hkmax⟩ := s.exists_max_image (fun m ↦ T m M) (nonempty_support_iff.mpr hg)
  have hdom : ∀ m ∈ s, m ≠ k → ∀ i, M ≤ i → T m i < T k i := by
    intro m hm hmk i hi
    have hp : (m, k) ∈ s ×ˢ s := mem_product.mpr ⟨hm, hk⟩
    have htM : t (m, k) ≤ M := hM _ (mem_image_of_mem t hp)
    refine ((ht _ hp hmk).resolve_right fun h ↦ ?_) i (htM.trans hi)
    exact (h M htM).not_ge (hkmax m hm)
  refine ⟨k, hk, M, fun i hi ↦ ?_⟩
  rw [eval_eq_sum, sum_def, ← map_pow, ← map_mul]
  exact v.map_sum_eq_of_lt hk fun m hm ↦ by
    rw [mem_sdiff, mem_singleton] at hm
    exact hdom m hm.1 hm.2 i hi

/-- The dominant term of a polynomial along a pseudo-convergent family. Let `x` be a pseudolimit
of `a`, indexed by a linear order without a largest element, and let `f` be a nonconstant
polynomial. Then for some `k ≥ 1` whose Hasse derivative `hasseDeriv k f` does not vanish at `x`,
eventually `v (f (a i) - f x) = v ((hasseDeriv k f).eval x) * v (a i - x) ^ k`. In
characteristic `0`, `hasseDeriv k f` is `f⁽ᵏ⁾ / k!`. -/
theorem IsPseudoLimit.exists_valuation_eval_sub_eval_eq [NoMaxOrder ι]
    (hx : v.IsPseudoLimit a x) {f : K[X]} (hf : 0 < f.natDegree) :
    ∃ k, 0 < k ∧ (hasseDeriv k f).eval x ≠ 0 ∧ ∃ i₀, ∀ i, i₀ ≤ i →
      v (f.eval (a i) - f.eval x) = v ((hasseDeriv k f).eval x) * v (a i - x) ^ k := by
  -- Expand `f` around `x`: `f (a i) - f x = g (a i - x)` for `g = taylor x f - f x`.
  set g := taylor x f - C (f.eval x)
  have hg0 : g.coeff 0 = 0 := by simp [g, taylor_coeff_zero]
  have hgk : ∀ k, 0 < k → g.coeff k = (hasseDeriv k f).eval x := by
    intro k hk
    simp [g, coeff_C, hk.ne', taylor_coeff]
  have hg : g ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    have := natDegree_taylor f x
    rw [h, natDegree_C] at this
    omega
  have hgeval : ∀ i, g.eval (a i - x) = f.eval (a i) - f.eval x := by
    intro i
    simp [g, taylor_eval]
  obtain ⟨k, hk, i₀, h⟩ :=
    (isPseudoLimit_sub_const_zero_iff.mpr hx).exists_valuation_eval_eq hg
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ mem_support_iff.mp hk (h0 ▸ hg0)
  refine ⟨k, hk0, hgk k hk0 ▸ mem_support_iff.mp hk, i₀, fun i hi ↦ ?_⟩
  rw [← hgeval, h i hi, hgk k hk0]

/-- If `x` is a pseudolimit of `a`, indexed by a linear order without a largest element, then
`f x` is a pseudolimit of `f (a i)` for every nonconstant polynomial `f`. In particular the family
`f (a i)` is pseudo-Cauchy. -/
theorem IsPseudoLimit.polynomial_eval [NoMaxOrder ι] (hx : v.IsPseudoLimit a x) {f : K[X]}
    (hf : 0 < f.natDegree) : v.IsPseudoLimit (fun i ↦ f.eval (a i)) (f.eval x) := by
  obtain ⟨k, hk, hc, i₀, h⟩ := hx.exists_valuation_eval_sub_eval_eq hf
  obtain ⟨i₁, hx⟩ := isPseudoLimit_def.mp hx
  refine isPseudoLimit_def.mpr ⟨max i₀ i₁, fun i j hi hij ↦ ?_⟩
  rw [max_le_iff] at hi
  rw [v.map_sub_swap (f.eval x) (f.eval (a j)), v.map_sub_swap (f.eval x) (f.eval (a i)),
    h i hi.1, h j (hi.1.trans hij.le), v.map_sub_swap (a i) x, v.map_sub_swap (a j) x]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (hx i j hi.2 hij) zero_le hk.ne')
    (v.pos_iff.2 hc)

/-- If `x` is a pseudolimit in `K` of a family `b` in a subfield `k` and `g` is a nonconstant
polynomial over `k`, then `g x` is a pseudolimit of `g (b i)`. -/
theorem IsPseudoLimit.polynomial_aeval [NoMaxOrder ι] {k : Type*} [Field k] [Algebra k K]
    {b : ι → k} (hx : v.IsPseudoLimit (fun i ↦ algebraMap k K (b i)) x) {g : k[X]}
    (hg : 0 < g.natDegree) :
    v.IsPseudoLimit (fun i ↦ algebraMap k K (g.eval (b i))) (aeval x g) := by
  have := hx.polynomial_eval (f := g.map (algebraMap k K)) (by rwa [natDegree_map])
  simpa only [eval_map_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval] using this

end Valuation
