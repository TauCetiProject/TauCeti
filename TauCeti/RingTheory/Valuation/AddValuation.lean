/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.GroupAction.Hom
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.RingTheory.Valuation.Integers
public import TauCeti.Algebra.BigOperators.Finset.PartialSum
public import TauCeti.Algebra.Order.AddGroupWithTop

import Mathlib.Algebra.BigOperators.WithTop
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.Tactic.NoncommRing
import TauCeti.Algebra.Module.Submodule.Cover
import TauCeti.Algebra.Ring.Action.Int
import TauCeti.LinearAlgebra.Span.UnitsSMul
import TauCeti.RingTheory.Valuation.PowSubPow

/-!
# Additive valuations of finite products

An additive valuation turns products into sums. Mathlib records this for a product of two
elements (`AddValuation.map_mul`) and for powers (`AddValuation.map_pow`); this file records the
finite-product form, which is what a valuation computation on a factorised element such as
`f'(x) = ∏ (x - σ x)` uses, and that signs `(-1) ^ k`, as in determinant and coefficient
formulas, have valuation zero, while natural multiples `n • x`, as in binomial coefficient
formulas, have at least the valuation of `x`. For an additive valuation which is nonnegative on
the whole ring, such as the valuation of a discrete valuation ring, units have valuation zero and
valuations increase along divisibility. It also records that an additive valuation taking integer
values on nonzero elements, such as a discrete valuation normalised at a uniformiser, is infinite
only at zero. Finally, it unfolds the order of the multiplicative form of an additive valuation,
deduces that submodules over its ring of integers are stable under scalars of nonnegative
valuation, and unfolds the equivalence of two additive valuations as the agreement of the orders
they induce on the ring.

## Main results

* `AddValuation.comap_apply`: the values of the pullback of an additive valuation along a ring
  homomorphism.
* `AddValuation.mem_of_le_of_mem`: membership in a subring containing the valuation ring
  of a division ring is upward closed in the valuation.
* `AddValuation.map_prod`, `AddValuation.map_multiset_prod`: finite and multiset products
  become sums of valuations.
* `AddValuation.map_prod_castLE`: the valuation of the product of the first `k` entries of a
  tuple is the prefix sum of their valuations.
* `AddValuation.map_eq_zero_of_pow_eq_one`: roots of unity of nonzero order have valuation zero.
* `AddValuation.exists_coe_of_map_prod_eq`: a finite product of finite valuation `k` has factors
  of finite valuations adding up to `k`.
* `AddValuation.map_neg_one_pow`, `AddValuation.map_units_intCast`: `v ((-1) ^ k) = 0`, and
  `v (±1) = 0` for the units `±1` of `ℤ`.
* `AddValuation.le_map_nsmul`: `v x ≤ v (n • x)`; so `AddValuation.le_map_of_mem_zmultiples`:
  `v x ≤ v y` for an integral multiple `y` of `x`.
* `AddValuation.nsmul_add_nsmul_le_map_of_mem_zmultiples`: lower bounds `a ≤ v x` and `b ≤ v y` give
  the bound `m • a + n • b` for the integral multiples of `x ^ m * y ^ n`.
* `AddValuation.three_le_encard_range`: an additive valuation with a finite nonzero value takes at
  least three values.
* `AddValuation.map_eq_zero_of_isUnit`, `AddValuation.map_le_map_of_dvd`: for an additive valuation
  which is nonnegative on the whole ring, units have valuation `0` and divisors have smaller
  valuation.
* `AddValuation.map_one_sub_mul_eq`: `v (1 - a * c) = v (b - 1)` when `a ≡ b` and `c ≡ 1` up to
  a valuation `M > v (b - 1)` and `0 ≤ v a`.
* `AddValuation.map_zpow`: over a division ring, `v (x ^ n) = n • v x` for integers `n`;
  `AddValuation.map_zpow_of_map_eq_one`: for `v x = 1`, `v (x ^ n) = n`;
  `AddValuation.map_div_zpow_of_map_eq`: for `v x = v y` and `y ≠ 0`, `v ((x / y) ^ n) = 0`.
* `AddValuation.map_inv_of_map_eq_zero`, `AddValuation.map_inv_sub_inv`,
  `AddValuation.map_sub_one_le_map_zpow_sub_one`: over a division ring, elements of valuation `0`.
* `AddValuation.eq_zero_of_eq_top_of_forall_ne_zero`: an additive valuation taking integer
  values on nonzero elements is infinite only at zero.
* `AddValuation.IsSeqComplete`, `AddValuation.isSeqComplete_iff`: sequential completeness of an
  additive valuation with values in `WithTop Γ`.
* `AddValuation.toValuation_le_toValuation_iff`: the multiplicative form of an additive valuation
  reverses the order of its values; so `AddValuation.mem_integer_toValuation_iff`: its ring of
  integers consists of the elements of nonnegative additive valuation. Any other ring of integers
  consists of elements of nonnegative valuation too
  (`Valuation.Integers.zero_le_map_algebraMap`).
* `AddValuation.smul_mem_of_nonneg`, `AddValuation.inv_pow_smul_mem_of_le`: a submodule over that
  ring of integers is stable under scalars of nonnegative valuation, and so, for `ϖ ≠ 0` of
  nonnegative valuation, `(ϖ ^ k)⁻¹ • z` in it gives `(ϖ ^ n)⁻¹ • z` in it for `n ≤ k`.
* `AddValuation.smul_mem_iff_of_map_eq_zero`: over a division ring, a scalar of valuation `0`
  neither adds nor removes elements of such a submodule; so
  (`AddValuation.span_range_smul_of_map_eq_zero`) rescaling a family by scalars of valuation `0`
  does not change its span.
* `AddValuation.mem_span_singleton_iff`: over a division ring, `x` lies in the left ideal of the
  ring of integers generated by `y` exactly when `v y ≤ v x`.
* `AddValuation.isUnit_integer_toValuation_iff`: over a division ring, the units of the ring of
  integers are its elements of valuation `0`; so (`AddValuation.isMaximal_of_forall_mem`) a proper
  left ideal containing all other elements is maximal, for instance
  (`AddValuation.isMaximal_span_singleton_of_map_eq_one`) the left ideal generated by an element of
  valuation `1` for a `ℤ`-valued `v`.
* `AddValuation.mem_jacobson_integer_toValuation_iff`: over a division ring, the Jacobson radical
  of the ring of integers consists of its elements of positive valuation.
* `AddValuation.covBy_sup_span_singleton`: over a division ring, a submodule over the ring of
  integers is covered by its sum with the span of `x ∉ M` if it contains every multiple of `x` by a
  scalar of nonzero valuation.
* `Module.Basis.mem_span_integer_iff`: a vector lies in the span of a basis over the ring of
  integers exactly when its coordinates have nonnegative valuation.
* `AddValuation.ne_zero_of_map_eq_one`, `AddValuation.map_pow_of_map_eq_one`: for a `ℤ`-valued
  additive valuation, an element `ϖ` of valuation `1` is nonzero and `v (ϖ ^ n) = n`.
* `AddValuation.isEquiv_iff_val_le_val`: equivalence of additive valuations unfolded as the
  agreement of their orders, in the orientation of the value monoids.

* `TauCeti.ShiftInvariantValuation`: a bundled real-valued additive valuation invariant
  under the integer action on the ring.
* `MulSemiringActionHom.addValuation_smul_eq` and `RingHom.addValuation_smul_eq_of_comp`:
  a nonzero scaling of valuation values along an equivariant ring map transfers invariance
  under the action to the source.

## Provenance

`AddValuation.map_one_sub_mul_eq` and `AddValuation.map_inv_sub_inv` are adapted from grh-lean
(https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/New/Congruences/Selmer/StickelbergerLine.lean`, declarations
`New.Selmer.ellVal_one_sub_mul_eq` and `New.Selmer.ellVal_inv_sub_inv`, stated there for the
valuation of an algebraic closure of `ℚ_ℓ`.
-/

public section

namespace AddValuation

variable {R Γ₀ : Type*} [CommRing R] [LinearOrderedAddCommMonoidWithTop Γ₀]
  (v : AddValuation R Γ₀)

/-- An additive valuation of a finite product is the sum of the valuations of the factors. -/
@[simp]
theorem map_prod {ι : Type*} (s : Finset ι) (f : ι → R) :
    v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [v.map_one]
  | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, v.map_mul, ih]

/-- An additive valuation of a multiset product is the sum of the valuations. -/
@[simp]
theorem map_multiset_prod (s : Multiset R) : v s.prod = (s.map v).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp only [Multiset.prod_cons, v.map_mul, ih, Multiset.map_cons,
      Multiset.sum_cons]

/-- The valuation of the product of the first `k` entries of `s : Fin n → R` is the prefix sum of
length `k` of their valuations. -/
theorem map_prod_castLE {n k : ℕ} (hk : k ≤ n) (s : Fin n → R) :
    v (∏ j : Fin k, s (Fin.castLE hk j)) = TauCeti.prefixSum k fun i ↦ v (s i) := by
  rw [map_prod, TauCeti.prefixSum_eq_sum_castLE hk]

/-- If a finite product has finite valuation `k`, then so does each factor, and the valuations of
the factors add up to `k`. -/
theorem exists_coe_of_map_prod_eq {Γ : Type*} [AddCancelCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (v : AddValuation R (WithTop Γ)) {ι : Type*} {s : Finset ι}
    {f : ι → R} {k : Γ} (hk : v (∏ i ∈ s, f i) = k) :
    ∃ n : ι → Γ, (∀ i ∈ s, v (f i) = n i) ∧ ∑ i ∈ s, n i = k := by
  rw [map_prod] at hk
  have hn : ∀ i, ∃ n : Γ, i ∈ s → v (f i) = n := fun i => by
    by_cases hi : i ∈ s
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp fun ht : v (f i) = ⊤ =>
        WithTop.coe_ne_top (hk.symm.trans (WithTop.sum_eq_top.mpr ⟨i, hi, ht⟩))
      exact ⟨n, fun _ => hn.symm⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose n hn using hn
  refine ⟨n, hn, ?_⟩
  rw [← WithTop.coe_inj, WithTop.coe_sum, ← hk]
  exact Finset.sum_congr rfl fun i hi => (hn i hi).symm

section Ring

/-- The additive valuation `v.comap f` takes the value `v (f s)` at `s`. -/
@[simp]
theorem comap_apply {R S : Type*} [Ring R] [Ring S] (f : S →+* R) (v : AddValuation R Γ₀) (s : S) :
    v.comap f s = v (f s) :=
  Valuation.comap_apply f v s

/-- The additive valuation of a unit is finite. -/
theorem ne_top_of_isUnit {R : Type*} [Ring R] [Nontrivial Γ₀]
    (v : AddValuation R Γ₀) {x : R} (hx : IsUnit x) : v x ≠ ⊤ := by
  intro htop
  have h := congrArg v hx.unit.mul_inv
  rw [v.map_mul, hx.unit_spec, htop, top_add, v.map_one] at h
  exact LinearOrderedAddCommMonoidWithTop.top_ne_zero h

/-- A sign `(-1) ^ k` has valuation zero. -/
theorem map_neg_one_pow {R : Type*} [Ring R] (v : AddValuation R Γ₀) (k : ℕ) :
    v ((-1) ^ k) = 0 := by
  rw [v.map_pow, v.map_neg, v.map_one, smul_zero]

/-- The image of a unit `±1` of `ℤ` has valuation zero. -/
@[simp]
theorem map_units_intCast {R : Type*} [Ring R] (v : AddValuation R Γ₀) (u : ℤˣ) :
    v ((u : ℤ) : R) = 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [v.map_neg, v.map_one]

/-- A root of unity of nonzero order has additive valuation zero. -/
theorem map_eq_zero_of_pow_eq_one {R : Type*} [Ring R] (v : AddValuation R Γ₀)
    {x : R} {n : ℕ} (hn : n ≠ 0) (hx : x ^ n = 1) : v x = 0 := by
  have H : n • v x = 0 := by rw [← v.map_pow, hx, v.map_one]
  rcases lt_trichotomy (v x) 0 with h | h | h
  · exact ((nsmul_neg h hn).ne H).elim
  · exact h
  · exact ((nsmul_pos h hn).ne' H).elim

/-- A natural multiple `n • x` has at least the valuation of `x`. -/
theorem le_map_nsmul {R : Type*} [Ring R] (v : AddValuation R Γ₀) (n : ℕ) (x : R) :
    v x ≤ v (n • x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul]; exact v.map_le_add ih le_rfl

/-- An integral multiple of `x` has at least the valuation of `x`. -/
theorem le_map_of_mem_zmultiples {R : Type*} [Ring R] (v : AddValuation R Γ₀) {x y : R}
    (hy : y ∈ AddSubgroup.zmultiples x) : v x ≤ v y := by
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [natCast_zsmul]
    exact v.le_map_nsmul m x
  · rw [neg_zsmul, natCast_zsmul, v.map_neg]
    exact v.le_map_nsmul m x

/-- An integral multiple of `x ^ m * y ^ n` has valuation at least `m • a + n • b` if `x` and `y`
have valuation at least `a` and `b`. -/
theorem nsmul_add_nsmul_le_map_of_mem_zmultiples {R : Type*} [Ring R] (v : AddValuation R Γ₀)
    {x y z : R} {m n : ℕ} {a b : Γ₀} (hx : a ≤ v x) (hy : b ≤ v y)
    (hz : z ∈ AddSubgroup.zmultiples (x ^ m * y ^ n)) : m • a + n • b ≤ v z := by
  refine le_trans ?_ (v.le_map_of_mem_zmultiples hz)
  rw [v.map_mul, v.map_pow, v.map_pow]
  gcongr

/-- An additive valuation with a value `v x` different from `0` and `⊤` takes at least three values,
namely `v 0 = ⊤`, `v 1 = 0` and `v x`. -/
theorem three_le_encard_range {R : Type*} [Ring R] (v : AddValuation R Γ₀) {x : R}
    (hx : v x ≠ 0) (hx' : v x ≠ ⊤) : 3 ≤ (Set.range v).encard := by
  have h0 : (⊤ : Γ₀) ≠ 0 := fun h ↦ hx' (by rw [← add_zero (v x), ← h, add_top])
  rw [← Set.encard_eq_three.mpr ⟨⊤, 0, v x, h0, hx'.symm, hx.symm, rfl⟩]
  exact Set.encard_le_encard (Set.insert_subset ⟨0, v.map_zero⟩
    (Set.pair_subset ⟨1, v.map_one⟩ ⟨x, rfl⟩))

/-- For an additive valuation which is nonnegative on the whole ring, units have valuation `0`. -/
theorem map_eq_zero_of_isUnit {R : Type*} [Ring R] {v : AddValuation R Γ₀}
    (hv : ∀ x, 0 ≤ v x) {u : R} (hu : IsUnit u) : v u = 0 := by
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  have h := congrArg v hw
  rw [v.map_mul, v.map_one] at h
  exact le_antisymm (h ▸ le_add_of_nonneg_right (hv w)) (hv u)

/-- For an additive valuation which is nonnegative on the whole ring, a divisor has at most the
valuation of its multiples. -/
theorem map_le_map_of_dvd {R : Type*} [Ring R] {v : AddValuation R Γ₀}
    (hv : ∀ x, 0 ≤ v x) {a b : R} (h : a ∣ b) : v a ≤ v b := by
  obtain ⟨c, rfl⟩ := h
  rw [v.map_mul]
  exact le_add_of_nonneg_right (hv c)

/-- An additive valuation `v : AddValuation R (WithTop Γ)` is sequentially complete if every
sequence whose consecutive differences have unboundedly large valuations converges with respect
to `v`. -/
def IsSeqComplete {R Γ : Type*} [Ring R] [AddCancelCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (v : AddValuation R (WithTop Γ)) : Prop :=
  ∀ u : ℕ → R,
    (∀ M : Γ, ∃ N : ℕ, ∀ n ≥ N, (M : WithTop Γ) ≤ v (u (n + 1) - u n)) →
    ∃ x : R, ∀ M : Γ, ∃ N : ℕ, ∀ n ≥ N, (M : WithTop Γ) ≤ v (x - u n)

/-- Unfolding `AddValuation.IsSeqComplete` into sequential convergence from unbounded consecutive
difference valuations. -/
theorem isSeqComplete_iff {R Γ : Type*} [Ring R] [AddCancelCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] {v : AddValuation R (WithTop Γ)} :
    v.IsSeqComplete ↔
      ∀ u : ℕ → R,
        (∀ M : Γ, ∃ N : ℕ, ∀ n ≥ N, (M : WithTop Γ) ≤ v (u (n + 1) - u n)) →
        ∃ x : R, ∀ M : Γ, ∃ N : ℕ, ∀ n ≥ N, (M : WithTop Γ) ≤ v (x - u n) :=
  Iff.rfl

/-- If `0 ≤ v a`, `a ≡ b` and `c ≡ 1` up to valuation `M`, and `v (b - 1) < M`, then
`v (1 - a * c) = v (b - 1)`. -/
theorem map_one_sub_mul_eq {R : Type*} [Ring R] (v : AddValuation R Γ₀) {a b c : R} {M : Γ₀}
    (ha : 0 ≤ v a) (hab : M ≤ v (a - b)) (hc : M ≤ v (c - 1)) (hb : v (b - 1) < M) :
    v (1 - a * c) = v (b - 1) := by
  have h_rest : M ≤ v (a * (c - 1) + (a - b)) :=
    v.map_le_add (by rw [v.map_mul]; exact le_add_of_nonneg_of_le ha hc) hab
  rw [v.map_sub_swap, show a * c - 1 = (b - 1) + (a * (c - 1) + (a - b)) by noncomm_ring,
    v.map_add_eq_of_lt_left (hb.trans_le h_rest)]

variable {R Γ : Type*} [Ring R] [AddCancelCommMonoid Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [IntCast Γ] {v : AddValuation R (WithTop Γ)}

/-- An additive valuation with values in `WithTop Γ` taking integer values on nonzero elements is
infinite only at zero. -/
theorem eq_zero_of_eq_top_of_forall_ne_zero
    (hint : ∀ x, x ≠ 0 → ∃ n : ℤ, v x = ((n : Γ) : WithTop Γ)) (x : R) (hx : v x = ⊤) :
    x = 0 := by
  by_contra h
  obtain ⟨n, hn⟩ := hint x h
  exact WithTop.coe_ne_top (hn.symm.trans hx)

end Ring

/-- The multiplicative form `AddValuation.toValuation v` of an additive valuation reverses the order
of its values. -/
theorem toValuation_le_toValuation_iff {R : Type*} [Ring R] (v : AddValuation R Γ₀) {x y : R} :
    toValuation v x ≤ toValuation v y ↔ v y ≤ v x := by
  rw [toValuation_apply, toValuation_apply, Multiplicative.ofAdd_le, OrderDual.toDual_le_toDual]

/-- The multiplicative form `AddValuation.toValuation v` of an additive valuation reverses the
strict order of its values. -/
theorem toValuation_lt_toValuation_iff {R : Type*} [Ring R] (v : AddValuation R Γ₀) {x y : R} :
    toValuation v x < toValuation v y ↔ v y < v x := by
  rw [toValuation_apply, toValuation_apply, Multiplicative.ofAdd_lt, OrderDual.toDual_lt_toDual]

/-- Two elements have the same multiplicative valuation `AddValuation.toValuation v` exactly when
they have the same additive valuation. -/
theorem toValuation_eq_toValuation_iff {R : Type*} [Ring R] (v : AddValuation R Γ₀) {x y : R} :
    toValuation v x = toValuation v y ↔ v x = v y := by
  rw [toValuation_apply, toValuation_apply, Multiplicative.ofAdd.injective.eq_iff,
    OrderDual.toDual_inj]

/-- An element lies in the ring of integers of the multiplicative form `AddValuation.toValuation v`
of an additive valuation exactly when its additive valuation is nonnegative. -/
@[simp]
theorem mem_integer_toValuation_iff {R Γ : Type*} [Ring R] [LinearOrderedAddCommGroupWithTop Γ]
    (v : AddValuation R Γ) {x : R} :
    x ∈ (toValuation v).integer ↔ 0 ≤ v x := by
  rw [Valuation.mem_integer_iff, ← (toValuation v).map_one, toValuation_le_toValuation_iff,
    v.map_one]

/-- If `O` is a ring of integers for an additive valuation `v`, its elements have nonnegative
valuation. -/
theorem _root_.Valuation.Integers.zero_le_map_algebraMap {R Γ O : Type*} [CommRing R]
    [LinearOrderedAddCommGroupWithTop Γ] {v : AddValuation R Γ} [CommRing O] [Algebra O R]
    (hO : (toValuation v).Integers O) (x : O) : 0 ≤ v (algebraMap O R x) :=
  (mem_integer_toValuation_iff v).mp ((Valuation.mem_integer_iff _ _).mpr (hO.map_le_one x))

/-- A submodule over the ring of integers of `AddValuation.toValuation v` is stable under
multiplication by every element of nonnegative valuation. -/
theorem smul_mem_of_nonneg {R Γ E : Type*} [Ring R] [LinearOrderedAddCommGroupWithTop Γ]
    {v : AddValuation R Γ} [AddCommMonoid E] [Module R E] [Module (toValuation v).integer E]
    [IsScalarTower (toValuation v).integer R E] {N : Submodule (toValuation v).integer E} {c : R}
    (hc : 0 ≤ v c) {x : E} (hx : x ∈ N) : c • x ∈ N := by
  have := N.smul_mem ⟨c, (mem_integer_toValuation_iff v).mpr hc⟩ hx
  rwa [← smul_one_smul R, Subring.smul_def, smul_eq_mul, mul_one] at this

/-- In the ring of integers of `AddValuation.toValuation v`, for an additive valuation `v` on a
division ring, `x` lies in the left ideal generated by `y` exactly when `v y ≤ v x`. -/
theorem mem_span_singleton_iff {K Γ : Type*} [DivisionRing K] [LinearOrderedAddCommGroupWithTop Γ]
    (v : AddValuation K Γ) {x y : (toValuation v).integer} :
    x ∈ Ideal.span {y} ↔ v (y : K) ≤ v (x : K) := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    rw [Subring.coe_mul, v.map_mul]
    exact le_add_of_nonneg_left ((mem_integer_toValuation_iff v).mp a.property)
  · intro hxy
    rcases eq_or_ne (y : K) 0 with hy | hy
    · have hx : (x : K) = 0 := v.top_iff.mp (top_le_iff.mp (by simpa [hy] using hxy))
      exact ⟨0, Subtype.ext (by simp [hx])⟩
    · refine ⟨⟨x * (y : K)⁻¹, (mem_integer_toValuation_iff v).mpr ?_⟩,
        Subtype.ext (inv_mul_cancel_right₀ hy _)⟩
      rw [← v.map_one, ← mul_inv_cancel₀ hy, v.map_mul, v.map_mul]
      gcongr

/-- A vector lies in the span of a basis over the ring of integers of `AddValuation.toValuation v`
exactly when its coordinates have nonnegative valuation. -/
theorem _root_.Module.Basis.mem_span_integer_iff {R Γ ι E : Type*} [Ring R]
    [LinearOrderedAddCommGroupWithTop Γ] {v : AddValuation R Γ} [AddCommGroup E] [Module R E]
    (e : Module.Basis ι R E) {x : E} :
    x ∈ Submodule.span (toValuation v).integer (Set.range e) ↔ ∀ i, 0 ≤ v (e.repr x i) := by
  classical
  refine ⟨fun hx i => ?_, fun hx => ?_⟩
  · induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      rw [e.repr_self_apply]
      split_ifs <;> simp
    | zero => simp
    | add x y _ _ hx hy => simpa using v.map_le_add hx hy
    | smul c x _ hx =>
      simpa [Subring.smul_def] using
        add_nonneg ((mem_integer_toValuation_iff v).mp c.property) hx
  · rw [← e.linearCombination_repr x, Finsupp.linearCombination_apply]
    exact Submodule.sum_mem _ fun i _ =>
      smul_mem_of_nonneg (hx i) (Submodule.subset_span (Set.mem_range_self i))

/-- An element of valuation `1` for a `ℤ`-valued additive valuation is nonzero. -/
theorem ne_zero_of_map_eq_one {R : Type*} [Ring R] {v : AddValuation R (WithTop ℤ)} {x : R}
    (hx : v x = 1) : x ≠ 0 := by
  rintro rfl
  simp at hx

/-- The `n`-th power of an element of valuation `1` has valuation `n`. -/
theorem map_pow_of_map_eq_one {R : Type*} [Ring R] {v : AddValuation R (WithTop ℤ)} {x : R}
    (hx : v x = 1) (n : ℕ) : v (x ^ n) = ((n : ℤ) : WithTop ℤ) := by
  rw [v.map_pow, hx, nsmul_one, WithTop.coe_natCast]

section DivisionRing

variable {K : Type*} [DivisionRing K]

/-- Over a division ring, the inverse of an element of valuation `0` has valuation `0`. -/
theorem map_inv_of_map_eq_zero (v : AddValuation K Γ₀) {a : K} (ha : v a = 0) : v a⁻¹ = 0 := by
  rcases eq_or_ne a 0 with rfl | h0
  · rwa [inv_zero]
  have h := v.map_mul a a⁻¹
  rwa [mul_inv_cancel₀ h0, v.map_one, ha, zero_add, eq_comm] at h

/-- Over a division ring, multiplication by an element `d` of valuation `0` preserves and reflects
membership in a submodule over the ring of integers of `AddValuation.toValuation v`. -/
theorem smul_mem_iff_of_map_eq_zero {Γ E : Type*} [LinearOrderedAddCommGroupWithTop Γ]
    {v : AddValuation K Γ} [AddCommMonoid E] [Module K E] [Module (toValuation v).integer E]
    [IsScalarTower (toValuation v).integer K E] {N : Submodule (toValuation v).integer E} {d : K}
    (hd : v d = 0) {x : E} : d • x ∈ N ↔ x ∈ N := by
  refine ⟨fun h => ?_, smul_mem_of_nonneg hd.ge⟩
  have hd0 : d ≠ 0 :=
    v.ne_top_iff.mp (hd.trans_ne LinearOrderedAddCommGroupWithTop.top_ne_zero.symm)
  simpa [inv_smul_smul₀ hd0] using smul_mem_of_nonneg (v.map_inv_of_map_eq_zero hd).ge h

/-- Over a division ring, the units of the ring of integers of `AddValuation.toValuation v` are its
elements of valuation `0`. -/
theorem isUnit_integer_toValuation_iff {Γ : Type*} [LinearOrderedAddCommGroupWithTop Γ]
    {v : AddValuation K Γ} {x : (toValuation v).integer} : IsUnit x ↔ v (x : K) = 0 := by
  constructor
  · intro hx
    obtain ⟨y, hxy, -⟩ := isUnit_iff_exists.mp hx
    have h : v (x : K) + v (y : K) = 0 := by
      rw [← v.map_mul, ← Subring.coe_mul, hxy, Subring.coe_one, v.map_one]
    exact ((add_eq_zero_iff_of_nonneg_left ((mem_integer_toValuation_iff v).mp x.property)
      ((mem_integer_toValuation_iff v).mp y.property)).mp h).1
  · intro hx
    have hx0 : (x : K) ≠ 0 :=
      v.ne_top_iff.mp (hx.trans_ne LinearOrderedAddCommGroupWithTop.top_ne_zero.symm)
    let y : (toValuation v).integer :=
      ⟨(x : K)⁻¹, (mem_integer_toValuation_iff v).mpr (v.map_inv_of_map_eq_zero hx).ge⟩
    exact isUnit_iff_exists.mpr
      ⟨y, Subtype.ext (mul_inv_cancel₀ hx0), Subtype.ext (inv_mul_cancel₀ hx0)⟩

/-- Over a division ring, the Jacobson radical of the ring of integers of
`AddValuation.toValuation v` consists of its elements of positive valuation. -/
theorem mem_jacobson_integer_toValuation_iff {Γ : Type*} [LinearOrderedAddCommGroupWithTop Γ]
    {v : AddValuation K Γ} {x : (toValuation v).integer} :
    x ∈ Ring.jacobson (toValuation v).integer ↔ 0 < v (x : K) := by
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  simp only [Ideal.mem_bot]
  constructor
  · intro hx
    refine ((mem_integer_toValuation_iff v).mp x.property).lt_of_ne' fun h0 => ?_
    -- If `x` were a unit, then `y = -x⁻¹` would give `-z + z - 1 = 0`.
    obtain ⟨u, rfl⟩ := isUnit_integer_toValuation_iff.mpr h0
    obtain ⟨z, hz⟩ := hx (-(u⁻¹ : (toValuation v).integerˣ))
    simp [mul_assoc] at hz
  · intro hx y
    have hyx : v (1 : K) < v (y * x : K) := by
      rw [v.map_one, v.map_mul]
      exact hx.trans_le (le_add_of_nonneg_left ((mem_integer_toValuation_iff v).mp y.property))
    -- So `y x + 1` is a unit, and its inverse is the required `z`.
    obtain ⟨u, hu⟩ : IsUnit (y * x + 1) := by
      rw [isUnit_integer_toValuation_iff, Subring.coe_add, Subring.coe_mul, Subring.coe_one,
        v.map_add_eq_of_lt_right hyx, v.map_one]
    refine ⟨(u⁻¹ : (toValuation v).integerˣ), ?_⟩
    rw [mul_assoc, ← mul_add_one, ← hu, Units.inv_mul, sub_self]

/-- Over a division ring, rescaling the vectors of a family by scalars of valuation `0` does not
change its span over the ring of integers of `AddValuation.toValuation v`. -/
theorem span_range_smul_of_map_eq_zero {Γ E ι : Type*} [LinearOrderedAddCommGroupWithTop Γ]
    {v : AddValuation K Γ} [AddCommMonoid E] [Module K E] [Module (toValuation v).integer E]
    [IsScalarTower (toValuation v).integer K E] {w : ι → K} (hw : ∀ i, v (w i) = 0) (f : ι → E) :
    Submodule.span (toValuation v).integer (Set.range fun i => w i • f i) =
      Submodule.span (toValuation v).integer (Set.range f) := by
  -- The scalars `w i` are units of the ring of integers.
  choose u hu using fun i => isUnit_integer_toValuation_iff
    (x := ⟨w i, (mem_integer_toValuation_iff v).mpr (hw i).ge⟩).mpr (hw i)
  have h (i : ι) : u i • f i = w i • f i := by
    rw [Units.smul_def, hu, ← smul_one_smul K, Subring.smul_def, smul_eq_mul, mul_one]
  simpa only [Set.image_univ, h] using Submodule.span_image_units_smul f u Set.univ

/-- Over a division ring, a proper left ideal of the ring of integers of
`AddValuation.toValuation v` which contains every element of nonzero valuation is maximal. -/
theorem isMaximal_of_forall_mem {Γ : Type*} [LinearOrderedAddCommGroupWithTop Γ]
    {v : AddValuation K Γ} {I : Ideal (toValuation v).integer} (hI : I ≠ ⊤)
    (h : ∀ x : (toValuation v).integer, v (x : K) ≠ 0 → x ∈ I) : I.IsMaximal := by
  refine Ideal.isMaximal_def.mpr ⟨hI, fun J hIJ => ?_⟩
  obtain ⟨x, hxJ, hxI⟩ := exists_mem_notMem_of_lt hIJ
  exact J.eq_top_of_isUnit_mem hxJ
    (isUnit_integer_toValuation_iff.mpr (not_imp_comm.mp (h x) hxI))

/-- For an additive valuation `v : K → ℤ ∪ {∞}` on a division ring, an element `ϖ` of valuation `1`
generates a maximal left ideal of the valuation ring. -/
theorem isMaximal_span_singleton_of_map_eq_one {K : Type*} [DivisionRing K]
    {v : AddValuation K (WithTop ℤ)} {ϖ : (toValuation v).integer} (hϖ : v ϖ = 1) :
    (Ideal.span {ϖ}).IsMaximal := by
  refine isMaximal_of_forall_mem ?_ fun x hx => ?_
  · rw [Ideal.ne_top_iff_one, mem_span_singleton_iff, hϖ, OneMemClass.coe_one, v.map_one]
    exact one_pos.not_ge
  · have hx0 := (mem_integer_toValuation_iff v).mp x.property
    rw [mem_span_singleton_iff, hϖ]
    generalize v (x : K) = w at hx hx0 ⊢
    induction w using WithTop.recTopCoe with
    | top => exact le_top
    | coe k =>
      norm_cast at hx hx0 ⊢
      omega

/-- Over a division ring, let `M` be a submodule over the ring of integers of
`AddValuation.toValuation v` and let `x ∉ M`. If every multiple `d • x` with `v d ≠ 0` lies in `M`,
then adjoining `x` to `M` gives a submodule covering `M`. -/
theorem covBy_sup_span_singleton {Γ E : Type*} [LinearOrderedAddCommGroupWithTop Γ]
    {v : AddValuation K Γ} [AddCommMonoid E] [Module (toValuation v).integer E]
    {M : Submodule (toValuation v).integer E} {x : E} (hxM : x ∉ M)
    (hsmul : ∀ d : (toValuation v).integer, v (d : K) ≠ 0 → d • x ∈ M) :
    M ⋖ M ⊔ Submodule.span _ {x} := by
  -- The left ideal of the `d` with `d • x ∈ M` is maximal.
  let I : Ideal (toValuation v).integer := M.comap (LinearMap.toSpanSingleton _ _ x)
  have hmem (d : (toValuation v).integer) : d ∈ I ↔ d • x ∈ M := by simp [I]
  have hI : I.IsMaximal :=
    isMaximal_of_forall_mem ((Ideal.ne_top_iff_one I).mpr (by simpa [hmem] using hxM))
      fun d hd => (hmem d).mpr (hsmul d hd)
  exact (M.wcovBy_sup_span_singleton_of_isMaximal hI x fun d => (hmem d).mp).covBy_of_ne
    fun heq => hxM (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))

/-- Over a division ring, for elements `a`, `b` of valuation `0`, `v (a⁻¹ - b⁻¹) = v (a - b)`. -/
theorem map_inv_sub_inv (v : AddValuation K Γ₀) {a b : K} (ha : v a = 0) (hb : v b = 0) :
    v (a⁻¹ - b⁻¹) = v (a - b) := by
  rcases subsingleton_or_nontrivial Γ₀ with _ | _
  · exact Subsingleton.elim _ _
  rw [inv_sub_inv' (v.ne_top_iff.1 (by simp [ha])) (v.ne_top_iff.1 (by simp [hb])), v.map_mul,
    v.map_mul, v.map_inv_of_map_eq_zero ha, v.map_inv_of_map_eq_zero hb, zero_add, add_zero,
    v.map_sub_swap]

/-- Over a division ring, if `v q = 0`, then `v (q - 1) ≤ v (q ^ k - 1)` for every integer `k`. -/
theorem map_sub_one_le_map_zpow_sub_one (v : AddValuation K Γ₀) {q : K} (hq : v q = 0)
    (k : ℤ) : v (q - 1) ≤ v (q ^ k - 1) := by
  have h_one : v.toValuation q ≤ 1 := by
    rw [← v.toValuation.map_one, toValuation_le_toValuation_iff, hq, v.map_one]
  have h_nat (n : ℕ) : v (q - 1) ≤ v (q ^ n - 1) :=
    (toValuation_le_toValuation_iff v).1 (v.toValuation.map_pow_sub_one_le h_one n)
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa using h_nat n
  · have hqn : v (q ^ n) = 0 := by rw [v.map_pow, hq, nsmul_zero]
    calc v (q - 1) ≤ v (q ^ n - 1) := h_nat n
      _ = v ((q ^ n)⁻¹ - 1⁻¹) := (v.map_inv_sub_inv hqn v.map_one).symm
      _ = v (q ^ (-(n : ℤ)) - 1) := by rw [zpow_neg, zpow_natCast, inv_one]

/-- Over a division ring, `v (x ^ n) = n • v x` for every integer `n`. -/
@[simp]
theorem map_zpow {Γ : Type*} [LinearOrderedAddCommGroupWithTop Γ] (v : AddValuation K Γ)
    (x : K) (n : ℤ) : v (x ^ n) = n • v x := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, v.map_pow, natCast_zsmul]
  · rw [zpow_neg, zpow_natCast, v.map_inv, v.map_pow, neg_zsmul, natCast_zsmul]

/-- Over a division ring, the `n`-th power of an element of valuation `1` has valuation `n`, for
every integer `n`. -/
theorem map_zpow_of_map_eq_one {v : AddValuation K (WithTop ℤ)} {x : K} (hx : v x = 1) (n : ℤ) :
    v (x ^ n) = n := by
  rw [map_zpow, hx]
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [natCast_zsmul, nsmul_one, WithTop.coe_natCast]
  · rw [neg_zsmul, natCast_zsmul, nsmul_one, WithTop.LinearOrderedAddCommGroup.coe_neg,
      WithTop.coe_natCast]

/-- Over a division ring, the powers of a quotient `x / y` of two elements of the same valuation,
with `y ≠ 0`, have valuation `0`. -/
theorem map_div_zpow_of_map_eq {Γ : Type*} [LinearOrderedAddCommGroupWithTop Γ]
    {v : AddValuation K Γ} {x y : K} (hxy : v x = v y) (hy : y ≠ 0) (n : ℤ) :
    v ((x / y) ^ n) = 0 := by
  rw [map_zpow, v.map_div, hxy,
    LinearOrderedAddCommGroupWithTop.sub_self_eq_zero_iff_ne_top.mpr (v.ne_top_iff.mpr hy),
    smul_zero]

/-- If `(ϖ ^ k)⁻¹ • z` lies in a submodule over the ring of integers of
`AddValuation.toValuation v`, then so does `(ϖ ^ n)⁻¹ • z` for every `n ≤ k`, when `ϖ ≠ 0` has
nonnegative valuation. -/
theorem inv_pow_smul_mem_of_le {Γ E : Type*} [LinearOrderedAddCommGroupWithTop Γ]
    {v : AddValuation K Γ} [AddCommMonoid E] [Module K E] [Module (toValuation v).integer E]
    [IsScalarTower (toValuation v).integer K E] {N : Submodule (toValuation v).integer E} {ϖ : K}
    (hϖ0 : ϖ ≠ 0) (hϖ : 0 ≤ v ϖ) {z : E} {n k : ℕ} (hz : (ϖ ^ k)⁻¹ • z ∈ N) (hnk : n ≤ k) :
    (ϖ ^ n)⁻¹ • z ∈ N := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk
  have : (ϖ ^ n)⁻¹ • z = ϖ ^ d • ((ϖ ^ (n + d))⁻¹ • z) := by
    rw [smul_smul, pow_add, mul_inv_rev, mul_inv_cancel_left₀ (pow_ne_zero _ hϖ0)]
  rw [this]
  exact smul_mem_of_nonneg (by rw [v.map_pow]; exact nsmul_nonneg hϖ _) hz

/-- In a subring containing all elements of nonnegative valuation, membership
is preserved on passing to an element of greater or equal valuation. -/
theorem mem_of_le_of_mem {Γ : Type*} [LinearOrderedAddCommMonoidWithTop Γ]
    (v : AddValuation K Γ) {S : Subring K} (hs : ∀ z : K, 0 ≤ v z → z ∈ S)
    {x y : K} (h : v x ≤ v y) (hx : x ∈ S) : y ∈ S := by
  by_cases hz : x = 0
  · exact hs y (le_trans (by simp [hz]) h)
  have hd := add_le_add_left h (v x⁻¹)
  rw [← v.map_mul, mul_inv_cancel₀ hz, v.map_one, ← v.map_mul] at hd
  simpa only [mul_assoc, inv_mul_cancel₀ hz, mul_one] using S.mul_mem (hs _ hd) hx

end DivisionRing

/-- Two additive valuations are equivalent exactly when they order the elements of the ring in the
same way, read in their value monoids. -/
theorem isEquiv_iff_val_le_val {R Γ'₀ : Type*} [Ring R] [LinearOrderedAddCommMonoidWithTop Γ'₀]
    {v : AddValuation R Γ₀} {w : AddValuation R Γ'₀} :
    v.IsEquiv w ↔ ∀ {x y : R}, v x ≤ v y ↔ w x ≤ w y :=
  -- `AddValuation.IsEquiv` is `Valuation.IsEquiv` in the order dual of the value monoids.
  ⟨fun h x y ↦ h y x, fun h _ _ ↦ h⟩

end AddValuation

namespace MulSemiringActionHom

/-- Invariance descends along an equivariant ring map scaling valuations by a nonzero factor. -/
theorem addValuation_smul_eq {G K L : Type*} [Monoid G] [Ring K] [Ring L]
    [MulSemiringAction G K] [MulSemiringAction G L] (f : K →+*[G] L)
    {vK : AddValuation K (WithTop ℝ)} {vL : AddValuation L (WithTop ℝ)}
    (hvL : ∀ (a : G) (x : L), vL (a • x) = vL x)
    {r : ℝ} (hr : r ≠ 0) (hval : ∀ x : K, vL (f x) = (vK x).map (r * ·))
    (a : G) (x : K) : vK (a • x) = vK x := by
  apply WithTop.map_injective (mul_right_injective₀ hr)
  rw [← hval, ← hval, map_smul, hvL]

end MulSemiringActionHom

namespace TauCeti

/-- An additive valuation preserved by every integer power of the coefficient shift. -/
abbrev ShiftInvariantValuation (K : Type*) [Ring K] [MulSemiringAction (Multiplicative ℤ) K] :=
  {v : AddValuation K (WithTop ℝ) // ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x}

end TauCeti

namespace RingHom

/-- Shift invariance descends along an equivariant ring homomorphism that scales valuation
values by a nonzero factor. -/
theorem addValuation_smul_eq_of_comp {K L : Type*} [Ring K] [Ring L]
    [MulSemiringAction (Multiplicative ℤ) K] [MulSemiringAction (Multiplicative ℤ) L]
    (f : K →+* L)
    (hf : f.comp (MulSemiringAction.toRingEquiv (Multiplicative ℤ) K
      (Multiplicative.ofAdd (1 : ℤ)) : K →+* K) =
        (MulSemiringAction.toRingEquiv (Multiplicative ℤ) L
          (Multiplicative.ofAdd (1 : ℤ)) : L →+* L).comp f)
    {vK : AddValuation K (WithTop ℝ)} (vL : TauCeti.ShiftInvariantValuation L)
    {r : ℝ} (hr : r ≠ 0) (hval : ∀ x : K, vL.val (f x) = (vK x).map (r * ·)) :
    ∀ (a : Multiplicative ℤ) (x : K), vK (a • x) = vK x :=
  (f.toMulSemiringActionHomOfComp hf).addValuation_smul_eq vL.prop hr fun x ↦ by
    rw [RingHom.toMulSemiringActionHomOfComp_apply]
    exact hval x

end RingHom
