/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.Algebra.BigOperators.Finset.PartialSum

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
and the equivalence of two additive valuations as the agreement of the orders they induce on the
ring.

## Main results

* `AddValuation.map_prod`, `AddValuation.map_multiset_prod`: finite and multiset products
  become sums of valuations.
* `AddValuation.map_prod_castLE`: the valuation of the product of the first `k` entries of a
  tuple is the prefix sum of their valuations.
* `AddValuation.map_eq_zero_of_pow_eq_one`: roots of unity of nonzero order have valuation zero.
* `AddValuation.map_neg_one_pow`: `v ((-1) ^ k) = 0`.
* `AddValuation.le_map_nsmul`: `v x ≤ v (n • x)`.
* `AddValuation.map_eq_zero_of_isUnit`, `AddValuation.map_le_map_of_dvd`: for an additive valuation
  which is nonnegative on the whole ring, units have valuation `0` and divisors have smaller
  valuation.
* `AddValuation.eq_zero_of_eq_top_of_forall_ne_zero`: an additive valuation taking integer
  values on nonzero elements is infinite only at zero.
* `AddValuation.IsSeqComplete`, `AddValuation.isSeqComplete_iff`: sequential completeness of an
  additive valuation with values in `WithTop Γ`.
* `AddValuation.toValuation_le_toValuation_iff`: the multiplicative form of an additive valuation
  reverses the order of its values.
* `AddValuation.isEquiv_iff_val_le_val`: equivalence of additive valuations unfolded as the
  agreement of their orders, in the orientation of the value monoids.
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

section Ring

/-- A sign `(-1) ^ k` has valuation zero. -/
theorem map_neg_one_pow {R : Type*} [Ring R] (v : AddValuation R Γ₀) (k : ℕ) :
    v ((-1) ^ k) = 0 := by
  rw [v.map_pow, v.map_neg, v.map_one, smul_zero]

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

/-- Two additive valuations are equivalent exactly when they order the elements of the ring in the
same way, read in their value monoids. -/
theorem isEquiv_iff_val_le_val {R Γ'₀ : Type*} [Ring R] [LinearOrderedAddCommMonoidWithTop Γ'₀]
    {v : AddValuation R Γ₀} {w : AddValuation R Γ'₀} :
    v.IsEquiv w ↔ ∀ {x y : R}, v x ≤ v y ↔ w x ≤ w y :=
  -- `AddValuation.IsEquiv` is `Valuation.IsEquiv` in the order dual of the value monoids.
  ⟨fun h x y ↦ h y x, fun h _ _ ↦ h⟩

end AddValuation
