/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.RingTheory.Ideal.Maps

import TauCeti.Data.ENat.Lattice

/-!
# The order of an element with respect to an ideal

For an ideal `I` of a commutative semiring `R` and `x ∈ R`, the `I`-adic order
`ord_I(x) = sup {n : x ∈ I ^ n} ∈ ℕ ∪ {∞}` is `Ideal.adicOrder I x`. Since the powers of `I`
decrease, `n ≤ ord_I(x)` exactly when `x ∈ I ^ n` (`Ideal.natCast_le_adicOrder_iff`), and
`ord_I(x) = ∞` exactly when `x` lies in every power of `I`.

The order is superadditive on products, `ord_I(x) + ord_I(y) ≤ ord_I(x * y)`, and at least the
smaller order on sums. Superadditivity is what makes the normalized orders `ord_I(xⁿ) / n` converge,
to the asymptotic Samuel function of `I` (`Ideal.asymptoticSamuelFunction`). The order is not
additive in general: for `I = (x²)` in `k[x]`, `ord_I(x) = 0` while `ord_I(x²) = 1`.

For the maximal ideal of a local ring, `ord_𝔪(x)` is the local order of the principal ideal
`(x)` (`Ideal.localOrder_span_singleton`).

## Main definitions

* `Ideal.adicOrder I x`: the `I`-adic order of `x`, in `ℕ∞`.

## Main results

* `Ideal.natCast_le_adicOrder_iff`: `n ≤ ord_I(x)` if and only if `x ∈ I ^ n`.
* `Ideal.adicOrder_eq_top_iff`: `ord_I(x) = ∞` if and only if `x ∈ I ^ n` for every `n`.
* `Ideal.adicOrder_add_le_adicOrder_mul`: `ord_I(x) + ord_I(y) ≤ ord_I(x * y)`.
* `Ideal.adicOrder_span_singleton_pow_self`: `ord_{(a)}(aⁿ) = n` for a regular nonunit `a`.
* `Ideal.min_adicOrder_le_adicOrder_add`: `min (ord_I(x)) (ord_I(y)) ≤ ord_I(x + y)`.

## References

* I. Swanson and C. Huneke, *Integral Closure of Ideals, Rings, and Modules*, London Math. Soc.
  Lecture Note Ser. 336, Cambridge Univ. Press, 2006: Definition 6.7.7.
-/

public section

namespace Ideal

section CommSemiring

variable {R : Type*} [CommSemiring R] (I : Ideal R) {J : Ideal R} {x y : R}

/-- The `I`-adic order `ord_I(x) = sup {n : x ∈ I ^ n}` of `x`, with value `∞` when `x` lies in
every power of `I`. -/
noncomputable def adicOrder (x : R) : ℕ∞ :=
  ⨆ (n : ℕ) (_ : x ∈ I ^ n), (n : ℕ∞)

/-- The defining supremum of `Ideal.adicOrder`. -/
theorem adicOrder_def (x : R) : I.adicOrder x = ⨆ (n : ℕ) (_ : x ∈ I ^ n), (n : ℕ∞) :=
  (rfl)

/-- The `I`-adic order of `x` is at least `n` exactly when `x ∈ I ^ n`. -/
@[simp]
theorem natCast_le_adicOrder_iff (n : ℕ) : (n : ℕ∞) ≤ I.adicOrder x ↔ x ∈ I ^ n :=
  Antitone.natCast_le_iSup_iff (fun _ _ h hx ↦ pow_le_pow_right h hx) (by simp)

/-- The `I`-adic order of `x` is positive exactly when `x ∈ I`. -/
@[simp]
theorem one_le_adicOrder_iff : 1 ≤ I.adicOrder x ↔ x ∈ I := by
  simpa using natCast_le_adicOrder_iff I (x := x) 1

/-- The numeral form of `Ideal.natCast_le_adicOrder_iff`: `n ≤ ord_I(x)` exactly when
`x ∈ I ^ n`. -/
@[simp]
theorem ofNat_le_adicOrder_iff (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : ℕ∞) ≤ I.adicOrder x ↔ x ∈ I ^ (ofNat(n) : ℕ) :=
  natCast_le_adicOrder_iff I n

/-- The `I`-adic order of `x` vanishes exactly when `x ∉ I`. -/
@[simp]
theorem adicOrder_eq_zero_iff : I.adicOrder x = 0 ↔ x ∉ I := by
  rw [← one_le_adicOrder_iff, Order.one_le_iff_ne_zero, not_not]

/-- The `I`-adic order of `x` is infinite exactly when `x` lies in every power of `I`. -/
theorem adicOrder_eq_top_iff : I.adicOrder x = ⊤ ↔ ∀ n : ℕ, x ∈ I ^ n := by
  simp only [← natCast_le_adicOrder_iff]
  exact ⟨fun h n ↦ h ▸ le_top, fun h ↦ top_unique (ENat.forall_natCast_le_iff_le.mp fun n _ ↦ h n)⟩

/-- The `I`-adic order of `x` equals `n` exactly when `x ∈ I ^ n` and `x ∉ I ^ (n + 1)`. -/
theorem adicOrder_eq_natCast_iff (n : ℕ) :
    I.adicOrder x = n ↔ x ∈ I ^ n ∧ x ∉ I ^ (n + 1) := by
  rw [← natCast_le_adicOrder_iff, ← natCast_le_adicOrder_iff, not_le, Nat.cast_add,
    Nat.cast_one, ENat.lt_add_one_iff (ENat.natCast_ne_top n), le_antisymm_iff, and_comm]

/-- Zero has infinite order with respect to every ideal. -/
@[simp]
theorem adicOrder_zero : I.adicOrder 0 = ⊤ :=
  (adicOrder_eq_top_iff I).mpr fun _ ↦ zero_mem _

/-- Every element has infinite order with respect to the unit ideal. -/
@[simp]
theorem adicOrder_top (x : R) : (⊤ : Ideal R).adicOrder x = ⊤ :=
  (adicOrder_eq_top_iff _).mpr fun n ↦ by simp [top_pow]

/-- The element `1` has order zero with respect to every proper ideal. -/
@[simp]
theorem adicOrder_one (hI : I ≠ ⊤) : I.adicOrder 1 = 0 :=
  (adicOrder_eq_zero_iff I).mpr fun h ↦ hI ((eq_top_iff_one I).mpr h)

/-- The `I`-adic order is monotone in the ideal. -/
@[gcongr]
theorem adicOrder_mono (h : I ≤ J) (x : R) : I.adicOrder x ≤ J.adicOrder x :=
  ENat.forall_natCast_le_iff_le.mp fun n hn ↦
    (natCast_le_adicOrder_iff J n).mpr (pow_right_mono h n ((natCast_le_adicOrder_iff I n).mp hn))

/-- The `I`-adic order is superadditive: `ord_I(x) + ord_I(y) ≤ ord_I(x * y)`. Equality fails in
general: for `I = (x²)` in `k[x]`, `ord_I(x) = 0` while `ord_I(x * x) = 1`. -/
theorem adicOrder_add_le_adicOrder_mul (x y : R) :
    I.adicOrder x + I.adicOrder y ≤ I.adicOrder (x * y) := by
  cases hx : I.adicOrder x with
  | top =>
    rw [top_add, top_le_iff, adicOrder_eq_top_iff]
    exact fun n ↦ mul_mem_right y _ ((adicOrder_eq_top_iff I).mp hx n)
  | coe r =>
    cases hy : I.adicOrder y with
    | top =>
      rw [add_top, top_le_iff, adicOrder_eq_top_iff]
      exact fun n ↦ mul_mem_left _ x ((adicOrder_eq_top_iff I).mp hy n)
    | coe s =>
      rw [← Nat.cast_add, natCast_le_adicOrder_iff, pow_add]
      exact mul_mem_mul ((natCast_le_adicOrder_iff I r).mp hx.ge)
        ((natCast_le_adicOrder_iff I s).mp hy.ge)

/-- The order of a power is at least the multiple of the order: `n • ord_I(x) ≤ ord_I(x ^ n)`. -/
theorem nsmul_adicOrder_le_adicOrder_pow (x : R) (n : ℕ) :
    n • I.adicOrder x ≤ I.adicOrder (x ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, pow_succ]
    exact (add_le_add_left ih _).trans (adicOrder_add_le_adicOrder_mul I _ _)

/-- The order of `aⁿ` with respect to `(a)` is `n`, for a regular nonunit `a`. -/
@[simp]
theorem adicOrder_span_singleton_pow_self {a : R} (ha : IsRegular a) (hau : ¬ IsUnit a) (n : ℕ) :
    (span {a}).adicOrder (a ^ n) = n := by
  rw [adicOrder_eq_natCast_iff, span_singleton_pow, span_singleton_pow, mem_span_singleton,
    mem_span_singleton]
  refine ⟨dvd_rfl, fun ⟨b, hb⟩ ↦ hau (.of_mul_eq_one b ((ha.pow n).left ?_))⟩
  simp only [mul_one, ← mul_assoc, ← pow_succ, ← hb]

/-- The order of `a` with respect to `(a)` is `1`, for a regular nonunit `a`. -/
@[simp]
theorem adicOrder_span_singleton_self {a : R} (ha : IsRegular a) (hau : ¬ IsUnit a) :
    (span {a}).adicOrder a = 1 := by
  simpa using adicOrder_span_singleton_pow_self ha hau 1

/-- The order of a sum is at least the smaller of the two orders. -/
theorem min_adicOrder_le_adicOrder_add (x y : R) :
    min (I.adicOrder x) (I.adicOrder y) ≤ I.adicOrder (x + y) :=
  ENat.forall_natCast_le_iff_le.mp fun n hn ↦ by
    rw [le_min_iff, natCast_le_adicOrder_iff, natCast_le_adicOrder_iff] at hn
    exact (natCast_le_adicOrder_iff I n).mpr (add_mem hn.1 hn.2)

/-- The order does not decrease along a ring homomorphism: `ord_I(x) ≤ ord_{IS}(f x)`. -/
theorem adicOrder_le_adicOrder_map {S : Type*} [CommSemiring S] (f : R →+* S) (x : R) :
    I.adicOrder x ≤ (I.map f).adicOrder (f x) :=
  ENat.forall_natCast_le_iff_le.mp fun n hn ↦ by
    rw [natCast_le_adicOrder_iff, ← Ideal.map_pow]
    exact mem_map_of_mem f ((natCast_le_adicOrder_iff I n).mp hn)

end CommSemiring

/-- The order of `-x` is the order of `x`. -/
@[simp]
theorem adicOrder_neg {R : Type*} [CommRing R] (I : Ideal R) (x : R) :
    I.adicOrder (-x) = I.adicOrder x :=
  ENat.eq_of_forall_natCast_le_iff fun n ↦ by simp [neg_mem_iff]

end Ideal
