/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Topology.Order.OrderClosed
public import TauCeti.RingTheory.PowerSeries.Radius

/-!
# Products of power series with nonnegative coefficients

Over an ordered semiring, multiplying power series with nonnegative coefficients by further such
series with constant coefficient at least `1` does not decrease any coefficient. So every
coefficient of a factor, or of a finite partial product, is at most the corresponding coefficient
of the whole product, finite or infinite. Over `ℝ` it follows that no factor has a smaller radius of
convergence than the product.

Euler products are the main example: a local factor whose expansion has nonnegative coefficients
converges wherever the global series does. Nonnegativity is essential. In
`(1 - X)⁻¹ * (1 - X) = 1` the first factor has radius `1`, while the product has infinite radius.

Infinite products are taken in the coefficientwise topology `PowerSeries.WithPiTopology`. The
hypothesis `HasProd f F` holds for `F = ∏' i, f i` as soon as the orders of the `f i - 1` tend to
infinity, by `PowerSeries.WithPiTopology.multipliable_of_tendsto_order_sub_one`.

## Main results

* `PowerSeries.coeff_mul_nonneg`, `PowerSeries.coeff_prod_nonneg`: products have nonnegative
  coefficients.
* `PowerSeries.coeff_prod_le_coeff_prod_of_subset`: comparison of two finite products.
* `PowerSeries.WithPiTopology.coeff_prod_le_coeff_of_hasProd` and
  `PowerSeries.WithPiTopology.coeff_le_coeff_of_hasProd`: comparison of a partial product, or of
  one factor, with an infinite product.
* `PowerSeries.WithPiTopology.radius_le_radius_of_hasProd`: comparison of radii of convergence.

## References

* P. Deligne, *La conjecture de Weil. I*, Publications Mathématiques de l'IHÉS 43 (1974),
  Lemme (3.5), p. 284.
-/

public section

open Finset

namespace PowerSeries

section Semiring

variable {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R] {f g : R⟦X⟧}

/-- The product of two power series with nonnegative coefficients has nonnegative coefficients. -/
theorem coeff_mul_nonneg (hf : ∀ n, 0 ≤ coeff n f) (hg : ∀ n, 0 ≤ coeff n g) (n : ℕ) :
    0 ≤ coeff n (f * g) := by
  rw [coeff_mul]
  exact sum_nonneg fun p _ ↦ mul_nonneg (hf p.1) (hg p.2)

/-- Multiplying a power series with nonnegative coefficients on the right by one with nonnegative
coefficients and constant coefficient at least `1` does not decrease any coefficient. -/
theorem coeff_le_coeff_mul (hf : ∀ n, 0 ≤ coeff n f) (hg : ∀ n, 0 ≤ coeff n g)
    (hg0 : 1 ≤ constantCoeff g) (n : ℕ) : coeff n f ≤ coeff n (f * g) := by
  rw [coeff_mul]
  refine (le_mul_of_one_le_right (hf n) hg0).trans ?_
  simpa using single_le_sum (f := fun p : ℕ × ℕ ↦ coeff p.1 f * coeff p.2 g)
    (fun p _ ↦ mul_nonneg (hf p.1) (hg p.2)) (mem_antidiagonal (a := (n, 0)).mpr (add_zero n))

end Semiring

section CommSemiring

variable {R ι : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R] {f : ι → R⟦X⟧}

/-- A finite product of power series with nonnegative coefficients has nonnegative
coefficients. -/
theorem coeff_prod_nonneg {s : Finset ι} (hf : ∀ i ∈ s, ∀ n, 0 ≤ coeff n (f i)) (n : ℕ) :
    0 ≤ coeff n (∏ i ∈ s, f i) := by
  refine prod_induction f (fun g ↦ ∀ n, 0 ≤ coeff n g) (fun _ _ ↦ coeff_mul_nonneg)
    (fun n ↦ ?_) hf n
  rw [coeff_one]
  split_ifs <;> simp

/-- Enlarging a finite product of power series with nonnegative coefficients by factors with
constant coefficient at least `1` does not decrease any coefficient. -/
theorem coeff_prod_le_coeff_prod_of_subset {s t : Finset ι} (hst : s ⊆ t)
    (hf : ∀ i ∈ t, ∀ n, 0 ≤ coeff n (f i)) (hf0 : ∀ i ∈ t, i ∉ s → 1 ≤ constantCoeff (f i))
    (n : ℕ) : coeff n (∏ i ∈ s, f i) ≤ coeff n (∏ i ∈ t, f i) := by
  classical
  rw [← prod_sdiff hst, mul_comm]
  refine coeff_le_coeff_mul (coeff_prod_nonneg fun i hi ↦ hf i (hst hi))
    (coeff_prod_nonneg fun i hi ↦ hf i (mem_sdiff.mp hi).1) ?_ n
  rw [map_prod]
  exact one_le_prod₀ fun i hi ↦ hf0 i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2

namespace WithPiTopology

open scoped PowerSeries.WithPiTopology

variable [TopologicalSpace R] [ClosedIciTopology R] {F : R⟦X⟧}

/-- An infinite product of power series with nonnegative coefficients has nonnegative
coefficients. -/
theorem coeff_nonneg_of_hasProd (h : HasProd f F) (hf : ∀ i n, 0 ≤ coeff n (f i)) (n : ℕ) :
    0 ≤ coeff n F :=
  ge_of_tendsto' ((tendsto_iff_coeff_tendsto R _ _ _).mp h n) fun _ ↦
    coeff_prod_nonneg (fun i _ ↦ hf i) n

/-- Let all `f i` have nonnegative coefficients, and let those with `i ∉ s` have constant
coefficient at least `1`. Then each coefficient of the partial product over `s` is at most that of
the infinite product. -/
theorem coeff_prod_le_coeff_of_hasProd (h : HasProd f F) (hf : ∀ i n, 0 ≤ coeff n (f i))
    {s : Finset ι} (hf0 : ∀ i ∉ s, 1 ≤ constantCoeff (f i)) (n : ℕ) :
    coeff n (∏ i ∈ s, f i) ≤ coeff n F :=
  ge_of_tendsto ((tendsto_iff_coeff_tendsto R _ _ _).mp h n) <|
    (Filter.eventually_ge_atTop s).mono fun _ hst ↦
      coeff_prod_le_coeff_prod_of_subset hst (fun i _ ↦ hf i) (fun i _ ↦ hf0 i) n

/-- **Coefficients of a factor of a positive product.** Let all `f i` have nonnegative
coefficients, and let the factors other than `f i` have constant coefficient at least `1`. Then
each coefficient of `f i` is at most that of the infinite product. -/
theorem coeff_le_coeff_of_hasProd (h : HasProd f F) (hf : ∀ i n, 0 ≤ coeff n (f i)) {i : ι}
    (hf0 : ∀ j ≠ i, 1 ≤ constantCoeff (f j)) (n : ℕ) : coeff n (f i) ≤ coeff n F := by
  simpa using coeff_prod_le_coeff_of_hasProd h hf (s := {i}) (by simpa using hf0) n

end WithPiTopology

end CommSemiring

open scoped PowerSeries.WithPiTopology in
/-- **Radius of a factor of a positive product.** Let the real power series `f i` have nonnegative
coefficients, and let the factors other than `f i` have constant coefficient at least `1`. Then the
radius of convergence of `f i` is at least that of the infinite product. -/
theorem WithPiTopology.radius_le_radius_of_hasProd {ι : Type*} {f : ι → ℝ⟦X⟧} {F : ℝ⟦X⟧}
    (h : HasProd f F) (hf : ∀ i n, 0 ≤ coeff n (f i)) {i : ι}
    (hf0 : ∀ j ≠ i, 1 ≤ constantCoeff (f j)) : F.radius ≤ (f i).radius :=
  radius_le_radius_of_norm_coeff_le fun n ↦ by
    rw [Real.norm_of_nonneg (hf i n), Real.norm_of_nonneg (coeff_nonneg_of_hasProd h hf n)]
    exact coeff_le_coeff_of_hasProd h hf hf0 n

end PowerSeries
