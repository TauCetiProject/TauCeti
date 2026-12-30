/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import TauCeti.RingTheory.PowerSeries.Radius
import TauCeti.RingTheory.PowerSeries.CoeffProd

/-!
# Infinite products and substitution of power series with nonnegative coefficients

Let `F = ∏ i, f i` be an infinite product of power series with nonnegative coefficients over an
ordered commutative semiring. If the other factors have constant coefficient at least `1`, every
coefficient of a factor, or of a finite partial product, is at most the corresponding coefficient
of `F`. When the norm of the coefficient ring is monotone on nonnegative elements, as for `ℤ`, `ℚ`
and `ℝ`, it follows that no factor has a smaller radius of convergence than the product. The
comparisons of finite products are in `TauCeti.RingTheory.PowerSeries.CoeffProd`.

Euler products are the main example: a local factor whose expansion has nonnegative coefficients
converges throughout the open disc of convergence of the global series. Nonnegativity is essential.
In `(1 - X)⁻¹ * (1 - X) = 1` the first factor has radius `1`, while the product has infinite radius.

Infinite products are taken in the coefficientwise topology `PowerSeries.WithPiTopology`, along any
summation filter `L` for which every finite set of factors is eventually included. For the default
filter, the hypothesis `HasProd f F` holds for `F = ∏' i, f i` as soon as `f i = 1 + g i` with the
orders of the `g i` tending to infinity, by
`PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_cofinite_nhds_top`.

## Main results

* `HasProd.coeff_nonneg`: an infinite product has nonnegative coefficients.
* `HasProd.coeff_prod_le_coeff` and `HasProd.coeff_le_coeff`: comparison of a partial product, or
  of one factor, with an infinite product.
* `HasProd.radius_le_radius`: comparison of radii of convergence.
* `HasProd.radius_ofScalars_le_radius_ofScalars`: the same comparison for the complex series with
  the coefficients of real power series.
* `PowerSeries.coeff_subst_nonneg`: substituting a series with nonnegative coefficients into another
  gives nonnegative coefficients.

## References

* P. Deligne, *La conjecture de Weil. I*, Publications Mathématiques de l'IHÉS 43 (1974),
  Lemme (3.5), p. 284.
-/

public section

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace HasProd

variable {R ι : Type*} {L : SummationFilter ι} [L.NeBot]

section CommSemiring

variable [CommSemiring R] [PartialOrder R] [IsOrderedRing R] [TopologicalSpace R]
  [ClosedIciTopology R] {f : ι → R⟦X⟧} {F : R⟦X⟧}

/-- An infinite product of power series with nonnegative coefficients has nonnegative
coefficients. -/
theorem coeff_nonneg (h : HasProd f F L) (hf : ∀ i n, 0 ≤ coeff n (f i)) (n : ℕ) :
    0 ≤ coeff n F :=
  ge_of_tendsto' ((WithPiTopology.tendsto_iff_coeff_tendsto R _ _ _).mp h n) fun _ ↦
    coeff_prod_nonneg (fun i _ ↦ hf i) n

/-- Let all `f i` have nonnegative coefficients, and let those with `i ∉ s` have constant
coefficient at least `1`. Then each coefficient of the partial product over `s` is at most that of
the infinite product. -/
theorem coeff_prod_le_coeff [L.LeAtTop] (h : HasProd f F L) (hf : ∀ i n, 0 ≤ coeff n (f i))
    {s : Finset ι} (hf0 : ∀ i ∉ s, 1 ≤ constantCoeff (f i)) (n : ℕ) :
    coeff n (∏ i ∈ s, f i) ≤ coeff n F :=
  ge_of_tendsto ((WithPiTopology.tendsto_iff_coeff_tendsto R _ _ _).mp h n) <|
    ((Filter.eventually_ge_atTop s).filter_mono L.le_atTop).mono fun _ hst ↦
      coeff_prod_le_coeff_prod_of_subset hst (fun i _ ↦ hf i) (fun i _ ↦ hf0 i) n

/-- **Coefficients of a factor of a positive product.** Let all `f i` have nonnegative
coefficients, and let the factors other than `f i` have constant coefficient at least `1`. Then
each coefficient of `f i` is at most that of the infinite product. -/
theorem coeff_le_coeff [L.LeAtTop] (h : HasProd f F L) (hf : ∀ i n, 0 ≤ coeff n (f i)) {i : ι}
    (hf0 : ∀ j ≠ i, 1 ≤ constantCoeff (f j)) (n : ℕ) : coeff n (f i) ≤ coeff n F := by
  simpa using h.coeff_prod_le_coeff hf (s := {i}) (by simpa using hf0) n

end CommSemiring

variable [L.LeAtTop]

/-- **Radius of a factor of a positive product.** Let the power series `f i` have nonnegative
coefficients in an ordered ring with a solid norm, such as `ℤ`, `ℚ` or `ℝ`, and let the factors
other than `f i` have constant coefficient at least `1`. Then the radius of convergence of `f i` is
at least that of the infinite product. -/
theorem radius_le_radius [NormedCommRing R] [Lattice R] [IsOrderedRing R] [HasSolidNorm R]
    {f : ι → R⟦X⟧} {F : R⟦X⟧} (h : HasProd f F L) (hf : ∀ i n, 0 ≤ coeff n (f i)) {i : ι}
    (hf0 : ∀ j ≠ i, 1 ≤ constantCoeff (f j)) : F.radius ≤ (f i).radius :=
  radius_le_radius_of_norm_coeff_le fun n ↦ norm_le_norm_of_abs_le_abs <| by
    rw [abs_of_nonneg (hf i n), abs_of_nonneg (h.coeff_nonneg hf n)]
    exact h.coeff_le_coeff hf hf0 n

/-- **Radius of a factor of a positive product, for complex series.** Let the real power series
`f i` have nonnegative coefficients, and let the factors other than `f i` have constant coefficient
at least `1`. Then the radius of convergence of the complex series with the coefficients of `f i` is
at least that of the complex series with the coefficients of the infinite product. -/
theorem radius_ofScalars_le_radius_ofScalars {f : ι → ℝ⟦X⟧} {F : ℝ⟦X⟧} (h : HasProd f F L)
    (hf : ∀ i n, 0 ≤ coeff n (f i)) {i : ι} (hf0 : ∀ j ≠ i, 1 ≤ constantCoeff (f j)) :
    (FormalMultilinearSeries.ofScalars ℂ fun n ↦ ((coeff n F : ℝ) : ℂ)).radius ≤
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ ((coeff n (f i) : ℝ) : ℂ)).radius := by
  rw [← radius_eq_radius_of_norm_eq (f := F) _ fun n ↦ by simp,
    ← radius_eq_radius_of_norm_eq (f := f i) _ fun n ↦ by simp]
  exact h.radius_le_radius hf hf0

end HasProd

namespace PowerSeries

/-- If `f` has nonnegative coefficients, `g` can be substituted into `f`, and the coefficients of
`g` through degree `n` are nonnegative, then the coefficient of degree `n` in `f(g)` is
nonnegative. -/
theorem coeff_subst_nonneg {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Preorder R]
    [Preorder S] [IsOrderedAddMonoid S] [ZeroLEOneClass S] [PosMulMono S]
    [PosSMulMono R S] {f : R⟦X⟧} {g : S⟦X⟧} (hg : HasSubst g) (hf : ∀ k, 0 ≤ coeff k f)
    (n : ℕ) (hg0 : ∀ i ≤ n, 0 ≤ coeff i g) : 0 ≤ coeff n (f.subst g) := by
  rw [coeff_subst' hg]
  exact finsum_nonneg fun k ↦ smul_nonneg (hf k) (coeff_pow_nonneg k n hg0)

end PowerSeries
