/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Convergence of sums and products of power series in terms of orders

Give `R⟦X⟧` the coefficientwise topology of a ring `R` with the discrete topology. A family of
power series is summable if and only if its orders tend to `⊤`, and, over a commutative ring, a
family `1 + f i` of units is multipliable if and only if the orders of the `f i` tend to `⊤`.

Summability and multipliability do not depend on an order of the index type, so the criteria are
stated for an arbitrary index type along the filter `Filter.cofinite`. For sequences this is the
usual limit along `Filter.atTop`.

The sufficiency of both conditions holds for every topology on the coefficients, and for products
also without the assumption on units. For a linearly ordered index type with finite initial
segments and the limit along `Filter.atTop` it is Mathlib's
`PowerSeries.WithPiTopology.summable_of_tendsto_order_atTop_nhds_top` and
`PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top`. The necessity
uses that the coefficients are discrete and form a ring and, for products, that the factors are
units: if one factor is `0`, the family is multipliable whatever the others are.

## Main results

* `PowerSeries.tendsto_order_nhds_top_iff`: the orders of a family of power series tend to `⊤`
  along a filter if and only if every coefficient is eventually zero.
* `PowerSeries.WithPiTopology.summable_of_tendsto_order_cofinite_nhds_top`,
  `PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_cofinite_nhds_top`: if the
  orders of the `f i` tend to `⊤`, then the family `f i` is summable and the family `1 + f i` is
  multipliable, for every topology on the coefficients.
* `PowerSeries.WithPiTopology.summable_prod_of_tendsto_order_cofinite_nhds_top`: under the same
  hypothesis, the products of the `f i` over all finite sets of indices form a summable family.
* `PowerSeries.summable_iff_tendsto_order_cofinite`, `PowerSeries.summable_iff_tendsto_order`: a
  family, respectively a sequence, of power series is summable if and only if its orders tend
  to `⊤`.
* `PowerSeries.multipliable_one_add_iff_tendsto_order_cofinite`: if every `1 + f i` is a unit, the
  family `1 + f i` is multipliable if and only if the orders of the `f i` tend to `⊤`.
* `PowerSeries.multipliable_one_add_iff_tendsto_order`: the same for a sequence of power series
  with zero constant coefficients.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  Propositions 1.1.8 and 1.1.9, which concern the convergence of the partial sums and partial
  products of a sequence.
* B. Sambale, *An invitation to formal power series*, arXiv:2205.00879, Lemma 2.10 and the
  paragraph before it.
* The two criteria for sequences are formalized, for partial sums and partial products, in
  the project AxiomMath/EnumerativeCombinatorics by Colin Defant
  (https://github.com/AxiomMath/EnumerativeCombinatorics, Apache-2.0, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa), file `EnumerativeCombinatorics/PowerSeries/Basic.lean`,
  as `EnumerativeCombinatorics.exists_tendsto_partialSum_iff` and
  `EnumerativeCombinatorics.exists_tendsto_partialProd_one_add_iff`. The passage from
  vanishing coefficients to orders in `PowerSeries.tendsto_order_nhds_top_iff` is adapted from the
  first of these, and the necessity for products follows the idea of the second: compare two
  finite products that differ by one factor.
* The proof of `PowerSeries.WithPiTopology.summable_prod_of_tendsto_order_cofinite_nhds_top` is
  adapted from Mathlib's
  `PowerSeries.WithPiTopology.summable_prod_of_tendsto_order_atTop_nhds_top`.
-/

public section

open Filter Finset
open scoped PowerSeries.WithPiTopology Topology

namespace PowerSeries

variable {R ι : Type*}

/-- The orders of a family of power series tend to `⊤` along a filter if and only if, for every
`n`, the `n`-th coefficient is eventually zero. -/
theorem tendsto_order_nhds_top_iff [Semiring R] {f : ι → R⟦X⟧} {l : Filter ι} :
    Tendsto (fun i ↦ (f i).order) l (𝓝 ⊤) ↔ ∀ n, ∀ᶠ i in l, coeff n (f i) = 0 := by
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  refine ⟨fun h n ↦ (h n).mono fun i ↦ coeff_of_lt_order n, fun h n ↦ ?_⟩
  have hn : ∀ᶠ i in l, ∀ m ∈ range (n + 1), coeff m (f i) = 0 :=
    (eventually_all_finset _).2 fun m _ ↦ h m
  filter_upwards [hn] with i hi
  exact (Nat.cast_lt.2 n.lt_succ_self).trans_le
    (nat_le_order_iff.2 fun m hm ↦ hi m (mem_range.2 hm))

/-- A family of power series whose orders tend to `⊤` along the cofinite filter is summable
coefficientwise, for every topology on the coefficients. -/
theorem WithPiTopology.summable_of_tendsto_order_cofinite_nhds_top [Semiring R]
    [TopologicalSpace R] {f : ι → R⟦X⟧} (h : Tendsto (fun i ↦ (f i).order) cofinite (𝓝 ⊤)) :
    Summable f :=
  (WithPiTopology.summable_iff_summable_coeff R).2 fun n ↦
    summable_of_hasFiniteSupport (eventually_cofinite.1 (tendsto_order_nhds_top_iff.1 h n))

/-- **Convergence of sums of power series.** Over a ring with the discrete topology, a family of
power series is summable coefficientwise if and only if its orders tend to `⊤` along the cofinite
filter. -/
theorem summable_iff_tendsto_order_cofinite [Ring R] [TopologicalSpace R] [DiscreteTopology R]
    {f : ι → R⟦X⟧} : Summable f ↔ Tendsto (fun i ↦ (f i).order) cofinite (𝓝 ⊤) := by
  refine ⟨fun h ↦ tendsto_order_nhds_top_iff.2 fun n ↦ ?_,
    WithPiTopology.summable_of_tendsto_order_cofinite_nhds_top⟩
  exact eventually_cofinite.2 <| Summable.hasFiniteSupport_of_discreteTopology _ <|
    (WithPiTopology.summable_iff_summable_coeff R).1 h n

/-- **Convergence of series of power series** (Stanley, Proposition 1.1.8). Over a ring with the
discrete topology, a sequence of power series is summable coefficientwise if and only if its
orders tend to `⊤`. -/
theorem summable_iff_tendsto_order [Ring R] [TopologicalSpace R] [DiscreteTopology R]
    (F : ℕ → R⟦X⟧) : Summable F ↔ Tendsto (fun j ↦ (F j).order) atTop (𝓝 ⊤) := by
  rw [summable_iff_tendsto_order_cofinite, Nat.cofinite_eq_atTop]

section CommSemiring

variable [CommSemiring R] [TopologicalSpace R] {f : ι → R⟦X⟧}

/-- If the orders of the power series `f i` tend to `⊤` along the cofinite filter, then the family
of the products `∏ i ∈ s, f i`, indexed by the finite sets `s`, is summable coefficientwise, for
every topology on the coefficients. -/
theorem WithPiTopology.summable_prod_of_tendsto_order_cofinite_nhds_top
    (h : Tendsto (fun i ↦ (f i).order) cofinite (𝓝 ⊤)) : Summable (∏ i ∈ ·, f i) := by
  refine (WithPiTopology.summable_iff_summable_coeff R).2 fun n ↦ summable_of_hasFiniteSupport ?_
  have hfin := eventually_cofinite.1 (ENat.tendsto_nhds_top_iff_natCast_lt.1 h n)
  -- If the `n`-th coefficient of a finite product is nonzero, every factor has order at most `n`.
  refine hfin.toFinset.powerset.finite_toSet.subset fun s hs ↦
    mem_coe.2 <| mem_powerset.2 fun i hi ↦ hfin.mem_toFinset.2 fun hlt ↦ hs ?_
  have hle : (f i).order ≤ ∑ j ∈ s, (f j).order :=
    single_le_sum (f := fun j ↦ (f j).order) (fun _ _ ↦ zero_le) hi
  exact coeff_of_lt_order n (hlt.trans_le (hle.trans (le_order_prod f s)))

/-- If the orders of the power series `f i` tend to `⊤` along the cofinite filter, then the family
`1 + f i` is multipliable coefficientwise, for every topology on the coefficients. -/
theorem WithPiTopology.multipliable_one_add_of_tendsto_order_cofinite_nhds_top
    (h : Tendsto (fun i ↦ (f i).order) cofinite (𝓝 ⊤)) : Multipliable (fun i ↦ 1 + f i) :=
  multipliable_one_add_of_summable_prod <|
    WithPiTopology.summable_prod_of_tendsto_order_cofinite_nhds_top h

end CommSemiring

section CommRing

variable [CommRing R] [TopologicalSpace R] [DiscreteTopology R]

/-- **Convergence of products of power series.** Over a commutative ring with the discrete
topology, a family `1 + f i` of invertible power series is multipliable coefficientwise if and
only if the orders of the `f i` tend to `⊤` along the cofinite filter. -/
theorem multipliable_one_add_iff_tendsto_order_cofinite {f : ι → R⟦X⟧}
    (hf : ∀ i, IsUnit (1 + f i)) :
    Multipliable (fun i ↦ 1 + f i) ↔ Tendsto (fun i ↦ (f i).order) cofinite (𝓝 ⊤) := by
  classical
  refine ⟨fun ⟨P, hP⟩ ↦ ?_, WithPiTopology.multipliable_one_add_of_tendsto_order_cofinite_nhds_top⟩
  rw [HasProd, WithPiTopology.tendsto_iff_coeff_tendsto] at hP
  simp only [SummationFilter.unconditional_filter, nhds_discrete, tendsto_pure] at hP
  refine tendsto_order_nhds_top_iff.2 fun n ↦ ?_
  -- Beyond some finite set `s`, the finite products no longer change in degrees at most `n`.
  obtain ⟨s, hs⟩ := eventually_atTop.1 <|
    (eventually_all_finset (range (n + 1))).2 fun m _ ↦ hP m
  filter_upwards [s.eventually_cofinite_notMem] with j hjs
  -- Adding `j` to `s` changes the product by `f j` times the unit `∏ i ∈ s, (1 + f i)`.
  have hdvd : X ^ (n + 1) ∣ f j * ∏ i ∈ s, (1 + f i) := by
    refine X_pow_dvd_iff.2 fun m hm ↦ ?_
    have hm := mem_range.2 hm
    have hins := (hs (insert j s) (subset_insert j s) m hm).trans (hs s le_rfl m hm).symm
    rwa [prod_insert hjs, add_mul, one_mul, map_add, add_eq_left] at hins
  have hunit : IsUnit (∏ i ∈ s, (1 + f i)) := IsUnit.prod_iff.2 fun i _ ↦ hf i
  exact X_pow_dvd_iff.1 (hunit.dvd_mul_right.1 hdvd) n n.lt_succ_self

/-- **Convergence of infinite products of power series** (Stanley, Proposition 1.1.9). Over a
commutative ring with the discrete topology, if every `G j` has constant coefficient `0`, then the
sequence `1 + G j` is multipliable coefficientwise if and only if the orders of the `G j` tend
to `⊤`. -/
theorem multipliable_one_add_iff_tendsto_order (G : ℕ → R⟦X⟧) (hG : ∀ j, constantCoeff (G j) = 0) :
    Multipliable (fun j ↦ 1 + G j) ↔ Tendsto (fun j ↦ (G j).order) atTop (𝓝 ⊤) := by
  have hunit (j : ℕ) : IsUnit (1 + G j) := isUnit_iff_constantCoeff.2 (by simp [hG j])
  rw [multipliable_one_add_iff_tendsto_order_cofinite hunit, Nat.cofinite_eq_atTop]

end CommRing

end PowerSeries
