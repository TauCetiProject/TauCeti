/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import TauCeti.RingTheory.PowerSeries.CoeffProd
import TauCeti.Topology.Algebra.InfiniteSum.Sigma

/-!
# Infinite sums, products, and the `(X)`-adic topology on power series

If all but finitely many factors agree with `1` to each prescribed degree, their product
converges coefficientwise. Each coefficient is computed from any finite cutoff containing all
factors that can affect it. Over a discrete commutative ring, the coefficientwise topology on
`R⟦X⟧` coincides with the `(X)`-adic topology.

## Main results

* `PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one`: convergence and finite-cutoff
  coefficients for products whose factors approach `1` modulo increasing powers of `X`.
* `PowerSeries.WithPiTopology.isAdic_span_X`: over a discrete commutative ring, the
  coefficientwise topology on `R⟦X⟧` is `(X)`-adic.
* `TauCeti.hasSum_couplings_sq`: the square of a lacunary power series, regrouped by index gap.
-/

public section

open Finset

namespace PowerSeries.WithPiTopology

open scoped PowerSeries.WithPiTopology Topology

variable {R ι : Type*} [CommRing R] [TopologicalSpace R]

/-- **Infinite products through finite cutoffs.** If, for each `n`, every factor `g i` with
`i ∉ F n` is congruent to `1` modulo `X ^ (n + 1)`, then the product of all the `g i` converges
in the coefficientwise topology, and its `n`-th coefficient is that of `∏ i ∈ F n, g i`. -/
theorem hasProd_of_X_pow_dvd_sub_one {g : ι → R⟦X⟧} (F : ℕ → Finset ι)
    (hF : ∀ n i, i ∉ F n → X ^ (n + 1) ∣ g i - 1) :
    HasProd g (mk fun n ↦ coeff n (∏ i ∈ F n, g i)) := by
  classical
  rw [HasProd, tendsto_iff_coeff_tendsto]
  refine fun n ↦ tendsto_atTop_of_eventually_const (i₀ := F n) fun s hs ↦ ?_
  rw [coeff_mk]
  exact coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one hs fun i hi ↦ hF n i (mem_sdiff.1 hi).2

/-- **The coefficientwise topology over a discrete ring is `(X)`-adic.** -/
theorem isAdic_span_X [DiscreteTopology R] :
    IsAdic (Ideal.span {(X : R⟦X⟧)}) := by
  rw [isAdic_iff]
  refine ⟨fun n ↦ ?_, fun s hs ↦ ?_⟩
  · have hset : ((Ideal.span {(X : R⟦X⟧)} ^ n : Ideal R⟦X⟧) : Set R⟦X⟧) =
        ⋂ d ∈ Finset.range n, (coeff (R := R) d) ⁻¹' {0} := by
      ext f
      simp only [SetLike.mem_coe, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
        X_pow_dvd_iff, Set.mem_iInter, Finset.mem_range, Set.mem_preimage, Set.mem_singleton_iff]
    rw [hset]
    exact isOpen_biInter_finset fun d _ ↦
      (isOpen_discrete _).preimage (continuous_coeff R d)
  · let f : ℕ → Set R⟦X⟧ := fun n ↦ ((Ideal.span {(X : R⟦X⟧)} ^ n : Ideal R⟦X⟧) : Set R⟦X⟧)
    have hf_anti : Antitone f := fun _ _ h ↦ Ideal.pow_le_pow_right h
    have hle : (⨅ n, Filter.principal (f n)) ≤ 𝓝 (0 : R⟦X⟧) := by
      rw [← Filter.tendsto_id', tendsto_iff_coeff_tendsto]
      intro d
      rw [map_zero, nhds_discrete, Filter.tendsto_pure]
      refine Filter.mem_iInf_of_mem (d + 1) (Filter.mem_principal.mpr fun g hg ↦ ?_)
      rw [SetLike.mem_coe, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
        X_pow_dvd_iff] at hg
      exact hg d (Nat.lt_succ_self d)
    have hdir : Directed (· ≥ ·) (fun n ↦ Filter.principal (f n)) := fun i j ↦
      ⟨max i j, Filter.principal_mono.mpr (hf_anti (le_max_left _ _)),
        Filter.principal_mono.mpr (hf_anti (le_max_right _ _))⟩
    simpa only [Filter.mem_principal] using (Filter.mem_iInf_of_directed hdir s).mp (hle hs)

end PowerSeries.WithPiTopology

namespace TauCeti

open Filter PowerSeries
open scoped PowerSeries.WithPiTopology Topology

/-- Squaring `Y = ∑ⱼ X^(p^j)` gives monomials of degree `(p^e + 1) * p^j`, with multiplicity
one for gap `e = 0` and two for positive gaps. This is a coefficientwise sum, and the identity
holds without assumptions about the characteristic of the coefficient semiring. The
coefficient multiplicities generalize `New.coeff_primePowerSeries_univ_sq` in
`grh/src/Lib/General/Algebra/SeriesCongruences.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207). -/
theorem hasSum_couplings_sq {R : Type*} [Semiring R] [TopologicalSpace R]
    [IsTopologicalSemiring R] {p : ℕ} (hp : 1 < p) {Y : R⟦X⟧}
    (hY : HasSum (fun j : ℕ ↦ (X : R⟦X⟧) ^ p ^ j) Y) :
    HasSum (fun (ej : ℕ × ℕ) ↦ (if ej.1 = 0 then 1 else 2 : R⟦X⟧) *
      X ^ ((p ^ ej.1 + 1) * p ^ ej.2)) (Y ^ 2) := by
  rw [pow_two]
  let f (ij : ℕ × ℕ) : R⟦X⟧ := X ^ (p ^ ij.1 + p ^ ij.2)
  have hprod : HasSum f (Y * Y) := by
    rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
    intro n
    let square (k : ℕ) := range k ×ˢ range k
    have hpartial := (hY.tendsto_sum_nat.mul hY.tendsto_sum_nat).comp
      (tendsto_card_atTop_atTop (α := ℕ × ℕ))
    have hcoeff := ((PowerSeries.WithPiTopology.continuous_coeff R n).tendsto _).comp hpartial
    rw [HasSum, SummationFilter.unconditional_filter]
    refine hcoeff.congr' ?_
    filter_upwards [eventually_ge_atTop (square n),
      tendsto_card_atTop_atTop.eventually (eventually_ge_atTop n)] with s hs hcard
    simp only [Function.comp_apply, sum_mul_sum, ← pow_add]
    rw [← sum_product (f := f), map_sum]
    -- In degree `n`, both finite sums have stabilized on the square of side `n`.
    have hzero (ij : ℕ × ℕ) (hij : ij ∉ square n) : coeff n (f ij) = 0 := by
      have h₁ : ij.1 < p ^ ij.1 := Nat.lt_pow_self hp
      have h₂ : ij.2 < p ^ ij.2 := Nat.lt_pow_self hp
      simp only [square, mem_product, mem_range] at hij
      have hne : n ≠ p ^ ij.1 + p ^ ij.2 := by omega
      simp only [f, coeff_X_pow, ite_eq_right hne]
    have hsub : square n ⊆ square s.card := product_subset_product
      (range_mono hcard) (range_mono hcard)
    exact sum_congr_of_eq_on_inter
      (fun ij _ hij ↦ hzero ij (fun hmem ↦ hij (hs hmem)))
      (fun ij _ hij ↦ hzero ij (fun hmem ↦ hij (hsub hmem))) (fun _ _ _ ↦ rfl)
  refine hprod.sum_fiberwise_nat_pair_gap.congr_fun ?_
  intro ⟨e, j⟩
  have hdeg : (p ^ e + 1) * p ^ j = p ^ j + p ^ (j + e) := by
    rw [add_mul, one_mul, pow_add, mul_comm (p ^ e), add_comm]
  by_cases he : e = 0
  · simp [f, he, two_mul]
  · simp [f, he, hdeg, add_comm (p ^ (j + e)), two_mul]

end TauCeti
