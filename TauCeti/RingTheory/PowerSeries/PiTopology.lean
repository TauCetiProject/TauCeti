/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.LinearTopology
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Evaluation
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

* `TauCeti.hasSum_X_pow_mk_of_finite_fibers`: coefficientwise convergence of monomials
  with finite degree fibres, using Mathlib's `PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff`
  and `hasSum_sum_of_ne_finset_zero`. For distinct degrees,
  `TauCeti.hasSum_X_pow_mk_range` gives the range indicator as the coefficient function.

* `PowerSeries.HasEval.X_add_C`: adding a topologically nilpotent constant to `X` gives an
  admissible evaluation point in the coefficientwise topology.
* `PowerSeries.WithPiTopology.continuous_map`: continuous coefficient maps induce continuous
  maps of formal series.
* `PowerSeries.WithPiTopology.continuous_derivative`: the formal derivative is continuous for the
  coefficientwise topology.
* `PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one`: convergence and finite-cutoff
  coefficients for products whose factors approach `1` modulo increasing powers of `X`.
* `PowerSeries.WithPiTopology.isAdic_span_X`: over a discrete commutative ring, the
  coefficientwise topology on `R⟦X⟧` is `(X)`-adic.
* `PowerSeries.WithPiTopology.one_add_tsum_pow_succ_mul_one_sub_of_constantCoeff_eq_zero`: the
  geometric series `1 + ∑_{j ≥ 0} f ^ (j + 1)` inverts `1 - f` when `f` has constant coefficient
  `0`.
* `TauCeti.hasSum_couplings_sq`: the square of a lacunary power series, regrouped by index gap.
-/

public section

open Finset
open scoped PowerSeries.WithPiTopology Topology

namespace TauCeti

open PowerSeries

variable {R ι : Type*} [Semiring R] [TopologicalSpace R] {d : ι → ℕ}

/-- Monomials with finite degree fibres converge coefficientwise to the series whose
coefficient at each degree counts its fibre. -/
theorem hasSum_X_pow_mk_of_finite_fibers (hd : ∀ n, {i | d i = n}.Finite) :
    HasSum (fun i ↦ (X : R⟦X⟧) ^ d i) (mk fun n ↦ ((hd n).toFinset.card : R)) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  simp only [coeff_mk, coeff_X_pow]
  have hzero (i : ι) (hi : i ∉ (hd n).toFinset) : (if n = d i then (1 : R) else 0) = 0 :=
    ite_eq_right fun h ↦ hi (((hd n).mem_toFinset).mpr h.symm)
  have hone (i : ι) (hi : i ∈ (hd n).toFinset) : (if n = d i then (1 : R) else 0) = 1 :=
    ite_eq_left (((hd n).mem_toFinset).mp hi : d i = n).symm
  have hsum : (∑ i ∈ (hd n).toFinset, if n = d i then (1 : R) else 0) =
      ((hd n).toFinset.card : R) := by
    rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_one]
  rw [← hsum]
  exact hasSum_sum_of_ne_finset_zero hzero

/-- Monomials whose degrees have finite fibres form a summable family in the
coefficientwise topology. -/
theorem summable_X_pow_of_finite_fibers (hd : ∀ n, {i | d i = n}.Finite) :
    Summable fun i ↦ (X : R⟦X⟧) ^ d i :=
  (hasSum_X_pow_mk_of_finite_fibers hd).summable

open Classical in
/-- For distinct degrees, the monomial family converges coefficientwise to the series
with coefficient one at those degrees and zero elsewhere. -/
theorem hasSum_X_pow_mk_range (hd : Function.Injective d) :
    HasSum (fun i ↦ (X : R⟦X⟧) ^ d i) (mk fun n ↦ if n ∈ Set.range d then 1 else 0) := by
  have hf (n : ℕ) : {i | d i = n}.Finite :=
    Set.Subsingleton.finite fun a ha b hb ↦ hd (ha.trans hb.symm)
  convert hasSum_X_pow_mk_of_finite_fibers (R := R) hf using 2
  funext n
  by_cases hn : n ∈ Set.range d
  · obtain ⟨i, rfl⟩ := hn
    have hs : (hf (d i)).toFinset = {i} := by
      ext j
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hd.eq_iff, Finset.mem_singleton]
    rw [ite_eq_left (Set.mem_range_self i), hs, Finset.card_singleton, Nat.cast_one]
  · have hs : (hf n).toFinset = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦
      hn ⟨i, ((hf n).mem_toFinset).mp hi⟩
    rw [ite_eq_right hn, hs, Finset.card_empty, Nat.cast_zero]

end TauCeti

namespace PowerSeries

/-- A topologically nilpotent constant shift of `X` is an admissible evaluation point
for the coefficientwise topology over a linearly topologized ring. -/
theorem HasEval.X_add_C {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsLinearTopology R R] {c : R} (hc : HasEval c) : HasEval (X + C c : R⟦X⟧) := by
  apply MvPowerSeries.LinearTopology.isTopologicallyNilpotent_of_constantCoeff
  simpa only [← constantCoeff_eq, map_add, constantCoeff_X, constantCoeff_C, zero_add] using hc

end PowerSeries

namespace PowerSeries.WithPiTopology

/-- A continuous coefficient homomorphism induces a continuous map of formal power series
for the coefficientwise topologies. -/
@[fun_prop]
theorem continuous_map {R A : Type*} [Semiring R] [Semiring A]
    [TopologicalSpace R] [TopologicalSpace A] {φ : R →+* A}
    (hφ : Continuous φ) : Continuous (PowerSeries.map φ) := by
  refine continuous_iff_continuousAt.mpr fun f ↦
    (tendsto_iff_coeff_tendsto A _ _ _).mpr fun n ↦ ?_
  simpa only [coeff_map, Function.comp_def] using (hφ.comp (continuous_coeff R n)).tendsto f

/-- The formal derivative `d⁄dX` is continuous for the coefficientwise topology, since each
coefficient of `d⁄dX f` is a multiple of a coefficient of `f`. -/
@[fun_prop]
theorem continuous_derivative {R : Type*} [CommSemiring R] [TopologicalSpace R]
    [IsTopologicalSemiring R] : Continuous (derivative (R := R)) := by
  refine continuous_iff_continuousAt.mpr fun f ↦
    (tendsto_iff_coeff_tendsto R _ _ _).mpr fun n ↦ ?_
  simpa only [coeff_derivative] using
    ((continuous_coeff R (n + 1)).mul_const _).tendsto f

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

/-- **The geometric series from its first term**: `1 + ∑_{j ≥ 0} f ^ (j + 1)` inverts `1 - f`
when `f` has constant coefficient `0`. -/
theorem one_add_tsum_pow_succ_mul_one_sub_of_constantCoeff_eq_zero {R : Type*} [Ring R]
    [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] {f : R⟦X⟧}
    (h : constantCoeff f = 0) :
    (1 + ∑' j : ℕ, f ^ (j + 1)) * (1 - f) = 1 := by
  have hs := (summable_pow_of_constantCoeff_eq_zero h).tsum_eq_zero_add
  rw [pow_zero] at hs
  rw [← hs]
  exact tsum_pow_mul_one_sub_of_constantCoeff_eq_zero h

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
