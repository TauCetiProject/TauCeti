/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.LinearTopology
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Evaluation
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import TauCeti.RingTheory.PowerSeries.CoeffProd
import TauCeti.RingTheory.PowerSeries.Rescale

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
* `PowerSeries.WithPiTopology.hasSum_pow_succ_invOfUnit_one_sub`: positive powers converge
  to `(1 - f).invOfUnit 1 - 1` for every coefficient topology when `f` has zero constant term.
* `PowerSeries.WithPiTopology.continuous_map`: continuous coefficient maps induce continuous
  maps of formal series. `PowerSeries.WithPiTopology.isInducing_map`: inducing coefficient maps
  induce inducing maps of formal series.
* `PowerSeries.WithPiTopology.continuous_derivative`: the formal derivative is continuous for the
  coefficientwise topology.
* `PowerSeries.WithPiTopology.continuous_expand`: the substitution `X ↦ X ^ p` is continuous for
  the coefficientwise topology.
* `PowerSeries.WithPiTopology.continuous_rescale`: the rescaled series `f (a X)` depends
  continuously on `a`, and `PowerSeries.WithPiTopology.continuous_coe_rescale`: continuously
  on `f`.
* `PowerSeries.WithPiTopology.hasProd_of_hasProd_bot`: a product converging for discrete
  coefficients converges for every coefficient topology.
* `PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one`: convergence and finite-cutoff
  coefficients for products whose factors approach `1` modulo increasing powers of `X`.
* `PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_cofinite_nhds_top`: over a
  commutative semiring, convergence of the product of the `1 + f i` when the orders of the `f i`
  tend to infinity. `PowerSeries.WithPiTopology.multipliable_of_tendsto_order_sub_one` is the form
  for factors `g i` with the orders of the `g i - 1` tending to infinity, over a commutative ring.
* `PowerSeries.WithPiTopology.tendsto_prod_range_rescale_pow`: a series `F` with constant
  coefficient one satisfying `F(X) = Z(r X) F(r X)`, where the powers of `r` tend to zero, is the
  limit of the partial products of `∏_{i ≥ 1} Z(rⁱ X)`.
* `PowerSeries.WithPiTopology.isAdic_span_X`: over a discrete commutative ring, the
  coefficientwise topology on `R⟦X⟧` is `(X)`-adic.
* `PowerSeries.WithPiTopology.one_add_tsum_pow_succ_mul_one_sub_of_constantCoeff_eq_zero`: the
  geometric series `1 + ∑_{j ≥ 0} f ^ (j + 1)` inverts `1 - f` when `f` has constant coefficient
  `0`.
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

/-- If the topology of `R` is induced by a coefficient homomorphism `R →+* A`, then the
coefficientwise topology of `R⟦X⟧` is induced by the corresponding map of formal power series. -/
theorem isInducing_map {R A : Type*} [Semiring R] [Semiring A]
    [TopologicalSpace R] [TopologicalSpace A] {φ : R →+* A}
    (hφ : Topology.IsInducing φ) : Topology.IsInducing (PowerSeries.map φ) := by
  refine Topology.isInducing_iff_nhds.mpr fun f ↦
    le_antisymm ((continuous_map hφ.continuous).tendsto f).le_comap ?_
  rw [← Filter.tendsto_id', tendsto_iff_coeff_tendsto]
  intro n
  rw [hφ.tendsto_nhds_iff, ← coeff_map]
  exact (((continuous_coeff A n).tendsto (PowerSeries.map φ f)).comp Filter.tendsto_comap).congr
    fun g ↦ coeff_map φ n g

/-- The formal derivative `d⁄dX` is continuous for the coefficientwise topology, since each
coefficient of `d⁄dX f` is a multiple of a coefficient of `f`. -/
@[fun_prop]
theorem continuous_derivative {R : Type*} [CommSemiring R] [TopologicalSpace R]
    [IsTopologicalSemiring R] : Continuous (derivative (R := R)) := by
  refine continuous_iff_continuousAt.mpr fun f ↦
    (tendsto_iff_coeff_tendsto R _ _ _).mpr fun n ↦ ?_
  simpa only [coeff_derivative] using
    ((continuous_coeff R (n + 1)).mul_const _).tendsto f

/-- The expansion `X ↦ X ^ p` is continuous for the coefficientwise topology, for every topology
on the coefficients: each coefficient of `expand p hp f` is either a coefficient of `f` or `0`. -/
@[fun_prop]
theorem continuous_expand {R : Type*} [CommRing R] [TopologicalSpace R] (p : ℕ) (hp : p ≠ 0) :
    Continuous (expand p hp : R⟦X⟧ → R⟦X⟧) := by
  refine continuous_iff_continuousAt.mpr fun f ↦
    (tendsto_iff_coeff_tendsto R _ _ _).mpr fun n ↦ ?_
  simp only [coeff_expand]
  split_ifs
  · exact (continuous_coeff R _).tendsto f
  · exact tendsto_const_nhds

/-- The rescaled series `f (a X)` depends continuously on `a` for the coefficientwise topology,
since its coefficients are `aⁿ` times those of `f`. -/
@[fun_prop]
theorem continuous_rescale {R : Type*} [CommSemiring R] [TopologicalSpace R]
    [IsTopologicalSemiring R] (f : R⟦X⟧) : Continuous fun a : R ↦ rescale a f := by
  refine continuous_iff_continuousAt.mpr fun a ↦
    (tendsto_iff_coeff_tendsto R _ _ _).mpr fun n ↦ ?_
  simpa only [coeff_rescale] using ((continuous_pow n).mul_const (coeff n f)).tendsto a

/-- Rescaling `f ↦ f (a X)` is continuous for the coefficientwise topology. -/
@[fun_prop]
theorem continuous_coe_rescale {R : Type*} [CommSemiring R] [TopologicalSpace R]
    [ContinuousMul R] (a : R) : Continuous (rescale a : R⟦X⟧ → R⟦X⟧) := by
  refine continuous_iff_continuousAt.mpr fun f ↦
    (tendsto_iff_coeff_tendsto R _ _ _).mpr fun n ↦ ?_
  simpa only [coeff_rescale] using ((continuous_coeff R n).const_mul (a ^ n)).tendsto f

/-- A product of power series that converges for discrete coefficients converges for every
coefficient topology, since its coefficients are eventually constant. -/
theorem hasProd_of_hasProd_bot {R ι : Type*} [CommSemiring R] [TopologicalSpace R]
    {L : SummationFilter ι} {f : ι → R⟦X⟧} {g : R⟦X⟧}
    (h : let : TopologicalSpace R := ⊥; HasProd f g L) : HasProd f g L := by
  have hc : ∀ d, Filter.Tendsto (fun s : Finset ι ↦ coeff d (∏ i ∈ s, f i))
      L.filter (pure (coeff d g)) := by
    -- Take the discrete topology `⊥` bound in `h` as the local instance.
    extract_lets _ at h
    have : DiscreteTopology R := discreteTopology_bot R
    have hcoeff := (tendsto_iff_coeff_tendsto R _ _ _).mp h
    simpa only [nhds_discrete] using hcoeff
  rw [HasProd, tendsto_iff_coeff_tendsto]
  exact fun d ↦ (hc d).mono_right (pure_le_nhds _)

/-- A sum of power series that converges for discrete coefficients converges for every
coefficient topology, since its coefficients are eventually constant. -/
theorem hasSum_of_hasSum_bot {R ι : Type*} [Semiring R] [TopologicalSpace R]
    {L : SummationFilter ι} {f : ι → R⟦X⟧} {g : R⟦X⟧}
    (h : let : TopologicalSpace R := ⊥; HasSum f g L) : HasSum f g L := by
  have hc : ∀ d, Filter.Tendsto (fun s : Finset ι ↦ coeff d (∑ i ∈ s, f i))
      L.filter (pure (coeff d g)) := by
    extract_lets _ at h
    have : DiscreteTopology R := discreteTopology_bot R
    have hcoeff := (tendsto_iff_coeff_tendsto R _ _ _).mp h
    simpa only [nhds_discrete] using hcoeff
  rw [HasSum, tendsto_iff_coeff_tendsto]
  exact fun d ↦ (hc d).mono_right (pure_le_nhds _)

/-- A family of power series `1 + f i` is multipliable for the coefficientwise topology if the order
of `f i` tends to infinity along the cofinite filter. This is
`multipliable_one_add_of_tendsto_order_atTop_nhds_top` for an index type without an order. -/
theorem multipliable_one_add_of_tendsto_order_cofinite_nhds_top {R ι : Type*} [CommSemiring R]
    [TopologicalSpace R] {f : ι → R⟦X⟧}
    (h : Filter.Tendsto (fun i ↦ (f i).order) Filter.cofinite (𝓝 ⊤)) :
    Multipliable (1 + f ·) := by
  refine multipliable_one_add_of_summable_prod <|
    (summable_iff_summable_coeff _).mpr fun n ↦ summable_of_hasFiniteSupport ?_
  have hfin : {i | ¬(n : ℕ∞) < (f i).order}.Finite :=
    Filter.eventually_cofinite.mp (ENat.tendsto_nhds_top_iff_natCast_lt.mp h n)
  -- Only products of factors of order at most `n` contribute to the `n`-th coefficient.
  refine hfin.toFinset.powerset.finite_toSet.subset fun s hs ↦ ?_
  rw [mem_coe, mem_powerset]
  intro i hi
  rw [Set.Finite.mem_toFinset]
  exact fun hn ↦ hs <| coeff_of_lt_order _ <| hn.trans_le <|
    (single_le_sum (by simp) hi).trans (le_order_prod _ _)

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

/-- A family of power series `g i` whose differences `g i - 1` have order tending to infinity along
the cofinite filter is multipliable for the coefficientwise topology. Over a semiring, use
`multipliable_one_add_of_tendsto_order_cofinite_nhds_top`. -/
theorem multipliable_of_tendsto_order_sub_one {g : ι → R⟦X⟧}
    (h : Filter.Tendsto (fun i ↦ (g i - 1).order) Filter.cofinite (𝓝 ⊤)) : Multipliable g := by
  simpa using multipliable_one_add_of_tendsto_order_cofinite_nhds_top h

/-- **Infinite products from a scaling equation.** If `F` has constant coefficient one and
`F(X) = Z(r X) F(r X)`, where the powers of `r` tend to zero, then the partial products
`∏_{1 ≤ i ≤ N} Z(rⁱ X)` tend to `F` coefficientwise. -/
theorem tendsto_prod_range_rescale_pow [IsTopologicalRing R] {r : R} {F Z : R⟦X⟧}
    (hr : Filter.Tendsto (r ^ ·) Filter.atTop (𝓝 0)) (hF : constantCoeff F = 1)
    (h : F = rescale r Z * rescale r F) :
    Filter.Tendsto (fun N : ℕ ↦ ∏ i ∈ range N, rescale (r ^ (i + 1)) Z) Filter.atTop (𝓝 F) := by
  -- Iterating the equation, `F` is the `N`-th partial product times `F(rᴺ X)`.
  have hprod (N : ℕ) : F = (∏ i ∈ range N, rescale (r ^ (i + 1)) Z) * rescale (r ^ N) F := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [prod_range_succ, mul_assoc, pow_succ', ← rescale_rescale, ← rescale_rescale, ← map_mul,
        ← h, ← ih]
  let G := F.invOfUnit 1
  have hFG : F * G = 1 := F.mul_invOfUnit 1 (by simpa using hF)
  have hG : constantCoeff G = 1 := by simpa [hF] using congrArg constantCoeff hFG
  -- Its inverse factor `F(rᴺ X)⁻¹` tends to `1`.
  have hlim : Filter.Tendsto (fun N : ℕ ↦ F * rescale (r ^ N) G) Filter.atTop (𝓝 F) := by
    simpa [rescale_zero, hG] using
      (((continuous_rescale G).tendsto 0).comp hr).const_mul F
  refine hlim.congr fun N ↦ ?_
  nth_rw 1 [hprod N]
  rw [mul_assoc, ← map_mul, hFG, map_one, mul_one]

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

/-- The positive powers of a zero-constant-coefficient series sum to the formal inverse
of `1 - f` minus `1`, for every coefficient topology. -/
theorem hasSum_pow_succ_invOfUnit_one_sub {R : Type*} [Ring R]
    [TopologicalSpace R] {f : R⟦X⟧}
    (h : constantCoeff f = 0) :
    HasSum (fun j : ℕ => f ^ (j + 1)) ((1 - f).invOfUnit 1 - 1) := by
  -- First prove convergence for discrete coefficients, where the geometric tsum is available.
  -- The local topology in hb deliberately replaces the ambient coefficient topology.
  have hb : let : TopologicalSpace R := ⊥;
      HasSum (fun j : ℕ => f ^ (j + 1)) ((1 - f).invOfUnit 1 - 1) := by
    let : TopologicalSpace R := ⊥
    let : DiscreteTopology R := discreteTopology_bot R
    have hs : Summable (fun j : ℕ => f ^ (j + 1)) :=
      (summable_nat_add_iff 1).mpr (summable_pow_of_constantCoeff_eq_zero h)
    have hc : (1 - f : R⟦X⟧).constantCoeff = ((1 : Rˣ) : R) := by simp [h]
    have hi : 1 + ∑' j : ℕ, f ^ (j + 1) = (1 - f).invOfUnit 1 := by
      calc
        _ = (1 + ∑' j : ℕ, f ^ (j + 1)) * ((1 - f) * (1 - f).invOfUnit 1) := by
          rw [PowerSeries.mul_invOfUnit _ 1 hc, mul_one]
        _ = ((1 + ∑' j : ℕ, f ^ (j + 1)) * (1 - f)) * (1 - f).invOfUnit 1 :=
          (mul_assoc _ _ _).symm
        _ = _ := by
          rw [one_add_tsum_pow_succ_mul_one_sub_of_constantCoeff_eq_zero h, one_mul]
    have he : ∑' j : ℕ, f ^ (j + 1) = (1 - f).invOfUnit 1 - 1 := by
      rw [eq_sub_iff_add_eq]
      simpa only [add_comm] using hi
    rw [← he]
    exact hs.hasSum
  exact hasSum_of_hasSum_bot hb

end PowerSeries.WithPiTopology
