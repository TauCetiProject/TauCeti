/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import TauCeti.RingTheory.PowerSeries.CoeffProd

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

* `PowerSeries.WithPiTopology.continuous_mk_comp_coeff`: applying a continuous map coefficientwise
  is continuous for the coefficientwise topology.
* `PowerSeries.WithPiTopology.continuous_map`: `PowerSeries.map` of a continuous ring homomorphism
  is continuous for the coefficientwise topology.
* `PowerSeries.WithPiTopology.ringHom_ext` and `PowerSeries.WithPiTopology.algHom_ext`: continuous
  ring and algebra homomorphisms out of `R⟦X⟧` agree once they agree on `C` and `X`.
* `PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one`: convergence and finite-cutoff
  coefficients for products whose factors approach `1` modulo increasing powers of `X`.
* `PowerSeries.WithPiTopology.isAdic_span_X`: over a discrete commutative ring, the
  coefficientwise topology on `R⟦X⟧` is `(X)`-adic.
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

namespace PowerSeries.WithPiTopology

section Semiring

variable {R S : Type*} [TopologicalSpace R] [TopologicalSpace S]

/-- Applying a continuous map coefficientwise to a power series is continuous for the
coefficientwise topology. -/
theorem continuous_mk_comp_coeff [Semiring R] {f : R → S} (hf : Continuous f) :
    Continuous fun ψ : R⟦X⟧ ↦ mk fun n ↦ f (coeff n ψ) :=
  -- `S` only carries `[TopologicalSpace S]` (no `Semiring S`), so `tendsto_iff_coeff_tendsto`
  -- does not apply; `WithPiTopology` is `Pi.topologicalSpace` on `(Unit →₀ ℕ) → S` and `mk`
  -- evaluates at `d ()`.
  continuous_pi fun d ↦ hf.comp (continuous_coeff R (d ()))

/-- Mapping coefficients along a continuous ring homomorphism is continuous for the
coefficientwise topology. -/
theorem continuous_map [Semiring R] [Semiring S] {f : R →+* S} (hf : Continuous f) :
    Continuous (PowerSeries.map f) :=
  continuous_iff_continuousAt.2 fun _ ↦ by
    rw [ContinuousAt, tendsto_iff_coeff_tendsto]
    exact fun n ↦ by
      simp only [coeff_map]
      exact (hf.comp (continuous_coeff R n)).continuousAt.tendsto

/-- Two continuous ring homomorphisms out of `R⟦X⟧` (for the coefficientwise topology) into a
Hausdorff space agree if they agree on constants and on `X`. -/
theorem ringHom_ext [CommSemiring R] [Semiring S] [T2Space S] {φ ψ : R⟦X⟧ →+* S}
    (hφ : Continuous φ) (hψ : Continuous ψ) (hC : ∀ r, φ (C r) = ψ (C r)) (hX : φ X = ψ X) :
    φ = ψ := by
  have hpoly : φ.comp Polynomial.coeToPowerSeries.ringHom =
      ψ.comp Polynomial.coeToPowerSeries.ringHom :=
    Polynomial.ringHom_ext (fun r ↦ by simpa using hC r) (by simpa using hX)
  exact DFunLike.coe_injective <|
    (denseRange_toPowerSeries R).equalizer hφ hψ (funext fun P ↦ RingHom.congr_fun hpoly P)

/-- Two continuous `A`-algebra homomorphisms out of `R⟦X⟧` (for the coefficientwise topology) into
a Hausdorff space agree if they agree on constants and on `X`. -/
theorem algHom_ext {A : Type*} [CommSemiring A] [CommSemiring R] [Semiring S] [Algebra A R]
    [Algebra A S] [T2Space S] {φ ψ : R⟦X⟧ →ₐ[A] S} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hC : ∀ r, φ (C r) = ψ (C r)) (hX : φ X = ψ X) : φ = ψ :=
  AlgHom.toRingHom_injective (ringHom_ext hφ hψ hC hX)

end Semiring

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
