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
# Coefficientwise topology on power series

This file supplements Mathlib's `PowerSeries.WithPiTopology` with coefficientwise continuity of
`PowerSeries.map`, compactness of `R⟦X⟧` over a compact ring `R`, convergence of infinite
products whose factors agree with `1` to increasing powers of `X`, and identification of the
coefficientwise topology with the `(X)`-adic topology over a discrete commutative ring.

## Main results

* `PowerSeries.WithPiTopology.continuous_map`: `PowerSeries.map φ` is continuous whenever `φ` is.
* `PowerSeries.WithPiTopology.continuous_mk`: `PowerSeries.mk` is continuous in the
  coefficientwise topology.
* `PowerSeries.WithPiTopology.instCompactSpace`: `R⟦X⟧` is compact in the coefficientwise topology
  when `R` is compact.
* `PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one`: convergence and finite-cutoff
  coefficients for products whose factors approach `1` modulo increasing powers of `X`.
* `PowerSeries.WithPiTopology.isAdic_span_X`: over a discrete commutative ring, the
  coefficientwise topology on `R⟦X⟧` is `(X)`-adic.
-/

public section

open Finset

namespace PowerSeries.WithPiTopology

open scoped PowerSeries.WithPiTopology Topology

/-- Coefficientwise change of base ring `PowerSeries.map φ` is continuous in the product topology
whenever `φ` is continuous. -/
theorem continuous_map {R S : Type*} [Semiring R] [Semiring S]
    [TopologicalSpace R] [TopologicalSpace S] {φ : R →+* S} (hφ : Continuous φ) :
    Continuous (PowerSeries.map φ) := by
  rw [continuous_iff_continuousAt]
  intro f
  rw [ContinuousAt, tendsto_iff_coeff_tendsto]
  intro d
  simpa only [coeff_map, Function.comp_def] using
    (hφ.continuousAt.comp (continuous_coeff R d).continuousAt).tendsto

/-- Continuity into `R⟦X⟧` in `PowerSeries.WithPiTopology` reduces to continuity of evaluation at
each `Finsupp.single () n`, isolating the underlying `MvPowerSeries Unit R = (Unit →₀ ℕ) → R`
representation via `Finsupp.unique_single`. Unlike `tendsto_iff_coeff_tendsto`, this does not
require `[Semiring R]`. -/
private theorem continuous_iff_single {X R : Type*} [TopologicalSpace X] [TopologicalSpace R]
    (g : X → R⟦X⟧) :
    Continuous g ↔ ∀ n : ℕ, Continuous fun x ↦ g x (Finsupp.single () n) :=
  continuous_pi_iff.trans ⟨fun h _ ↦ h _, fun h s ↦ (Finsupp.unique_single s).symm ▸ h (s ())⟩

/-- `PowerSeries.mk f` evaluated at `Finsupp.single () n` equals `f n`, isolating the internal
definition of `PowerSeries.mk` without requiring `[Semiring R]` (unlike `PowerSeries.coeff_mk`). -/
private theorem mk_single {R : Type*} (f : ℕ → R) (n : ℕ) :
    (PowerSeries.mk f : R⟦X⟧) (Finsupp.single () n) = f n :=
  congrArg f Finsupp.single_eq_same

/-- Constructing a power series from its coefficient sequence is continuous in the coefficientwise
topology. -/
theorem continuous_mk {R : Type*} [TopologicalSpace R] :
    Continuous (PowerSeries.mk : (ℕ → R) → R⟦X⟧) :=
  (continuous_iff_single _).mpr fun n ↦ by
    simpa only [mk_single] using continuous_apply n

/-- Power series over a compact semiring form a compact space in the coefficientwise topology. -/
@[scoped instance]
theorem instCompactSpace {R : Type*} [Semiring R] [TopologicalSpace R] [CompactSpace R] :
    CompactSpace R⟦X⟧ := by
  refine ⟨?_⟩
  rw [← Set.range_eq_univ.mpr fun f : R⟦X⟧ ↦ ⟨fun n ↦ coeff n f, ext fun n ↦ coeff_mk n _⟩]
  exact isCompact_range continuous_mk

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
