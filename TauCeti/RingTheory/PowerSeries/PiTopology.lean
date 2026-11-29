/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import TauCeti.RingTheory.MvPowerSeries.PiTopology
public import TauCeti.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.PowerSeries.CoeffProd
import TauCeti.Topology.Algebra.Module.Equiv.Pi

/-!
# Power series in the coefficientwise topology

Tools for `S⟦X⟧` under `open scoped PowerSeries.WithPiTopology`:

* `TauCeti.hasSum_X_pow_mk_of_finite_fibers`: coefficientwise convergence of monomials
  with finite degree fibres, using Mathlib's `PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff`
  and `hasSum_sum_of_ne_finset_zero`. For distinct degrees,
  `TauCeti.hasSum_X_pow_mk_range` gives the range indicator as the coefficient function.
* `PowerSeries.WithPiTopology.continuousLinearEquivPi`: topological `R`-linear isomorphism
  `S⟦X⟧ ≃L[R] (ℕ → S)` via `PowerSeries.coeff` and `PowerSeries.mk`.
* `PowerSeries.WithPiTopology.continuousLinearEquivPi_symm_single`: the inverse equivalence sends
  the `n`-th unit coordinate vector `Pi.single n 1` to `X ^ n` (also simplified by `simp` via
  `continuousLinearEquivPi_symm_apply` and `PowerSeries.mk_single_one`).
* `PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one`: infinite products through finite
  cutoffs when factors converge to `1` `(X)`-adically.
* `PowerSeries.WithPiTopology.isAdic_map_C_sup_span_X`: over an `I`-adic commutative ring `R`,
  the coefficientwise topology on `R⟦X⟧` coincides with the `(I, X)`-adic topology.
* `PowerSeries.WithPiTopology.isAdic_span_X`: over a discrete commutative ring, the
  coefficientwise topology on `R⟦X⟧` coincides with the `(X)`-adic topology.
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

variable (R S : Type*) [Semiring R] [Semiring S] [Module R S] [TopologicalSpace S]

/-- With the product topology on coefficients (`open scoped PowerSeries.WithPiTopology`), `S⟦X⟧` is
continuously `R`-linearly isomorphic to `ℕ → S` via `PowerSeries.coeff` and `PowerSeries.mk`. -/
noncomputable def continuousLinearEquivPi : S⟦X⟧ ≃L[R] (ℕ → S) :=
  ContinuousLinearEquiv.piCongrLeft R (fun _ : ℕ ↦ S) (Finsupp.uniqueEquiv ())

@[simp, grind =]
theorem continuousLinearEquivPi_apply (f : S⟦X⟧) (n : ℕ) :
    continuousLinearEquivPi R S f n = PowerSeries.coeff n f := by
  have h := ContinuousLinearEquiv.piCongrLeft_const_apply R S (Finsupp.uniqueEquiv ()) f n
  rw [Finsupp.uniqueEquiv_symm_apply] at h
  exact h.trans (PowerSeries.coeff_coeToMvPowerSeries n)

@[simp, grind =]
theorem continuousLinearEquivPi_symm_apply (c : ℕ → S) :
    (continuousLinearEquivPi R S).symm c = PowerSeries.mk c := by
  ext n
  rw [← continuousLinearEquivPi_apply R S, ContinuousLinearEquiv.apply_symm_apply,
    PowerSeries.coeff_mk]

-- Not `@[simp]`: `continuousLinearEquivPi_symm_apply` already simplifies the left-hand side to
-- `PowerSeries.mk (Pi.single n 1)`, which `PowerSeries.mk_single_one` then simplifies to `X ^ n`.
/-- Under `(continuousLinearEquivPi R S).symm`, the `n`-th unit coordinate vector `Pi.single n 1`
maps to the monomial `X ^ n`. -/
theorem continuousLinearEquivPi_symm_single (n : ℕ) :
    (continuousLinearEquivPi R S).symm (Pi.single n (1 : S)) = (PowerSeries.X : S⟦X⟧) ^ n := by
  rw [continuousLinearEquivPi_symm_apply, PowerSeries.mk_single_one]

end Semiring

section CommRing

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

/-- Over an `I`-adic commutative ring `R`, the coefficientwise product topology on `R⟦X⟧` coincides
with the adic topology defined by `I.map C ⊔ Ideal.span {X}`. -/
theorem isAdic_map_C_sup_span_X {I : Ideal R} (hI : IsAdic I) :
    IsAdic (I.map (C : R →+* R⟦X⟧) ⊔ Ideal.span {(X : R⟦X⟧)}) := by
  have h : IsAdic (I.map (C : R →+* R⟦X⟧) ⊔ Ideal.span (Set.range fun _ : Unit ↦ (X : R⟦X⟧))) :=
    MvPowerSeries.WithPiTopology.isAdic_map_C_sup_span_range_X (σ := Unit) hI
  simpa [Set.range_unique] using h

/-- **The coefficientwise topology over a discrete ring is `(X)`-adic.** -/
theorem isAdic_span_X [DiscreteTopology R] :
    IsAdic (Ideal.span {(X : R⟦X⟧)}) := by
  simpa using isAdic_map_C_sup_span_X (is_bot_adic_iff.mpr inferInstance)

end CommRing

end PowerSeries.WithPiTopology
