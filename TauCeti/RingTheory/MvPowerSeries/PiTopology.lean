/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.RingTheory.MvPowerSeries.Trunc
import TauCeti.RingTheory.MvPowerSeries.Ideal
import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic

/-!
# Multivariate power series in the coefficientwise topology

Over an `I`-adic commutative ring `R`, the coefficientwise product topology on a finite-variable
formal power series ring `MvPowerSeries σ R` (`open scoped MvPowerSeries.WithPiTopology`) coincides
with the adic topology defined by `I.map C ⊔ Ideal.span (Set.range X)`
(`MvPowerSeries.WithPiTopology.isAdic_map_C_sup_span_range_X`).
-/

public section

open Filter Topology

namespace MvPowerSeries.WithPiTopology

open scoped MvPowerSeries.WithPiTopology

/-- Over an `I`-adic commutative ring `R`, the coefficientwise product topology on a
finite-variable formal power series ring `MvPowerSeries σ R` coincides with the adic topology
defined by `I.map C ⊔ Ideal.span (Set.range X)`. -/
theorem isAdic_map_C_sup_span_range_X {σ R : Type*} [Finite σ] [CommRing R] [TopologicalSpace R]
    {I : Ideal R} (hI : IsAdic I) :
    IsAdic (I.map (C : R →+* MvPowerSeries σ R) ⊔ Ideal.span (Set.range X)) := by
  classical
  have : IsTopologicalRing R := hI ▸ I.nonarchimedean.toIsTopologicalRing
  let J : Ideal (MvPowerSeries σ R) := I.map C ⊔ Ideal.span (Set.range X)
  have hJ_eq : J = I.comap constantCoeff := by
    refine le_antisymm (sup_le (Ideal.map_le_iff_le_comap.mpr fun a ha ↦ by simpa using ha)
      (Ideal.span_le.mpr ?_)) fun f hf ↦ ?_
    · rintro _ ⟨s, rfl⟩
      simp
    · rw [← add_sub_cancel (C (constantCoeff f)) f]
      refine Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem C hf))
        (Ideal.mem_sup_right (mem_span_range_X_iff.mpr (by simp)))
  have hJ_pow (N : ℕ) (f : MvPowerSeries σ R) :
      f ∈ J ^ N ↔ ∀ d : σ →₀ ℕ, coeff d f ∈ I ^ (N - d.degree) := by
    constructor
    · intro hf
      induction N generalizing f with
      | zero => simp
      | succ N ih =>
        rw [pow_succ] at hf
        refine Submodule.mul_induction_on hf (fun a ha b hb d ↦ ?_)
          (fun a b ha hb d ↦ by rw [map_add]; exact add_mem (ha d) (hb d))
        rw [coeff_mul]
        refine Ideal.sum_mem _ fun pq hpq ↦ ?_
        rw [Finset.mem_antidiagonal] at hpq
        have hb' : coeff pq.2 b ∈ I ^ (1 - pq.2.degree) := by
          rcases eq_or_ne pq.2 0 with h0 | hne
          · rw [h0, map_zero, Nat.sub_zero, pow_one, coeff_zero_eq_constantCoeff_apply]
            exact Ideal.mem_comap.mp (hJ_eq ▸ hb)
          · have hpos : 0 < pq.2.degree := Nat.pos_of_ne_zero fun hdeg ↦
              hne ((Finsupp.degree_eq_zero_iff pq.2).mp hdeg)
            simp [Nat.sub_eq_zero_of_le hpos]
        have hdeg : N + 1 - d.degree ≤ (N - pq.1.degree) + (1 - pq.2.degree) := by
          have : d.degree = pq.1.degree + pq.2.degree := by rw [← hpq, map_add]
          omega
        refine Ideal.pow_le_pow_right hdeg ?_
        rw [pow_add]
        exact Ideal.mul_mem_mul (ih a ha pq.1) hb'
    · intro hf
      rw [← add_sub_cancel (f.truncTotal N : MvPowerSeries σ R) f]
      refine Ideal.add_mem _ ?_ (Ideal.pow_right_mono le_sup_right N ?_)
      · rw [MvPolynomial.as_sum (f.truncTotal N),
          ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
        refine Ideal.sum_mem _ fun d hd ↦ ?_
        have hd_lt : d.degree < N := by
          by_contra! hle
          exact MvPolynomial.mem_support_iff.mp hd (coeff_truncTotal_eq_zero f hle)
        rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_monomial,
          coeff_truncTotal f hd_lt, ← mul_one (coeff d f), ← smul_eq_mul, (monomial d).map_smul,
          smul_eq_C_mul]
        have hC : C (coeff d f) ∈ J ^ (N - d.degree) :=
          Ideal.pow_right_mono le_sup_left (N - d.degree)
            (Ideal.map_pow C I (N - d.degree) ▸ Ideal.mem_map_of_mem C (hf d))
        have hmon : monomial d (1 : R) ∈ J ^ d.degree :=
          Ideal.pow_right_mono le_sup_right d.degree
            (mem_pow_span_range_X_iff_le_order.mpr
              (nat_le_order fun _ he ↦ coeff_monomial_ne (ne_of_apply_ne Finsupp.degree he.ne) 1))
        simpa [← pow_add, Nat.sub_add_cancel hd_lt.le] using Ideal.mul_mem_mul hC hmon
      · refine mem_pow_span_range_X_iff_le_order.mpr (nat_le_order fun d hd ↦ ?_)
        simp [coeff_truncTotal f hd]
  rw [isAdic_iff]
  refine ⟨fun N ↦ ?_, fun s hs ↦ ?_⟩
  · have hset : ((J ^ N : Ideal (MvPowerSeries σ R)) : Set (MvPowerSeries σ R)) =
        ⋂ d ∈ (Finsupp.finite_of_degree_lt (σ := σ) N).toFinset,
          (coeff (R := R) d) ⁻¹' ((I ^ (N - d.degree) : Ideal R) : Set R) := by
      ext f
      simp only [SetLike.mem_coe, hJ_pow, Set.mem_iInter, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq, Set.mem_preimage]
      exact ⟨fun h d _ ↦ h d, fun h d ↦ by
        by_cases hd : d.degree < N
        · exact h d hd
        · simp [Nat.sub_eq_zero_of_le (not_lt.mp hd)]⟩
    rw [hset]
    exact isOpen_biInter_finset fun d _ ↦
      (hI.isOpen_pow (N - d.degree)).preimage (continuous_coeff R d)
  · have hdir : Directed (· ≥ ·) fun N : ℕ ↦
        𝓟 ((J ^ N : Ideal (MvPowerSeries σ R)) : Set (MvPowerSeries σ R)) := fun a b ↦
      ⟨max a b, principal_mono.mpr (Ideal.pow_le_pow_right (le_max_left a b)),
        principal_mono.mpr (Ideal.pow_le_pow_right (le_max_right a b))⟩
    have hle : (⨅ N : ℕ, 𝓟 ((J ^ N : Ideal (MvPowerSeries σ R)) : Set (MvPowerSeries σ R))) ≤
        𝓝 0 := by
      rw [← tendsto_id', tendsto_iff_coeff_tendsto]
      intro d u hu
      obtain ⟨k, -, hk⟩ := hI.hasBasis_nhds_zero.mem_iff.mp hu
      refine mem_iInf_of_mem (k + d.degree) fun f hf ↦ hk ?_
      simpa using (hJ_pow (k + d.degree) f).mp hf d
    exact (mem_iInf_of_directed hdir s).mp (hle hs)

end MvPowerSeries.WithPiTopology
