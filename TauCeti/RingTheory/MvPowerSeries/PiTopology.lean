/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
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
  rw [isAdic_iff]
  refine ⟨fun N ↦ ?_, fun s hs ↦ ?_⟩
  · -- Each `J ^ N` constrains only the finitely many coefficients of degree `< N`.
    have hset : ((J ^ N : Ideal (MvPowerSeries σ R)) : Set (MvPowerSeries σ R)) =
        ⋂ d ∈ (Finsupp.finite_of_degree_lt (σ := σ) N).toFinset,
          (coeff (R := R) d) ⁻¹' ((I ^ (N - d.degree) : Ideal R) : Set R) := by
      ext f
      simp only [SetLike.mem_coe, J, mem_pow_map_C_sup_span_range_X_iff, Set.mem_iInter,
        Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_preimage]
      exact ⟨fun h d _ ↦ h d, fun h d ↦ by
        by_cases hd : d.degree < N
        · exact h d hd
        · simp [Nat.sub_eq_zero_of_le (not_lt.mp hd)]⟩
    rw [hset]
    exact isOpen_biInter_finset fun d _ ↦
      (hI.isOpen_pow (N - d.degree)).preimage (continuous_coeff R d)
  · -- Conversely, every `𝓝 0` set depends on finitely many coefficients `d`, each controlled by
    -- `J ^ (k + d.degree)`.
    have hdir : Directed (· ≥ ·) fun N : ℕ ↦
        𝓟 ((J ^ N : Ideal (MvPowerSeries σ R)) : Set (MvPowerSeries σ R)) := fun a b ↦
      ⟨max a b, principal_mono.mpr (Ideal.pow_le_pow_right (le_max_left a b)),
        principal_mono.mpr (Ideal.pow_le_pow_right (le_max_right a b))⟩
    have hle : (⨅ N : ℕ, 𝓟 ((J ^ N : Ideal (MvPowerSeries σ R)) : Set (MvPowerSeries σ R))) ≤
        𝓝 0 := by
      rw [← tendsto_id', tendsto_iff_coeff_tendsto]
      intro d u hu
      obtain ⟨k, -, hk⟩ := hI.hasBasis_nhds_zero.mem_iff.mp hu
      refine mem_iInf_of_mem (k + d.degree) fun f hf ↦ hk ?_
      simpa using (mem_pow_map_C_sup_span_range_X_iff.mp hf d)
    exact (mem_iInf_of_directed hdir s).mp (hle hs)

end MvPowerSeries.WithPiTopology
