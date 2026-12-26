/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovSeries.Grading
public import TauCeti.RingTheory.NovikovSeries.Topology

/-!
# Total homogeneous components of Novikov series

For graded coefficients, `gradeProjCoeff` from `TauCeti.RingTheory.NovikovSeries.Grading`
preserves the period filtration. The pieces `gradeByCoeff N 𝒱 δ k` are closed and their
algebraic sum is dense. The theorem `hasSum_gradeProjCoeff` reconstructs each series in the
period topology, and `hasSum_iff_eq_gradeProjCoeff` gives uniqueness.
`isClosed_iSup_gradeByCoeff_iff` characterizes closedness of the sum by finiteness of the
total degree support of every series.

The filtration and density arguments adapt `continuous_gradeProj` and `dense_iSup_gradeBy`
from `TauCeti/RingTheory/NovikovSeries/HomogeneousComponents.lean` at Tau Ceti commit
`ab545a05a8f149e6a5c012f878b38163c490dc31`.
-/

public section

noncomputable section

open Filter DirectSum

namespace TauCeti.NovikovSeries

variable {R V Γ H : Type*} [Semiring R] [AddGroup Γ] [AddZeroClass H] {N : H →+ ℝ}

variable [AddCommGroup V] [Module R V] (𝒱 : Γ → Submodule R V) (δ : H → Γ)

/-- Each total degree condition is closed, even for an arbitrary family of submodules. -/
theorem isClosed_gradeByCoeff (k : Γ) :
    IsClosed (gradeByCoeff N 𝒱 δ k : Set (NovikovSeries V H N)) := by
  have he : (gradeByCoeff N 𝒱 δ k : Set (NovikovSeries V H N)) =
      ⋂ h, {v | v.coeff h ∈ 𝒱 (k - δ h)} := by
    ext v
    simp
  rw [he]
  exact isClosed_iInter fun h => isOpen_compl_iff.mp
    (isLocallyConstant_coeff h (𝒱 (k - δ h) : Set V)ᶜ)

variable [DecidableEq Γ] [Decomposition 𝒱]

/-- Projection preserves the period filtration. -/
theorem gradeProjCoeff_mem_periodFiltration (k : Γ) {C : ℝ} {v : NovikovSeries V H N}
    (hv : v ∈ periodFiltration V N C) :
    gradeProjCoeff N 𝒱 δ k v ∈ periodFiltration V N C :=
  mem_periodFiltration.mpr fun h hh => by simp [mem_periodFiltration.mp hv h hh]

/-- Total degree projection is continuous for the period topology. -/
theorem continuous_gradeProjCoeff (k : Γ) :
    Continuous (gradeProjCoeff N 𝒱 δ k) :=
  continuous_of_continuousAt_zero (gradeProjCoeff N 𝒱 δ k) <| by
    rw [ContinuousAt, map_zero]
    exact (hasBasis_nhds_zero.tendsto_iff hasBasis_nhds_zero).mpr fun C _ =>
      ⟨C, trivial, fun _ hv => gradeProjCoeff_mem_periodFiltration 𝒱 δ k hv⟩

/-- Only finitely many total components can be visible below a given period cutoff. -/
theorem finite_gradeProjCoeff_notMem_periodFiltration (v : NovikovSeries V H N) (C : ℝ) :
    {k | gradeProjCoeff N 𝒱 δ k v ∉ periodFiltration V N C}.Finite := by
  classical
  refine ((v.finite_lt C).biUnion fun h _ =>
    (decompose 𝒱 (v.coeff h)).support.finite_toSet.image (· + δ h)).subset ?_
  intro k hk
  simp only [Set.mem_ofPred, mem_periodFiltration, coeff_gradeProjCoeff, not_forall] at hk
  obtain ⟨h, hh, hn⟩ := hk
  refine Set.mem_biUnion ⟨fun hz => hn (by simp [hz]), hh⟩ ?_
  exact ⟨k - δ h, DFinsupp.mem_support_iff.mpr (fun hz => hn (by rw [hz]; simp)),
    sub_add_cancel _ _⟩

variable {𝒱 δ}

/-- A convergent family of homogeneous series gives precisely the components of its sum. -/
theorem gradeProjCoeff_of_hasSum {b : Γ → NovikovSeries V H N} {v : NovikovSeries V H N}
    (hb : ∀ k, b k ∈ gradeByCoeff N 𝒱 δ k) (hv : HasSum b v) (k : Γ) :
    gradeProjCoeff N 𝒱 δ k v = b k := by
  have h : HasSum (fun j => gradeProjCoeff N 𝒱 δ k (b j)) (gradeProjCoeff N 𝒱 δ k v) :=
    hv.map _ (continuous_gradeProjCoeff 𝒱 δ k)
  have he := h.unique (hasSum_single k fun j hj => by
    rw [gradeProjCoeff_of_mem_gradeByCoeff (hb j), ite_eq_right hj])
  simpa [gradeProjCoeff_of_mem_gradeByCoeff (hb k)] using he

variable (𝒱 δ)

/-- Every series is the convergent sum of its total homogeneous components. -/
theorem hasSum_gradeProjCoeff (v : NovikovSeries V H N) :
    HasSum (fun k => gradeProjCoeff N 𝒱 δ k v) v := by
  have hs : Summable fun k => gradeProjCoeff N 𝒱 δ k v := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
      hasBasis_nhds_zero.tendsto_right_iff]
    exact fun C _ => eventually_cofinite.mpr (finite_gradeProjCoeff_notMem_periodFiltration 𝒱 δ v C)
  obtain ⟨w, hw⟩ := hs
  have he : w = v := ext_gradeProjCoeff 𝒱 δ
    (gradeProjCoeff_of_hasSum (fun k => gradeProjCoeff_mem_gradeByCoeff 𝒱 δ k v) hw)
  exact he ▸ hw

/-- A homogeneous family sums to a series exactly when it consists of its total components. -/
theorem hasSum_iff_eq_gradeProjCoeff {b : Γ → NovikovSeries V H N}
    (hb : ∀ k, b k ∈ gradeByCoeff N 𝒱 δ k) {v : NovikovSeries V H N} :
    HasSum b v ↔ ∀ k, b k = gradeProjCoeff N 𝒱 δ k v :=
  ⟨fun h k => (gradeProjCoeff_of_hasSum hb h k).symm,
    fun h => funext h ▸ hasSum_gradeProjCoeff 𝒱 δ v⟩

/-- Finite sums of total homogeneous series are dense in the period topology. -/
theorem dense_iSup_gradeByCoeff :
    Dense ((⨆ k, gradeByCoeff N 𝒱 δ k : Submodule R (NovikovSeries V H N)) :
      Set (NovikovSeries V H N)) := fun v => by
  have hv := hasSum_gradeProjCoeff 𝒱 δ v
  rw [HasSum, SummationFilter.unconditional_filter] at hv
  exact mem_closure_of_tendsto hv (Eventually.of_forall fun s =>
    Submodule.sum_mem _ fun k _ => Submodule.mem_iSup_of_mem k
      (gradeProjCoeff_mem_gradeByCoeff 𝒱 δ k v))

/-- The algebraic sum is closed precisely when every series has finite total degree support. -/
theorem isClosed_iSup_gradeByCoeff_iff :
    IsClosed ((⨆ k, gradeByCoeff N 𝒱 δ k : Submodule R (NovikovSeries V H N)) :
      Set (NovikovSeries V H N)) ↔
      ∀ v : NovikovSeries V H N, {k | gradeProjCoeff N 𝒱 δ k v ≠ 0}.Finite := by
  rw [← closure_eq_iff_isClosed, (dense_iSup_gradeByCoeff 𝒱 δ).closure_eq, eq_comm,
    Submodule.coe_eq_univ, Submodule.eq_top_iff']
  exact forall_congr' fun _ => mem_iSup_gradeByCoeff_iff_finite_gradeProjCoeff

end TauCeti.NovikovSeries
