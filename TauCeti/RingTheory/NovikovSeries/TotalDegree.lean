/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovSeries.Grading
public import TauCeti.RingTheory.NovikovSeries.Topology
public import Mathlib.Algebra.DirectSum.Decomposition

/-!
# Total homogeneous components of Novikov series

For a graded module with pieces `𝒱 i`, the coefficient at exponent `h` contributes to total
degree `k` through its component of degree `k - δ h`. The projection `gradeProjCoeff` takes
this component separately at each exponent. No homogeneous basis is required, even when the
coefficient module has infinitely many nonzero pieces.

The pieces `gradeByCoeff N 𝒱 δ k` are closed and independent. Their algebraic sum is dense:
`hasSum_gradeProjCoeff` reconstructs each series in the period topology, and
`hasSum_iff_eq_gradeProjCoeff` gives uniqueness. Finite sums are characterized by
`mem_iSup_gradeByCoeff_iff_finite_gradeProjCoeff`, even when the coefficient module itself
has no finite generating set.

The filtration and density arguments adapt `continuous_gradeProj` and `dense_iSup_gradeBy`
from `TauCeti/RingTheory/NovikovSeries/HomogeneousComponents.lean` at Tau Ceti commit
`ab545a05a8f149e6a5c012f878b38163c490dc31`.
-/

public section

noncomputable section

open Filter DirectSum

namespace TauCeti.NovikovSeries

variable {R V Γ H : Type*} [Semiring R] [AddGroup Γ] [AddZeroClass H] {N : H →+ ℝ}

section Algebra

variable [AddCommMonoid V] [Module R V] {𝒱 : Γ → Submodule R V}

/-- Independence of the coefficient pieces implies independence in total degree. -/
theorem iSupIndep_gradeByCoeff (h𝒱 : iSupIndep 𝒱) (δ : H → Γ) :
    iSupIndep (gradeByCoeff N 𝒱 δ) := by
  intro k
  let W := fun i => ⨆ j, ⨆ (_ : j ≠ i), 𝒱 j
  have hle : ⨆ j, ⨆ (_ : j ≠ k), gradeByCoeff N 𝒱 δ j ≤ gradeByCoeff N W δ k :=
    iSup₂_le fun j hj v hv => mem_gradeByCoeff.mpr fun h =>
      Submodule.mem_iSup_of_mem (j - δ h) (Submodule.mem_iSup_of_mem
        (by simpa using hj : j - δ h ≠ k - δ h) (mem_gradeByCoeff.mp hv h))
  refine (Submodule.disjoint_def.mpr fun v hv hw => ?_).mono_right hle
  ext h
  rw [coeff_zero]
  exact Submodule.disjoint_def.mp (h𝒱 _) _ (mem_gradeByCoeff.mp hv h) (mem_gradeByCoeff.mp hw h)

variable [DecidableEq Γ] (𝒱) [Decomposition 𝒱] (δ : H → Γ) (k : Γ)

variable (N) in
/-- Projection onto total degree `k`, shifting the coefficient degree by the exponent degree. -/
def gradeProjCoeff : NovikovSeries V H N →ₗ[R] NovikovSeries V H N where
  toFun v := ⟨fun h => decompose 𝒱 (v.coeff h) (k - δ h), fun C =>
    (v.finite_lt C).subset fun h hh => ⟨fun hz => hh.1 (by simp [hz]), hh.2⟩⟩
  map_add' v w := by ext h; simp
  map_smul' c v := by ext h; simp [DirectSum.smul_apply]

/-- At each exponent the projection reads the corresponding shifted component. -/
@[simp]
theorem coeff_gradeProjCoeff (v : NovikovSeries V H N) (h : H) :
    (gradeProjCoeff N 𝒱 δ k v).coeff h = (decompose 𝒱 (v.coeff h) (k - δ h) : V) :=
  (rfl)

/-- The projected series has the specified total degree. -/
theorem gradeProjCoeff_mem_gradeByCoeff (v : NovikovSeries V H N) :
    gradeProjCoeff N 𝒱 δ k v ∈ gradeByCoeff N 𝒱 δ k := by
  refine mem_gradeByCoeff.mpr fun h => ?_
  rw [coeff_gradeProjCoeff]
  exact Subtype.property _

variable {𝒱 δ k}

/-- Projection fixes series of the prescribed degree and kills the other degrees. -/
theorem gradeProjCoeff_of_mem_gradeByCoeff {j : Γ} {v : NovikovSeries V H N}
    (hv : v ∈ gradeByCoeff N 𝒱 δ j) (k : Γ) :
    gradeProjCoeff N 𝒱 δ k v = if j = k then v else 0 := by
  ext h
  rw [coeff_gradeProjCoeff]
  split_ifs with hj
  · subst k
    exact decompose_of_mem_same 𝒱 (mem_gradeByCoeff.mp hv h)
  · rw [coeff_zero]
    exact decompose_of_mem_ne 𝒱 (mem_gradeByCoeff.mp hv h) (by simpa using hj)

/-- Equality of all total components determines the series. -/
theorem ext_gradeProjCoeff (𝒱 : Γ → Submodule R V) [Decomposition 𝒱] (δ : H → Γ)
    {v w : NovikovSeries V H N}
    (h : ∀ k, gradeProjCoeff N 𝒱 δ k v = gradeProjCoeff N 𝒱 δ k w) : v = w := by
  ext a
  apply (decompose 𝒱).injective
  ext i
  have he := congrArg (fun x => x.coeff a) (h (i + δ a))
  rw [coeff_gradeProjCoeff, coeff_gradeProjCoeff, add_sub_cancel_right] at he
  exact he

/-- Iterated projections agree on the diagonal and vanish off it. -/
@[simp]
theorem gradeProjCoeff_gradeProjCoeff (𝒱 : Γ → Submodule R V) [Decomposition 𝒱]
    (δ : H → Γ) (k j : Γ) (v : NovikovSeries V H N) :
    gradeProjCoeff N 𝒱 δ k (gradeProjCoeff N 𝒱 δ j v) =
      if j = k then gradeProjCoeff N 𝒱 δ j v else 0 :=
  gradeProjCoeff_of_mem_gradeByCoeff (gradeProjCoeff_mem_gradeByCoeff 𝒱 δ j v) k

/-- A finite sum over any set containing all active total degrees recovers the series. -/
theorem sum_gradeProjCoeff_eq_self {s : Finset Γ} {v : NovikovSeries V H N}
    (hs : ∀ k, gradeProjCoeff N 𝒱 δ k v ≠ 0 → k ∈ s) :
    ∑ k ∈ s, gradeProjCoeff N 𝒱 δ k v = v := by
  apply ext_gradeProjCoeff 𝒱 δ
  intro j
  rw [map_sum]
  by_cases hj : gradeProjCoeff N 𝒱 δ j v = 0
  · simp [hj]
  · simp [hs j hj]

/-- A series belongs to the algebraic sum exactly when only finitely many of its total
components are nonzero. -/
theorem mem_iSup_gradeByCoeff_iff_finite_gradeProjCoeff {v : NovikovSeries V H N} :
    v ∈ ⨆ k, gradeByCoeff N 𝒱 δ k ↔ {k | gradeProjCoeff N 𝒱 δ k v ≠ 0}.Finite := by
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · refine Submodule.iSup_induction
      (motive := fun w => {k | gradeProjCoeff N 𝒱 δ k w ≠ 0}.Finite) _ hv
      (fun j w hw => (Set.finite_singleton j).subset ?_) (by simp) ?_
    · intro k hk
      by_contra h
      exact hk (by rw [gradeProjCoeff_of_mem_gradeByCoeff hw, ite_eq_right (Ne.symm h)])
    · intro x y hx hy
      simp only [map_add]
      exact (hx.union hy).subset (Function.support_add
        (fun k => gradeProjCoeff N 𝒱 δ k x) (fun k => gradeProjCoeff N 𝒱 δ k y))
  · rw [← sum_gradeProjCoeff_eq_self (𝒱 := 𝒱) (δ := δ) (v := v) (s := hv.toFinset)
      (fun _ hk => hv.mem_toFinset.mpr hk)]
    exact Submodule.sum_mem _ fun k _ => Submodule.mem_iSup_of_mem k
      (gradeProjCoeff_mem_gradeByCoeff 𝒱 δ k v)

end Algebra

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
