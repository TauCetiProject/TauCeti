/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Topology.MetricSpace.AsymptoticDimension.Basic
public import TauCeti.Topology.MetricSpace.Coarse.QuasiIsometry
import TauCeti.Analysis.Convex.ClosedCover
import TauCeti.Analysis.Normed.Affine.Simplex
import TauCeti.Topology.MetricSpace.AsymptoticDimension.Characterization
import TauCeti.Topology.MetricSpace.AsymptoticDimension.CoarseEmbedding
import TauCeti.Topology.MetricSpace.AsymptoticDimension.Product
import TauCeti.Topology.MetricSpace.Coarse.NormedSpace

/-!
# The asymptotic dimension of Euclidean spaces and lattices

A finite-dimensional real normed space `E` has asymptotic dimension `Module.finrank ℝ E`, and so
does the lattice `ℤⁿ` in `ℝⁿ`. In particular the dimension of a finite-dimensional real normed
space is a quasi-isometry invariant.

The upper bound is the product theorem, as `E` is bi-Lipschitz to a power of the real line. The
lower bound is Lebesgue's covering theorem
(`TauCeti.exists_injective_forall_mem_of_convexHull_subset_iUnion`). If `asdim E ≤ m`, then `E` has
a cover by bounded sets of which at most `m + 1` meet each ball of radius `1`. It covers a simplex
so large that no set of the cover meets all its facets, so some point lies in the closures of
`finrank ℝ E + 1` sets of the cover, all of which meet the unit ball around that point.

## Main statements

* `Metric.asdim_eq_finrank`: `asdim E = finrank ℝ E`.
* `Metric.quasiIsometric_iff_finrank_eq`: finite-dimensional real normed spaces are quasi-isometric
  if and only if they have the same dimension.
* `Metric.asdim_pi_int`: the lattice `ι → ℤ` has asymptotic dimension the cardinality of `ι`.

## References

* G. Bell and A. Dranishnikov, *Asymptotic dimension*, Topology Appl. 155 (2008), 1265–1296.
* G. Bell, *Asymptotic dimension*, Office Hour 11 of M. Clay and D. Margalit (eds.),
  *Office Hours with a Geometric Group Theorist*, Princeton University Press (2017).
-/

public section

open Function Module Set
open scoped NNReal Topology

namespace Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-! ### The lower bound -/

/-- The dimension of a real normed space is a lower bound for its asymptotic dimension. The
dimension `finrank ℝ E` is `0` if `E` is infinite-dimensional. -/
theorem AsdimLE.finrank_le {m : ℕ} (h : AsdimLE E m) : finrank ℝ E ≤ m := by
  by_cases hE : FiniteDimensional ℝ E
  swap
  · simp [finrank_of_not_finite hE]
  obtain ⟨D, 𝒰, hcov, hD, hm⟩ := asdimLE_iff_multiplicity.1 h 1
  obtain ⟨b, hb⟩ := TauCeti.exists_affineBasis_forall_exists_disjoint (E := E) D
  let C : 𝒰 → Set E := (↑)
  -- At most `m + 1` sets of the cover meet the unit ball around a point.
  have hlf : LocallyFinite C := fun x ↦ ⟨closedBall x (1 : ℝ≥0), closedBall_mem_nhds x (by simp),
    ((finite_of_encard_le_coe (hm x)).preimage Subtype.val_injective.injOn).subset
      fun U hU ↦ ⟨U.property, hU⟩⟩
  obtain ⟨x, -, j, hj, hx⟩ :=
    TauCeti.exists_injective_forall_mem_of_convexHull_subset_iUnion (a := b)
      hlf.closure (fun _ ↦ isClosed_closure) (fun x _ ↦ by
        obtain ⟨U, hU, hxU⟩ := hcov.ge (mem_univ x)
        exact mem_iUnion.2 ⟨⟨U, hU⟩, subset_closure hxU⟩)
      fun U ↦ hb _ fun y hy z hz ↦ isClosed_Iic.closure_eq.le <|
        map_mem_closure₂ continuous_dist hy hz (hD U U.property)
  -- The sets found all meet the unit ball around `x`.
  have hsub : range (fun i ↦ C (j i)) ⊆ {U ∈ 𝒰 | (U ∩ closedBall x (1 : ℝ≥0)).Nonempty} := by
    rintro _ ⟨i, rfl⟩
    refine ⟨(j i).property, ?_⟩
    rw [inter_comm]
    exact mem_closure_iff_nhds.1 (hx i) _ (closedBall_mem_nhds x (by simp))
  have := ((Subtype.val_injective.comp hj).encard_range.symm.trans_le
    (encard_le_encard hsub)).trans (hm x)
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at this
  exact Nat.le_of_succ_le_succ (mod_cast this)

/-! ### Euclidean spaces and lattices -/

/-- **The asymptotic dimension of a finite-dimensional real normed space** is its dimension. -/
@[simp]
theorem asdim_eq_finrank [FiniteDimensional ℝ E] : asdim E = finrank ℝ E := by
  refine le_antisymm ?_ ?_
  · have e : E ≃L[ℝ] (Fin (finrank ℝ E) → ℝ) := .ofFinrankEq (by simp)
    rw [e.quasiIsometric.asdim_eq]
    exact asdim_pi_le.trans (by simp [asdim_real])
  · obtain h | h := eq_or_ne (asdim E) ⊤
    · simp [h]
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h
      rw [← hm]
      exact_mod_cast (asdim_le_iff.1 hm.ge).finrank_le

/-- Finite-dimensional real normed spaces are quasi-isometric if and only if they have the same
dimension. -/
theorem quasiIsometric_iff_finrank_eq [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] :
    QuasiIsometric E F ↔ finrank ℝ E = finrank ℝ F :=
  ⟨fun h ↦ by simpa using h.asdim_eq, fun h ↦ (ContinuousLinearEquiv.ofFinrankEq h).quasiIsometric⟩

/-- **The asymptotic dimension of a lattice** `ι → ℤ`, with the supremum metric, is its rank. The
index type is a `Fintype`, not only `Finite`, because the supremum metric is defined from that
instance. -/
@[simp]
theorem asdim_pi_int {ι : Type*} [Fintype ι] : asdim (ι → ℤ) = Fintype.card ι := by
  have h : IsCoarseEquivalence fun (v : ι → ℤ) i ↦ (v i : ℝ) := by
    refine isCoarseEquivalence_iff.2 ⟨Isometry.isCoarseEmbedding
      (.piMap (fun _ ↦ Int.cast) fun _ ↦ Real.isometry_intCast), 1 / 2, fun y ↦ ?_⟩
    choose n hn using fun i ↦ exists_dist_intCast_le (y i)
    exact ⟨n, (dist_pi_le_iff (by norm_num)).2 hn⟩
  rw [h.asdim_eq, asdim_eq_finrank, finrank_fintype_fun_eq_card]

end Metric
