/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Neighbourhoods of the diagonal of a metrizable space

In a metrizable space `X`, every open neighbourhood `U` of the diagonal of `X × X` contains the
square `V ○ V` of another open neighbourhood `V` of the diagonal
(`TauCeti.exists_isOpen_diagonal_subset_forall_mem`). So the open neighbourhoods of the diagonal
are the basic entourages of a uniform structure, the *fine uniformity*, even though `U` may shrink
towards the diagonal at infinity. If `r x` is the distance of `(x, x)` to the complement of `U`,
then `r` is `1`-Lipschitz, and `V = {(x, y) | d(x, y) < r x / 3}` works.
-/

public section

open Set

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]

/-- Every open neighbourhood `U` of the diagonal of a metrizable space contains the square of
another open neighbourhood `V` of the diagonal: if `(x, y)` and `(y, z)` lie in `V`, then `(x, z)`
lies in `U`. -/
theorem exists_isOpen_diagonal_subset_forall_mem {U : Set (X × X)} (hU : IsOpen U)
    (hdU : diagonal X ⊆ U) :
    ∃ V : Set (X × X), IsOpen V ∧ diagonal X ⊆ V ∧
      ∀ x y z, (x, y) ∈ V → (y, z) ∈ V → (x, z) ∈ U := by
  let := TopologicalSpace.metrizableSpaceMetric X
  obtain hUc | hUc := Uᶜ.eq_empty_or_nonempty
  · exact ⟨univ, isOpen_univ, subset_univ _, fun x y z _ _ ↦ by simp [compl_empty_iff.1 hUc]⟩
  let r : X → ℝ := fun x ↦ Metric.infDist (x, x) Uᶜ
  have hr (x : X) : 0 < r x :=
    (hU.isClosed_compl.notMem_iff_infDist_pos hUc).1 (not_not_intro (hdU (mem_diagonal x)))
  have hrc : Continuous r :=
    (Metric.continuous_infDist_pt _).comp (continuous_id.prodMk continuous_id)
  -- `r` is `1`-Lipschitz, and the `r x`-ball about `x` lies in the fibre of `U`.
  have hrl (x y : X) : r y ≤ r x + dist x y := by
    refine (Metric.infDist_le_infDist_add_dist (y := (x, x))).trans_eq ?_
    rw [Prod.dist_eq, max_self, dist_comm]
  have hrU (x y : X) (h : dist x y < r x) : (x, y) ∈ U := by
    by_contra hxy
    refine (Metric.infDist_le_dist_of_mem (x := (x, x)) (mem_compl hxy)).not_gt ?_
    simpa [Prod.dist_eq] using h
  refine ⟨{p | dist p.1 p.2 < r p.1 / 3}, isOpen_lt continuous_dist
    ((hrc.comp continuous_fst).div_const 3), ?_, fun x y z hxy hyz ↦ hrU x z ?_⟩
  · rintro ⟨x, y⟩ (rfl : x = y)
    simpa using hr x
  · simp only [mem_ofPred_eq] at hxy hyz
    linarith [dist_triangle x y z, hrl x y, hr x]

end TauCeti
