/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Metrizable.Basic
import TauCeti.Topology.MetricSpace.ContinuousRadius

/-!
# Neighbourhoods of the diagonal of a pseudometrizable space

In a pseudometrizable space `X`, every open neighbourhood `U` of the diagonal of `X × X` contains
the square `V ○ V` of another open neighbourhood `V` of the diagonal
(`TauCeti.exists_isOpen_diagonal_subset_forall_mem`). So the open neighbourhoods of the diagonal
are the basic entourages of a uniform structure, the *fine uniformity*, even though `U` may shrink
towards the diagonal at infinity. If `r` is a positive continuous function such that `U` contains
the ball of radius `r x` about each `(x, x)`, then `V = {(x, y) | d(x, y) < min (r x) (r y)}` works.
-/

public section

open Set

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X]

/-- Every open neighbourhood `U` of the diagonal of a pseudometrizable space contains the square of
another open neighbourhood `V` of the diagonal: if `(x, y)` and `(y, z)` lie in `V`, then `(x, z)`
lies in `U`. -/
theorem exists_isOpen_diagonal_subset_forall_mem {U : Set (X × X)} (hU : IsOpen U)
    (hdU : diagonal X ⊆ U) :
    ∃ V : Set (X × X), IsOpen V ∧ diagonal X ⊆ V ∧
      ∀ x y z, (x, y) ∈ V → (y, z) ∈ V → (x, z) ∈ U := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  obtain ⟨r, hrc, -, hr, hrU⟩ :=
    hU.exists_continuous_forall_dist_lt (G := fun x : X ↦ (x, x)) (by fun_prop)
  refine ⟨{p | dist p.1 p.2 < r p.1 ∧ dist p.1 p.2 < r p.2},
    (isOpen_lt continuous_dist (hrc.comp continuous_fst)).inter
      (isOpen_lt continuous_dist (hrc.comp continuous_snd)), ?_, fun x y z hxy hyz ↦ hrU y _ ?_⟩
  · rintro ⟨x, y⟩ (rfl : x = y)
    simpa using hr x (hdU (mem_diagonal x))
  · -- Both `x` and `z` are within `r y` of the middle point `y`.
    rw [Prod.dist_eq]
    exact max_lt hxy.2 (by simpa only [dist_comm] using hyz.1)

end TauCeti
