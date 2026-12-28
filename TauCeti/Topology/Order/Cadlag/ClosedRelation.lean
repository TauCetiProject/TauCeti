/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Cadlag
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Extending relations between values of a right-continuous function

A right-continuous function from a linear order to a Hausdorff space is determined by its values on
a set `D` such that every time `t` is a limit of points of `D` in `[t, ∞)`. This condition,
`∀ t, t ∈ closure (D ∩ Ici t)`, is the one of Mathlib's
`exists_countable_subset_mem_closure_inter_Ici`, which provides such a countable set on every
second-countable order. For a dense set it says that `D` contains the points isolated on their right
(`Dense.mem_closure_inter_Ici_iff`, in `TauCeti.Topology.Order.LeftRight`).

Every closed relation between `f s` and `f t` that holds for all `s ≤ t` in `D` holds for all
`s ≤ t` (`IsRightContinuous.mk_mem_of_isClosed`). In particular, if the increments of a path `f` are
bounded by those of a real function `g` at the points of `D`, they are bounded everywhere
(`IsRightContinuous.dist_le_sub_of_forall_mem`), when `f` and `g` are right-continuous. The typical
application is to stochastic processes `f` and `g` with almost surely right-continuous paths, on a
time order that has a countable such set `D`: if for each pair `s ≤ t` the bound
`dist (f s) (f t) ≤ g t - g s` holds almost surely, then almost surely it holds for all pairs at
once.

## Provenance

`IsRightContinuous.dist_le_sub_of_forall_mem` generalises `norm_sub_le_of_forall_mem_denseSet` of
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Ito/Pathwise.lean` by Rémy Degenne.
-/

public section

open Filter Set
open scoped Topology

variable {ι : Type*} [LinearOrder ι] [TopologicalSpace ι] {D : Set ι}

namespace IsRightContinuous

variable [ClosedIciTopology ι]

/-- **Extension of a closed relation.** If a closed relation `R` holds between the values of a
right-continuous function at any two points `s ≤ t` of a set `D` that approximates every point from
the right, then it holds between its values at any two points `s ≤ t`. -/
theorem mk_mem_of_isClosed {X : Type*} [TopologicalSpace X] {f : ι → X} (hf : IsRightContinuous f)
    (hD : ∀ t, t ∈ closure (D ∩ Ici t)) {R : Set (X × X)} (hR : IsClosed R)
    (h : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → (f s, f t) ∈ R) {s t : ι} (hst : s ≤ t) :
    (f s, f t) ∈ R := by
  have hc (a : ι) : ContinuousWithinAt f (D ∩ Ici a) a :=
    (isRightContinuous_iff_continuousWithinAt_Ici.1 hf a).mono inter_subset_right
  -- First extend the relation in the second variable.
  have key (s : ι) (hs : s ∈ D) (t : ι) (hst : s ≤ t) : (f s, f t) ∈ R :=
    hR.closure_eq ▸ (continuousWithinAt_const.prodMk (hc t)).mem_closure (hD t)
      fun d hd ↦ h s hs d hd.1 (hst.trans hd.2)
  rcases hst.eq_or_lt with rfl | hlt
  · exact hR.closure_eq ▸ ((hc s).prodMk (hc s)).mem_closure (hD s)
      fun d hd ↦ h d hd.1 d hd.1 le_rfl
  · -- The points of `D` close to `s` are smaller than `t`.
    have hs : s ∈ closure (D ∩ Ici s ∩ Iio t) := isOpen_Iio.closure_inter ⟨hD s, hlt⟩
    exact hR.closure_eq ▸
      (((hc s).mono inter_subset_left).prodMk continuousWithinAt_const).mem_closure hs
        fun d hd ↦ key d hd.1.1 t (le_of_lt hd.2)

/-- **Extension of an increment bound.** If the increments of a right-continuous function `f` are
bounded by those of a right-continuous real function `g` at the points of a set `D` that
approximates every point from the right, then they are bounded everywhere. -/
theorem dist_le_sub_of_forall_mem {E : Type*} [PseudoMetricSpace E] {f : ι → E} {g : ι → ℝ}
    (hf : IsRightContinuous f) (hg : IsRightContinuous g) (hD : ∀ t, t ∈ closure (D ∩ Ici t))
    (h : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → dist (f s) (f t) ≤ g t - g s) {s t : ι} (hst : s ≤ t) :
    dist (f s) (f t) ≤ g t - g s :=
  mk_mem_of_isClosed (f := fun t ↦ (f t, g t)) (fun t ↦ (hf t).prodMk (hg t)) hD
    (R := {p | dist p.1.1 p.2.1 ≤ p.2.2 - p.1.2}) (isClosed_le (by fun_prop) (by fun_prop)) h hst

end IsRightContinuous
