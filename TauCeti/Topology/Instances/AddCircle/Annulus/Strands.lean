/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.UnitInterval

/-!
# Equally spaced strands in the standard annulus

The standard annulus is `UnitAddCircle × I`, where `I` is the unit interval. For nonzero `m`,
`TauCeti.annularStrands` starts at the `m` equally spaced marks `i / m` modulo one, and translates
each mark by `(k / m) * t` at height `t`. The strand starting at mark `i` ends at mark `i + k`
modulo `m` for any signed integer `k`. The family is a closed embedding and the individual
strands have pairwise disjoint ranges.

## References

* Google DeepMind's `formal-papers` PaperLib defines `TopologicalSpace.annulusArc`, a single
  spanning arc of signed integer winding. It is the `m = 1` case of the family above.
  [Annulus.lean](https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/GroupTheory/HyperbolicProjectionHierarchy/SurfaceTopology/Annulus.lean).
-/

public section

open Topology unitInterval

namespace TauCeti

variable (m : ℕ) [NeZero m] (k : ℤ)

/-- The family of strands in the standard annulus with `m` equally spaced marks and signed
terminal shift `k`. The first coordinate is the circle coordinate and the second is the height. -/
noncomputable def annularStrands (p : ZMod m × I) : UnitAddCircle × I :=
  (ZMod.toAddCircle p.1 + ↑(((k : ℝ) / m) * (p.2 : ℝ)), p.2)

/-- At height `t`, the strand with mark `i` has moved by `(k / m) * t` around the circle. -/
theorem annularStrands_apply (p : ZMod m × I) :
    annularStrands m k p = (ZMod.toAddCircle p.1 + ↑(((k : ℝ) / m) * (p.2 : ℝ)), p.2) := by
  simp only [annularStrands]

/-- The strand with mark `i` starts at that mark on the lower boundary. -/
@[simp]
theorem annularStrands_zero (i : ZMod m) :
    annularStrands m k (i, 0) = (ZMod.toAddCircle i, 0) := by
  simp [annularStrands]

/-- The strand with mark `i` ends at mark `i + k` on the upper boundary. -/
@[simp]
theorem annularStrands_one (i : ZMod m) :
    annularStrands m k (i, 1) = (ZMod.toAddCircle (i + (k : ZMod m)), 1) := by
  simp [annularStrands, map_add, ZMod.toAddCircle_intCast]

/-- The family of annular strands is a closed embedding. -/
theorem isClosedEmbedding_annularStrands : IsClosedEmbedding (annularStrands m k) := by
  have hmark : Continuous (ZMod.toAddCircle : ZMod m → UnitAddCircle) :=
    continuous_of_discreteTopology
  have hshift : Continuous fun t : I ↦ (↑(((k : ℝ) / m) * (t : ℝ)) : UnitAddCircle) :=
    (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_const.mul continuous_subtypeVal)
  apply Continuous.isClosedEmbedding
    (((hmark.comp continuous_fst).add (hshift.comp continuous_snd)).prodMk continuous_snd)
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  have ht : s = t := congrArg Prod.snd h
  subst t
  exact Prod.ext (ZMod.toAddCircle_injective m (add_right_cancel (congrArg Prod.fst h))) rfl

/-- Strands with distinct marks have disjoint ranges in the standard annulus. -/
theorem pairwise_disjoint_range_annularStrands :
    Pairwise fun i j : ZMod m ↦
      Disjoint (Set.range fun t ↦ annularStrands m k (i, t))
        (Set.range fun t ↦ annularStrands m k (j, t)) := by
  have hinj := (isClosedEmbedding_annularStrands m k).injective
  simpa only [Set.PairwiseDisjoint, Set.pairwise_univ, Set.image_univ] using
    (Set.pairwiseDisjoint_image_right_iff (f := fun i t ↦ annularStrands m k (i, t))
      (s := Set.univ) (t := Set.univ)
      (fun i _ ↦ hinj.comp (Prod.mk_right_injective i))).2 hinj.injOn

end TauCeti
