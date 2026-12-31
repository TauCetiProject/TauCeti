/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PathSpace.Moore.Replacement.Append.Pullback
public import TauCeti.Topology.PathSpace.Moore.Replacement.Point

/-!
# The homotopy pullback of the inclusion of a point

Let `θ : D → B` be a map and `b` a point of `B`. The pullback along `θ` of the Moore-path
replacement of the inclusion `{b} → B` consists of the points `d` of `D` with a Moore path from `b`
to `θ d`. It is therefore the pullback along `θ` of the based path fibration `P_b B → B`
(`TauCeti.MooreReplacementPullback.homeomorphMoorePathPullback`). Under this identification,
appending paths to the points of the fibre over `b`, which are the Moore loops at `b`, is the action
of these loops (`TauCeti.MooreReplacementPullback.homeomorphMoorePathPullback_appendFromMap`).

## Main definitions

* `TauCeti.MooreReplacementPullback.homeomorphMoorePathPullback`: the homotopy pullback of the
  inclusion of a point is the pullback of the based path fibration.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7.
-/

public section

noncomputable section

namespace TauCeti

open MooreReplacement

namespace MooreReplacementPullback

variable {D B : Type*} [TopologicalSpace D] [TopologicalSpace B] (θ : C(D, B)) (b : B)

/-- **The homotopy pullback of the inclusion of a point is the pulled-back path fibration**: for
`θ : D → B`, a point of the pullback along `θ` of the Moore-path replacement of the inclusion of `b`
is a point `d` of `D` with a Moore path from `b` to `θ d`. -/
def homeomorphMoorePathPullback :
    MooreReplacementPullback (ContinuousMap.subtypeVal ({b} : Set B)) θ ≃ₜ
      MoorePathPullback θ b :=
  ((Homeomorph.refl D).prodCongr (homeomorphPathsFromSingleton b)).subtype fun z ↦ by
    simp [MooreReplacement.endpoint_apply, eq_comm]

variable {θ b}

/-- The underlying pair of the image of a point under the homeomorphism: its point of `D`, with its
Moore path read as a Moore path from `b`. -/
private theorem val_homeomorphMoorePathPullback
    (y : MooreReplacementPullback (ContinuousMap.subtypeVal ({b} : Set B)) θ) :
    (homeomorphMoorePathPullback θ b y).val = (y.fst, homeomorphPathsFromSingleton b y.snd) :=
  -- `Homeomorph.subtype` keeps the underlying pair, on which `Homeomorph.prodCongr` acts
  -- componentwise, by the identity on `D` and by `homeomorphPathsFromSingleton b` on the path.
  (rfl)

@[simp]
theorem point_homeomorphMoorePathPullback
    (y : MooreReplacementPullback (ContinuousMap.subtypeVal ({b} : Set B)) θ) :
    (homeomorphMoorePathPullback θ b y).point = y.fst := by
  rw [MoorePathPullback.point_def, val_homeomorphMoorePathPullback]

@[simp]
theorem path_homeomorphMoorePathPullback
    (y : MooreReplacementPullback (ContinuousMap.subtypeVal ({b} : Set B)) θ) :
    (homeomorphMoorePathPullback θ b y).path = y.snd.path := by
  rw [← MoorePathPullback.toMoorePathFrom_toMoorePath, MoorePathPullback.toMoorePathFrom_apply,
    val_homeomorphMoorePathPullback]
  exact toMoorePath_homeomorphPathsFromSingleton _

/-- The inverse of the homeomorphism keeps the point of `D`. -/
@[simp]
theorem fst_homeomorphMoorePathPullback_symm (x : MoorePathPullback θ b) :
    ((homeomorphMoorePathPullback θ b).symm x).fst = x.point := by
  rw [← point_homeomorphMoorePathPullback, Homeomorph.apply_symm_apply]

/-- The inverse of the homeomorphism keeps the Moore path. -/
@[simp]
theorem path_snd_homeomorphMoorePathPullback_symm (x : MoorePathPullback θ b) :
    ((homeomorphMoorePathPullback θ b).symm x).snd.path = x.path := by
  rw [← path_homeomorphMoorePathPullback, Homeomorph.apply_symm_apply]

/-- A point of the fibre over `b` of the Moore-path replacement of the inclusion of `b` is a Moore
loop at `b`, and appending a path to it is the action of the loop on the path. -/
theorem homeomorphMoorePathPullback_appendFromMap (ω : MooreLoopSpace B b)
    (y : MoorePathPullback θ b) :
    homeomorphMoorePathPullback θ b (appendFromMap (ContinuousMap.subtypeVal {b}) θ b
      ((Fiber.homeomorphPathsBetween b b).symm (MoorePathBetween.loopHomeomorph b ω), y)) =
        ω • y :=
  MoorePathPullback.ext (by simp) (by simp)

end MooreReplacementPullback

end TauCeti
