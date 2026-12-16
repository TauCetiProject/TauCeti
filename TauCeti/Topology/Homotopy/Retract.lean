/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.Connected.PathConnected

/-!
# Retracts of simply connected spaces

If `i : Y → X` has a continuous left inverse `r : X → Y`, then `Y` is a retract of `X`.
A retract of a simply connected space is simply connected: paths in `X` retract to paths in `Y`,
and a nullhomotopy of the image of a loop in `X` retracts to a nullhomotopy of the loop.

The subset version is the form used when a compact piece of a simply connected manifold is
shown to be the image of a continuous retraction of the ambient manifold.

## Main results

* `TauCeti.simplyConnectedSpace_of_retraction`: a space with a continuous left inverse into a
  simply connected space is simply connected.
* `TauCeti.simplyConnectedSpace_of_retraction_subtype`: a subset that is the image of a continuous
  retraction of a simply connected space is simply connected.
-/

public section

open Set Topology

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **A retract of a simply connected space is simply connected.** Let `i : Y → X` and
`r : X → Y` be continuous with `r ∘ i = id`. If `X` is simply connected, then so is `Y`. -/
theorem simplyConnectedSpace_of_retraction [SimplyConnectedSpace X]
    {i : C(Y, X)} {r : C(X, Y)} (h : r.comp i = ContinuousMap.id Y) :
    SimplyConnectedSpace Y := by
  have hri (y : Y) : r (i y) = y := congrArg (fun f : C(Y, Y) ↦ f y) h
  have hpc : PathConnectedSpace Y :=
    { nonempty := by
        obtain ⟨x⟩ := (inferInstance : Nonempty X)
        exact ⟨r x⟩
      joined := fun y₁ y₂ ↦ by
        simpa only [hri] using
          (PathConnectedSpace.joined (i y₁) (i y₂)).map r.continuous }
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨hpc, fun y γ ↦ ?_⟩
  -- The image of the loop in `X` is nullhomotopic there; apply `r` to the nullhomotopy.
  have hnull : (γ.map i.continuous).Homotopic (Path.refl (i y)) :=
    SimplyConnectedSpace.paths_homotopic _ _
  have hmap := hnull.map r
  let e : y = r (i y) := (hri y).symm
  have hleft : ((γ.map i.continuous).map r.continuous).cast e e = γ := by
    ext t
    simpa only [Path.cast_coe, Path.map_coe, Function.comp_apply] using hri (γ t)
  have hright : ((Path.refl (i y)).map r.continuous).cast e e = Path.refl y := by
    ext t
    simpa only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.refl_apply] using hri y
  have hcast := hmap.pathCast e e
  rwa [hleft, hright] at hcast

/-- **A retract subset of a simply connected space is simply connected.** If `r : X → s` is
continuous and fixes every point of `s`, and `X` is simply connected, then `s` is simply
connected. -/
theorem simplyConnectedSpace_of_retraction_subtype [SimplyConnectedSpace X] {s : Set X}
    (r : C(X, s)) (hr : ∀ x : s, r x = x) : SimplyConnectedSpace s := by
  refine simplyConnectedSpace_of_retraction (i := ⟨Subtype.val, continuous_subtypeVal⟩) (r := r) ?_
  ext x
  exact congrArg Subtype.val (hr x)

end TauCeti
