/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PathSpace.Moore.OverMap.Pullback

/-!
# Maps of homotopy pullbacks along a homotopy

Let `φ : D → D'` be a map between parameter spaces with maps `θ₀ : D → B` and `θ : D' → B`, and let
`H` be a homotopy from `θ₀` to `θ ∘ φ`. Appending the track of `H` at the parameter carries paths
ending at `θ₀ d` to paths ending at `θ (φ d)`, so it covers `φ` on the two pullbacks of path
fibrations attached to `θ₀` and `θ`:

* on the pullbacks of the based path fibration, `(d, δ) ↦ (φ d, δ ⋆ H_d)`
  (`TauCeti.MooreOverMap.pathMap` for `TauCeti.MooreOverMap.ofHomotopy φ H`), a map equivariant for
  the Moore loops at the base point;
* on the homotopy pullbacks with a map `p : E → B`, `(d, (e, γ)) ↦ (φ d, (e, γ ⋆ H_d))`
  (`TauCeti.MooreReplacementPullback.mapTrack`).

The two are compatible with appending the paths of the first to the fibre of `p`
(`TauCeti.MooreReplacementPullback.mapTrack_comp_appendFromMap`). When `θ₀ = θ ∘ φ` and `H` is
constant the second is, up to homotopy, the evident map of pullbacks; in general it is the map
which `φ` and `H` induce on homotopy pullbacks.

## Main definitions

* `TauCeti.MooreReplacementPullback.mapTrack`: the map of homotopy pullbacks.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6 and 7.
-/

public noncomputable section

open Function

namespace TauCeti

variable {D D' B : Type*} [TopologicalSpace D] [TopologicalSpace D'] [TopologicalSpace B]
  {θ₀ : C(D, B)} {θ : C(D', B)} {φ : C(D, D')}

namespace MooreReplacementPullback

open MooreReplacement

variable {E : Type*} [TopologicalSpace E]

/-- **The map of homotopy pullbacks along a homotopy** `H` from `θ₀` to `θ ∘ φ`, for a map
`p : E → B`: `(d, (e, γ)) ↦ (φ d, (e, γ ⋆ H_d))`, where `H_d` is the track of `H` at `d`. -/
def mapTrack (p : C(E, B)) (H : θ₀.Homotopy (θ.comp φ)) :
    C(MooreReplacementPullback p θ₀, MooreReplacementPullback p θ) :=
  (MooreOverMap.ofHomotopy φ H).replacementPullbackMap p

/-- The map of homotopy pullbacks along `H` is the one of the map over `B` up to Moore paths given
by `φ` and the tracks of `H`. -/
theorem mapTrack_def (p : C(E, B)) (H : θ₀.Homotopy (θ.comp φ)) :
    mapTrack p H = (MooreOverMap.ofHomotopy φ H).replacementPullbackMap p :=
  (rfl)

@[simp]
theorem fst_mapTrack (p : C(E, B)) (H : θ₀.Homotopy (θ.comp φ))
    (y : MooreReplacementPullback p θ₀) :
    (mapTrack p H y).fst = φ y.fst := by
  simp [mapTrack]

@[simp]
theorem snd_mapTrack (p : C(E, B)) (H : θ₀.Homotopy (θ.comp φ))
    (y : MooreReplacementPullback p θ₀) :
    (mapTrack p H y).snd =
      mk y.snd.point (y.snd.path.trans (H.mooreTrack y.fst) (by simp)) (by simp) := by
  simp [mapTrack]

/-- **Appending paths and then the track is appending paths extended by the track**: the map of
homotopy pullbacks along `H` and the map of pulled-back based path fibrations along `H` correspond
under appending paths to the points of the fibre of `p`. -/
theorem mapTrack_comp_appendFromMap (p : C(E, B)) (H : θ₀.Homotopy (θ.comp φ)) (b : B) :
    (mapTrack p H).comp (appendFromMap p θ₀ b) =
      (appendFromMap p θ b).comp
        ((ContinuousMap.id _).prodMap ((MooreOverMap.ofHomotopy φ H).pathMap b)) :=
  ContinuousMap.ext fun z ↦ Pullback.ext (by simp) <| MooreReplacement.ext (by simp) <| by
    simp [MoorePath.trans_assoc]

end MooreReplacementPullback

end TauCeti
