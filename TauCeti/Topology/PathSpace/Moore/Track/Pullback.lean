/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PathSpace.Moore.Replacement.Append.Pullback
public import TauCeti.Topology.PathSpace.Moore.Track

/-!
# Maps of pulled-back path fibrations along a homotopy

Let `φ : D → D'` be a map between parameter spaces with maps `θ₀ : D → B` and `θ : D' → B`, and let
`H` be a homotopy from `θ₀` to `θ ∘ φ`. Appending the track of `H` at the parameter carries paths
ending at `θ₀ d` to paths ending at `θ (φ d)`, so it covers `φ` on the two pullbacks of path
fibrations attached to `θ₀` and `θ`:

* on the pullbacks of the based path fibration, `(d, δ) ↦ (φ d, δ ⋆ H_d)`
  (`TauCeti.MoorePathPullback.mapTrack`), a map equivariant for the Moore loops at the base point;
* on the homotopy pullbacks with a map `p : E → B`, `(d, (e, γ)) ↦ (φ d, (e, γ ⋆ H_d))`
  (`TauCeti.MooreReplacementPullback.mapTrack`).

The two are compatible with appending the paths of the first to the fibre of `p`
(`TauCeti.MooreReplacementPullback.mapTrack_comp_appendFromMap`), and the second commutes with the
maps induced by maps over `B` (`TauCeti.MooreReplacementPullback.mapOver_comp_mapTrack`). When `θ₀ =
θ ∘ φ` and `H` is constant the second is, up to homotopy, the evident map of pullbacks; in general
it is the map which `φ` and `H` induce on homotopy pullbacks.

## Main definitions

* `TauCeti.MoorePathPullback.mapTrack`: the map of pulled-back based path fibrations.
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

namespace MoorePathPullback

variable {b : B}

private theorem target_path_eq_source_mooreTrack (H : θ₀.Homotopy (θ.comp φ))
    (x : MoorePathPullback θ₀ b) : x.path.target = (H.mooreTrack x.point).source := by simp

private theorem source_path_trans_mooreTrack (H : θ₀.Homotopy (θ.comp φ))
    (x : MoorePathPullback θ₀ b) :
    (x.path.trans (H.mooreTrack x.point) (target_path_eq_source_mooreTrack H x)).source = b := by
  simp

private theorem target_path_trans_mooreTrack (H : θ₀.Homotopy (θ.comp φ))
    (x : MoorePathPullback θ₀ b) :
    (MoorePathFrom.toMoorePath (b := b) ⟨x.path.trans (H.mooreTrack x.point)
      (target_path_eq_source_mooreTrack H x), source_path_trans_mooreTrack H x⟩).target =
        θ (φ x.point) := by
  simp

/-- **The map of pulled-back based path fibrations along a homotopy** `H` from `θ₀` to `θ ∘ φ`:
`(d, δ) ↦ (φ d, δ ⋆ H_d)`, where `H_d` is the track of `H` at `d`. -/
def mapTrack (H : θ₀.Homotopy (θ.comp φ)) : C(MoorePathPullback θ₀ b, MoorePathPullback θ b) where
  toFun x := ⟨(φ x.point, ⟨x.path.trans (H.mooreTrack x.point) _,
    source_path_trans_mooreTrack H x⟩), target_path_trans_mooreTrack H x⟩
  continuous_toFun := ((φ.continuous.comp continuous_point).prodMk
    ((continuous_path.moorePath_trans ((map_continuous _).comp continuous_point) _).subtype_mk
      _)).subtype_mk (target_path_trans_mooreTrack H)

@[simp]
theorem point_mapTrack (H : θ₀.Homotopy (θ.comp φ)) (x : MoorePathPullback θ₀ b) :
    (mapTrack H x).point = φ x.point :=
  point_mk _ _ _

@[simp]
theorem path_mapTrack (H : θ₀.Homotopy (θ.comp φ)) (x : MoorePathPullback θ₀ b) :
    (mapTrack H x).path = x.path.trans (H.mooreTrack x.point) (by simp) :=
  (path_mk _ _ _).trans (MoorePathFrom.toMoorePath_mk _ _)

/-- Appending the track of a homotopy commutes with the action of the Moore loops at the base point,
which puts loops in front. -/
theorem mapTrack_smul (H : θ₀.Homotopy (θ.comp φ)) (ω : MooreLoopSpace B b)
    (x : MoorePathPullback θ₀ b) : mapTrack H (ω • x) = ω • mapTrack H x :=
  ext (by simp) (by simp [MoorePath.trans_assoc])

end MoorePathPullback

namespace MooreReplacementPullback

open MooreReplacement

variable {E : Type*} [TopologicalSpace E]

private theorem target_path_snd_eq_source_mooreTrack {p : C(E, B)} (H : θ₀.Homotopy (θ.comp φ))
    (y : MooreReplacementPullback p θ₀) :
    y.snd.path.target = (H.mooreTrack y.fst).source := by simp

private theorem source_path_snd_trans_mooreTrack {p : C(E, B)} (H : θ₀.Homotopy (θ.comp φ))
    (y : MooreReplacementPullback p θ₀) : (y.snd.path.trans (H.mooreTrack y.fst)
      (target_path_snd_eq_source_mooreTrack H y)).source = p y.snd.point := by simp

private theorem apply_fst_eq_endpoint_mk {p : C(E, B)} (H : θ₀.Homotopy (θ.comp φ))
    (y : MooreReplacementPullback p θ₀) :
    θ (φ y.fst) = endpoint p (mk y.snd.point (y.snd.path.trans (H.mooreTrack y.fst)
      (target_path_snd_eq_source_mooreTrack H y)) (source_path_snd_trans_mooreTrack H y)) := by
  simp

/-- **The map of homotopy pullbacks along a homotopy** `H` from `θ₀` to `θ ∘ φ`, for a map
`p : E → B`: `(d, (e, γ)) ↦ (φ d, (e, γ ⋆ H_d))`, where `H_d` is the track of `H` at `d`. -/
def mapTrack (p : C(E, B)) (H : θ₀.Homotopy (θ.comp φ)) :
    C(MooreReplacementPullback p θ₀, MooreReplacementPullback p θ) where
  toFun y := ⟨(φ y.fst, mk y.snd.point (y.snd.path.trans (H.mooreTrack y.fst) _)
    (source_path_snd_trans_mooreTrack H y)), apply_fst_eq_endpoint_mk H y⟩
  continuous_toFun := ((φ.continuous.comp Pullback.continuous_fst).prodMk
    (continuous_mk (MooreReplacement.continuous_point.comp Pullback.continuous_snd)
      ((continuous_path.comp Pullback.continuous_snd).moorePath_trans
        ((map_continuous _).comp Pullback.continuous_fst) _) _)).subtype_mk
          (apply_fst_eq_endpoint_mk H)

@[simp]
theorem fst_mapTrack (p : C(E, B)) (H : θ₀.Homotopy (θ.comp φ))
    (y : MooreReplacementPullback p θ₀) :
    (mapTrack p H y).fst = φ y.fst :=
  (rfl)

@[simp]
theorem snd_mapTrack (p : C(E, B)) (H : θ₀.Homotopy (θ.comp φ))
    (y : MooreReplacementPullback p θ₀) :
    (mapTrack p H y).snd =
      mk y.snd.point (y.snd.path.trans (H.mooreTrack y.fst) (by simp)) (by simp) :=
  (rfl)

/-- **Appending paths and then the track is appending paths extended by the track**: the map of
homotopy pullbacks along `H` and the map of pulled-back based path fibrations along `H` correspond
under appending paths to the points of the fibre of `p`. -/
theorem mapTrack_comp_appendFromMap (p : C(E, B)) (H : θ₀.Homotopy (θ.comp φ)) (b : B) :
    (mapTrack p H).comp (appendFromMap p θ₀ b) =
      (appendFromMap p θ b).comp ((ContinuousMap.id _).prodMap (MoorePathPullback.mapTrack H)) :=
  ContinuousMap.ext fun z ↦ Pullback.ext (by simp) <| MooreReplacement.ext (by simp) <| by
    simp [MoorePath.trans_assoc]

/-- **The map of homotopy pullbacks along a homotopy is natural in maps over `B`**: it commutes with
the maps induced by a map `h : E → E'` over `B`. -/
theorem mapOver_comp_mapTrack {E' : Type*} [TopologicalSpace E'] {p : C(E, B)} {p' : C(E', B)}
    (h : C(E, E')) (hh : p'.comp h = p) (H : θ₀.Homotopy (θ.comp φ)) :
    (mapOver θ h hh).comp (mapTrack p H) = (mapTrack p' H).comp (mapOver θ₀ h hh) :=
  ContinuousMap.ext fun _ ↦ Pullback.ext (by simp) <| MooreReplacement.ext (by simp) (by simp)

end MooreReplacementPullback

end TauCeti
