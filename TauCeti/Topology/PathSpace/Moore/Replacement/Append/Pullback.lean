/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PathSpace.Moore.Pullback
public import TauCeti.Topology.PathSpace.Moore.Replacement.Pullback

/-!
# Appending the paths of a pulled-back path fibration

Let `p : E → B` be a continuous map with Moore-path replacement `E' → B` and fibre `F'_b` over `b`,
and let `f : D → B` be any map. A point of the pullback `f^*P_b B` of the based path fibration
(`TauCeti.MoorePathPullback f b`) is a parameter `d` with a Moore path `δ` from `b` to `f d`. It
moves a point `(e, γ)` of `F'_b` to the point `(e, γ ⋆ δ)` of `E'` over `f d`, so to a point over
`d` of the homotopy pullback `f^*E' = D ×_B E'` (`TauCeti.MooreReplacementPullback p f`). This file
defines the resulting map

`F'_b × f^*P_b B → f^*E'`,  `((e, γ), (d, δ)) ↦ (d, (e, γ ⋆ δ))`

(`TauCeti.MooreReplacementPullback.appendFromMap`). It is balanced over the Moore loops at `b`,
which act on `F'_b` from behind and on `f^*P_b B` in front, so it induces a map from the chains on
`F'_b` tensored over the chains on the loops with those on `f^*P_b B` to the chains on the homotopy
pullback. Followed by the projection to `E'` it appends paths from `b`
(`TauCeti.MooreReplacement.Fiber.appendFromMap`), and it is natural in maps over `B`.

## Main definitions

* `TauCeti.MooreReplacementPullback.appendFromMap`: `((e, γ), (d, δ)) ↦ (d, (e, γ ⋆ δ))`.
* `TauCeti.MooreReplacementPullback.mapOver`: the map of homotopy pullbacks induced by a map over
  `B`.

## Main results

* `TauCeti.MooreReplacementPullback.appendFromMap_op_smul`: it is balanced over the loops at `b`.
* `TauCeti.MooreReplacementPullback.pullbackSnd_comp_appendFromMap`: its projection to `E'`.
* `TauCeti.MooreReplacementPullback.mapOver_comp_appendFromMap`: it is natural in maps over `B`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.1.
-/

public noncomputable section

open MulOpposite ContinuousMap

namespace TauCeti.MooreReplacementPullback

open MooreReplacement

variable {E E' B D : Type*} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace B]
  [TopologicalSpace D] {p : C(E, B)} {p' : C(E', B)} {f : C(D, B)} {b : B}

private theorem apply_point_eq_endpoint_appendFrom (x : Fiber p b) (y : MoorePathPullback f b) :
    f y.point = endpoint p (x.appendFrom (MoorePathPullback.toMoorePathFrom y)) := by
  rw [Fiber.endpoint_appendFrom, MoorePathPullback.toMoorePathFrom_toMoorePath,
    MoorePathPullback.target_path]

variable (p f b) in
/-- **Appending the paths of a pulled-back path fibration**: a point `(e, γ)` of the fibre over `b`
and a parameter `d` with a Moore path `δ` from `b` to `f d` give the point `(d, (e, γ ⋆ δ))` of the
homotopy pullback of `f` and `p`. -/
def appendFromMap : C(Fiber p b × MoorePathPullback f b, MooreReplacementPullback p f) where
  toFun z := ⟨(z.2.point, z.1.appendFrom (MoorePathPullback.toMoorePathFrom z.2)),
    apply_point_eq_endpoint_appendFrom z.1 z.2⟩
  continuous_toFun := ((MoorePathPullback.continuous_point.comp continuous_snd).prodMk
    (Fiber.continuous_appendFrom.comp (continuous_fst.prodMk
      ((map_continuous MoorePathPullback.toMoorePathFrom).comp continuous_snd)))).subtype_mk
        fun z ↦ apply_point_eq_endpoint_appendFrom z.1 z.2

@[simp]
theorem fst_appendFromMap (z : Fiber p b × MoorePathPullback f b) :
    (appendFromMap p f b z).fst = z.2.point :=
  (rfl)

@[simp]
theorem snd_appendFromMap (z : Fiber p b × MoorePathPullback f b) :
    (appendFromMap p f b z).snd = z.1.appendFrom (MoorePathPullback.toMoorePathFrom z.2) :=
  (rfl)

/-- Followed by the projection to the total space `E'` of the replacement, appending the paths of
the pulled-back path fibration is appending paths from `b`. -/
theorem pullbackSnd_comp_appendFromMap :
    (pullbackSnd f (endpoint p)).comp (appendFromMap p f b) =
      (Fiber.appendFromMap p b).comp
        ((ContinuousMap.id _).prodMap MoorePathPullback.toMoorePathFrom) :=
  ContinuousMap.ext fun z ↦ by simp

/-- **Appending is balanced over the loops at `b`**: a loop acting on the point of the fibre, or in
front of the path of the pulled-back path fibration, gives the same point. -/
theorem appendFromMap_op_smul (ω : MooreLoopSpace B b) (x : Fiber p b)
    (y : MoorePathPullback f b) :
    appendFromMap p f b (op ω • x, y) = appendFromMap p f b (x, ω • y) :=
  Function.Pullback.ext (by simp) (by simp [Fiber.act_appendFrom])

/-! ### Maps over the base -/

variable (f) in
/-- **The map of homotopy pullbacks induced by a map `h : E → E'` over `B`**:
`(d, (e, γ)) ↦ (d, (h e, γ))`. -/
def mapOver (h : C(E, E')) (hh : p'.comp h = p) :
    C(MooreReplacementPullback p f, MooreReplacementPullback p' f) :=
  mapPullbackSnd (⇑f) (MooreReplacement.mapOver h hh)
    (congrArg (⇑) (endpoint_comp_mapOver h hh))

@[simp]
theorem fst_mapOver (h : C(E, E')) (hh : p'.comp h = p) (y : MooreReplacementPullback p f) :
    (mapOver f h hh y).fst = y.fst :=
  congrArg Prod.fst (coe_mapPullbackSnd_apply _ _ _ y)

@[simp]
theorem snd_mapOver (h : C(E, E')) (hh : p'.comp h = p) (y : MooreReplacementPullback p f) :
    (mapOver f h hh y).snd = MooreReplacement.mapOver h hh y.snd :=
  congrArg Prod.snd (coe_mapPullbackSnd_apply _ _ _ y)

/-- **Appending is natural in maps over `B`**: for `h : E → E'` over `B`, appending after the map
of fibres induced by `h` is appending, followed by the map of homotopy pullbacks induced by `h`. -/
theorem mapOver_comp_appendFromMap (h : C(E, E')) (hh : p'.comp h = p) :
    (mapOver f h hh).comp (appendFromMap p f b) =
      (appendFromMap p' f b).comp ((Fiber.map h hh).prodMap (.id _)) :=
  ContinuousMap.ext fun z ↦ Function.Pullback.ext (by simp) <|
    MooreReplacement.ext (by simp) (by simp)

end TauCeti.MooreReplacementPullback
