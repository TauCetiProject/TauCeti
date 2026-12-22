/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PathSpace.Moore.From

/-!
# Images of Moore paths from a basepoint

A continuous map `f : X → Y` with `f b = b'` sends a Moore path starting at `b` to a Moore path
starting at `b'` of the same length, continuously in the path (`TauCeti.MoorePathFrom.map`),
functorially in `f` (`TauCeti.MoorePathFrom.map_id`, `TauCeti.MoorePathFrom.map_comp`). This map
of based path spaces `P_b X → P_{b'} Y` intertwines the left actions of the Moore loops,
concatenation in front, through the induced map of Moore loop spaces `Ω_b X → Ω_{b'} Y`
(`TauCeti.MoorePathFrom.map_smul`). So pushing chains forward along it is semilinear over the
induced map of the chain algebras of the Moore loops, which is how a map of spaces acts on the
chains of their based path spaces as modules over the chains of their loop spaces.

## Main definitions

* `TauCeti.MoorePathFrom.map`: the image `P_b X → P_{b'} Y` of the Moore paths from `b`.

## Main results

* `TauCeti.MoorePathFrom.map_id`, `TauCeti.MoorePathFrom.map_comp`: functoriality.
* `TauCeti.MoorePathFrom.map_smul`: the image of a path commutes with the loops acting in front.
-/

public section

namespace TauCeti.MoorePathFrom

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {b : X} {b' : Y}

/-- The image of a Moore path starting at `b` under a continuous map `f` with `f b = b'`: a Moore
path starting at `b'`, of the same length. -/
def map (f : C(X, Y)) (hb : f b = b') : C(MoorePathFrom X b, MoorePathFrom Y b') where
  toFun γ := ⟨γ.toMoorePath.map f,
    (MoorePath.source_map f _).trans ((congrArg f γ.source).trans hb)⟩
  continuous_toFun := ((MoorePath.continuous_map f).comp continuous_toMoorePath).subtype_mk _

@[simp]
theorem toMoorePath_map (f : C(X, Y)) (hb : f b = b') (γ : MoorePathFrom X b) :
    (map f hb γ).toMoorePath = γ.toMoorePath.map f :=
  toMoorePath_eq_coe _

/-- The image of a path under the identity is the path. -/
@[simp]
theorem map_id (γ : MoorePathFrom X b) : map (.id X) (ContinuousMap.id_apply b) γ = γ :=
  ext ((toMoorePath_map _ _ γ).trans (MoorePath.map_id _))

/-- The image of a path under a composite is the image of the image. -/
theorem map_comp {Z : Type*} [TopologicalSpace Z] {b'' : Z} (g : C(Y, Z)) (f : C(X, Y))
    (hg : g b' = b'') (hf : f b = b') (γ : MoorePathFrom X b) :
    map (g.comp f) (by rw [ContinuousMap.comp_apply, hf, hg]) γ = map g hg (map f hf γ) :=
  ext (by simp [MoorePath.map_map])

/-- The image of the constant path of length zero is the constant path of length zero. -/
@[simp]
theorem map_refl (f : C(X, Y)) (hb : f b = b') : map f hb (refl X b) = refl Y b' :=
  ext (by simp [hb])

/-- The image of a path commutes with the loops acting in front, through the induced map of Moore
loop spaces. -/
theorem map_smul (f : C(X, Y)) (hb : f b = b') (ω : MooreLoopSpace X b) (γ : MoorePathFrom X b) :
    map f hb (ω • γ) = MooreLoopSpace.map f hb ω • map f hb γ :=
  ext (by simp)

end TauCeti.MoorePathFrom
