/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PathSpace.Moore.From

/-!
# Images of Moore paths from a basepoint

A continuous map `f : X → Y` sends a Moore path starting at `b` to a Moore path starting at `f b`
of the same length, continuously in the path (`TauCeti.MoorePathFrom.map`). This map of based path
spaces `P_b X → P_{f b} Y` intertwines the left actions of the Moore loops, concatenation in front,
through the induced map of Moore loop spaces `Ω_b X → Ω_{f b} Y`
(`TauCeti.MoorePathFrom.map_smul`). So pushing chains forward along it is semilinear over the
induced map of the chain algebras of the Moore loops, which is how a map of spaces acts on the
chains of their based path spaces as modules over the chains of their loop spaces.

## Main definitions

* `TauCeti.MoorePathFrom.map`: the image `P_b X → P_{f b} Y` of the Moore paths from `b`.

## Main results

* `TauCeti.MoorePathFrom.map_smul`: the image of a path commutes with the loops acting in front.
-/

public section

namespace TauCeti.MoorePathFrom

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {b : X}

/-- The image of a Moore path starting at `b` under a continuous map `f`: a Moore path starting at
`f b`, of the same length. -/
def map (f : C(X, Y)) : C(MoorePathFrom X b, MoorePathFrom Y (f b)) where
  toFun γ := ⟨γ.toMoorePath.map f, (MoorePath.source_map f _).trans (congrArg f γ.source)⟩
  continuous_toFun := ((MoorePath.continuous_map f).comp continuous_toMoorePath).subtype_mk _

@[simp]
theorem toMoorePath_map (f : C(X, Y)) (γ : MoorePathFrom X b) :
    (map f γ).toMoorePath = γ.toMoorePath.map f :=
  toMoorePath_eq_coe _

/-- The image of the constant path of length zero is the constant path of length zero. -/
@[simp]
theorem map_refl (f : C(X, Y)) : map f (refl X b) = refl Y (f b) :=
  ext (by simp)

/-- The image of a path commutes with the loops acting in front, through the induced map of Moore
loop spaces. -/
theorem map_smul (f : C(X, Y)) (ω : MooreLoopSpace X b) (γ : MoorePathFrom X b) :
    map f (ω • γ) = MooreLoopSpace.map f rfl ω • map f γ :=
  ext (by simp)

end TauCeti.MoorePathFrom
