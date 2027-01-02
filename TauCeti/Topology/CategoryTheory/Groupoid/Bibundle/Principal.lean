/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Constructions
public import TauCeti.CategoryTheory.Groupoid.Bibundle

/-!
# Principal groupoid actions with continuous division map

Let a groupoid `C` act on `p : X → C`, principally over `a : X → B`
(`TauCeti.GroupoidAction.IsPrincipal p a`), and on `q : Y → C`. Let the total arrows of `C` and the
spaces `X` and `Y` carry topologies for which the division map `(x, x') ↦ x⁻¹ x'` of the principal
action and the action on `Y` are continuous. Then the arrow carrying `x` to `x'` acts on `y`
continuously in `x`, `x'` and `y`.

## Main results

* `TauCeti.GroupoidAction.IsPrincipal.continuous_act_div`: acting by the division map on a
  continuous family of points is continuous.
-/

public section

open CategoryTheory

namespace TauCeti

namespace GroupoidAction

namespace IsPrincipal

/-- For continuous families of points `x w` and `x' w` with the same image under `a`, the arrow
carrying `x w` to `x' w` acts continuously on a continuous family of points `y w`. -/
theorem continuous_act_div {C X B Y W : Type*} [Category C] [TopologicalSpace (Quiver.Total C)]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W] {p : X → C} {q : Y → C}
    [GroupoidAction C p] [GroupoidAction C q] {a : X → B} (hP : IsPrincipal p a)
    (hdiv : Continuous fun z : {z : X × X // a z.1 = a z.2} ↦ hP.div z.property)
    (hact : Continuous fun w : {w : Quiver.Total C × Y // w.1.left = q w.2} ↦
      act w.val.1 w.val.2 w.property)
    {x x' : W → X} {y : W → Y} (hx : Continuous x) (hx' : Continuous x') (hy : Continuous y)
    (h : ∀ w, a (x w) = a (x' w)) (hxy : ∀ w, p (x w) = q (y w)) :
    Continuous fun w ↦ act (hP.div (h w)) (y w) ((hP.div_left (h w)).trans (hxy w)) :=
  hact.comp (f := fun w ↦ ⟨(hP.div (h w), y w), (hP.div_left (h w)).trans (hxy w)⟩)
    (((hdiv.comp (f := fun w ↦ ⟨(x w, x' w), h w⟩) ((hx.prodMk hx').subtype_mk _)).prodMk
      hy).subtype_mk _)

end IsPrincipal

end GroupoidAction

end TauCeti
