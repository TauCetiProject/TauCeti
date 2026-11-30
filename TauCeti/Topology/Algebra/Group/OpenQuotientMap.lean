/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Maps.OpenQuotient

/-!
# Split surjections of topological groups are open quotient maps

Let `f : G →* H` be a continuous homomorphism of groups with a continuous homomorphic right
inverse `s : H →* G`, where multiplication on `G` is continuous. Then `f` is an open quotient map.
Through `x ∈ G`, the map `y ↦ x * (s (f x))⁻¹ * s y` is a continuous section of `f` taking `f x` to
`x`, so `IsOpenMap.of_sections` applies.

This is used for split surjections of topological rings, such as the multiplication map
`B ⊗̂_A B → B` of a completed tensor product, which is split by either coprojection.

## Main results

* `MonoidHom.isOpenQuotientMap_of_rightInverse`: a continuous group homomorphism with a continuous
  homomorphic right inverse is an open quotient map.
* `AddMonoidHom.isOpenQuotientMap_of_rightInverse`: the additive version.
-/

public section

namespace MonoidHom

/-- A continuous group homomorphism `f` with a continuous homomorphic right inverse `s` is an open
quotient map: through every point `x` of the source, `y ↦ x * (s (f x))⁻¹ * s y` is a continuous
section of `f`. -/
@[to_additive /-- A continuous additive group homomorphism `f` with a continuous additive right
inverse `s` is an open quotient map: through every point `x` of the source,
`y ↦ x - s (f x) + s y` is a continuous section of `f`. -/]
theorem isOpenQuotientMap_of_rightInverse {G H : Type*} [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] [ContinuousMul G] (f : G →* H) (s : H →* G) (hf : Continuous f)
    (hs : Continuous s) (h : Function.RightInverse s f) : IsOpenQuotientMap f :=
  ⟨h.surjective, hf, IsOpenMap.of_sections fun x ↦
    ⟨fun y ↦ x * (s (f x))⁻¹ * s y, (continuous_const.mul hs).continuousAt,
      by simp, fun y ↦ by simp [h y, h (f x)]⟩⟩

end MonoidHom
