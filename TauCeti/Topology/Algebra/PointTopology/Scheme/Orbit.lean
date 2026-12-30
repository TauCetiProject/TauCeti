/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Basic
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Functoriality
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# Orbits of rational points in the point topology

Let a group scheme `G` act on a scheme `X` over `Spec K`, for a topological ring `K` such that the
points `X(K)` carry the chart topology. The orbit map `g ↦ g • x` of a `K`-point `x` induces a map
`G(K) → X(K)` whose image is the orbit of `x` under the group `G(K)`. The orbits partition `X(K)`,
so if they are all open, then they are all closed as well.

Orbit maps that are smooth morphisms of schemes have open orbits over a complete nontrivially
normed field or a nonarchimedean local field, because smooth morphisms induce open maps on points.
This applies to a homogeneous space `G/N` with smooth `N`: there `G(K)` need not act transitively on
`(G/N)(K)`, but its orbits are open and closed.

## Main declarations

* `TauCeti.SchemePointTopology.range_map_orbitMap`: the image of the orbit map on `K`-points is the
  orbit under `G(K)`.
* `TauCeti.SchemePointTopology.isClosed_range_map_orbitMap`: if all orbits of `G(K)` on `X(K)` are
  open, then they are closed.

## References

* V. Platonov, A. Rapinchuk, *Algebraic Groups and Number Theory*, §3.1.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj TauCeti.SchemePointTopology

universe u

namespace TauCeti.SchemePointTopology

variable {K : Type u} [CommRing K] (G : Over (Spec (.of K))) {X : Over (Spec (.of K))}
  [GrpObj G] [ModObj G X]

/-- The image of the orbit map of `x` on `K`-points consists of the translates of `x` by the
`K`-points of the group. -/
theorem range_map_orbitMap (x : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    Set.range (map (R := K) (orbitMap G x).left (Over.w (orbitMap G x))) =
      {y | ∃ g : 𝟙_ (Over (Spec (.of K))) ⟶ G, (g • x).left = y.val} := by
  ext y
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨Over.homMk g.val (g.property.trans (by simp)), ?_⟩
    rw [← SchemeAction.left_comp_orbitMap_left, map_val]
    exact congrArg (· ≫ (orbitMap G x).left) (Over.homMk_left _ _)
  · rintro ⟨g, hg⟩
    refine ⟨⟨g.left, (Over.w g).trans (by simp)⟩, Subtype.ext ?_⟩
    rw [map_val, ← hg, ← SchemeAction.left_comp_orbitMap_left]

/-- If the orbits of `G(K)` on the `K`-points of `X` are all open, then they are all closed. -/
theorem isClosed_range_map_orbitMap [TopologicalSpace K]
    (h : ∀ y : 𝟙_ (Over (Spec (.of K))) ⟶ X,
      IsOpen (Set.range (map (R := K) (orbitMap G y).left (Over.w (orbitMap G y)))))
    (x : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    IsClosed (Set.range (map (R := K) (orbitMap G x).left (Over.w (orbitMap G x)))) := by
  let f : (𝟙_ (Over (Spec (.of K))) ⟶ X) ≃ Points (R := K) X.hom :=
    { toFun y := ⟨y.left, (Over.w y).trans (by simp)⟩
      invFun y := Over.homMk y.val (y.property.trans (by simp))
      left_inv _ := rfl
      right_inv _ := rfl }
  let : TopologicalSpace (𝟙_ (Over (Spec (.of K))) ⟶ X) := .induced f inferInstance
  let e := f.toHomeomorphOfIsInducing ⟨rfl⟩
  have key (y : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
      e ⁻¹' Set.range (map (R := K) (orbitMap G y).left (Over.w (orbitMap G y))) =
        MulAction.orbit (𝟙_ (Over (Spec (.of K))) ⟶ G) y := by
    rw [range_map_orbitMap]
    ext z
    exact exists_congr fun g ↦ ⟨fun hg ↦ Over.OverMorphism.ext hg, fun hg ↦ congrArg _ hg⟩
  rw [← e.isClosed_preimage, key]
  exact isClosed_orbit_of_forall_isOpen_orbit
    (fun y ↦ key y ▸ (h y).preimage e.continuous) x

end TauCeti.SchemePointTopology
