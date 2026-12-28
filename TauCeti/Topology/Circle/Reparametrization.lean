/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Circle.FreeLoop

import TauCeti.AlgebraicTopology.UniversalCover.Circle.FreeLoop.Basic
import TauCeti.Topology.Circle.Lift
import TauCeti.Topology.Homotopy.Homotopic.Rel
import TauCeti.Topology.Homotopy.Homotopic.With
import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic

/-!
# Homotopic reparametrization by circle degree

For maps with circle-parametrized domains and a target homotopy equivalent to the circle,
project both maps to circle self-maps. When their degrees agree up to sign, use the identity
or circle inversion to make their degrees agree. The classification of circle maps by degree
then gives a free homotopy, which transports back to the original maps.

## Main declaration

* `ContinuousMap.HomotopyEquiv.exists_homotopic_circle_reparametrization` gives a homeomorphism
  between the original domains and a homotopy after reparametrization.
-/

public section

universe u v w

namespace ContinuousMap

private theorem exists_circle_reparametrization {f g : C(Circle, Circle)}
    (hd : f.circleDegree = g.circleDegree ∨ f.circleDegree = -g.circleDegree) :
    ∃ r : Circle ≃ₜ Circle, f.Homotopic (g.comp r.toContinuousMap) := by
  rcases hd with hd | hd
  · refine ⟨Homeomorph.refl Circle, ?_⟩
    simpa only [Homeomorph.toContinuousMap_refl, comp_id] using
      (homotopic_iff_joined.mpr (Circle.joined_iff_circleDegree_eq.mpr hd))
  · refine ⟨Homeomorph.inv Circle,
      homotopic_iff_joined.mpr (Circle.joined_iff_circleDegree_eq.mpr ?_)⟩
    rw [circleDegree_comp, circleDegree_inv, mul_neg_one]
    exact hd

/-- Let `e` be a homotopy equivalence from the target to the circle, and `p` and `q` circle
parametrizations of the domains of `f` and `g`. If the projected circle degrees agree up to sign,
there is a homeomorphism `r` between the original domains such that `f` and `g ∘ r`
are homotopic. -/
theorem HomotopyEquiv.exists_homotopic_circle_reparametrization
    {U : Type u} {L : Type v} {J : Type w}
    [TopologicalSpace U] [TopologicalSpace L] [TopologicalSpace J]
    (e : U ≃ₕ Circle) (p : Circle ≃ₜ L) (q : Circle ≃ₜ J) (f : C(L, U)) (g : C(J, U))
    (hd : (e.toFun.comp (f.comp p.toContinuousMap)).circleDegree =
        (e.toFun.comp (g.comp q.toContinuousMap)).circleDegree ∨
      (e.toFun.comp (f.comp p.toContinuousMap)).circleDegree =
        -(e.toFun.comp (g.comp q.toContinuousMap)).circleDegree) :
    ∃ r : L ≃ₜ J, f.Homotopic (g.comp r.toContinuousMap) := by
  let F := e.toFun.comp (f.comp p.toContinuousMap)
  let G := e.toFun.comp (g.comp q.toContinuousMap)
  obtain ⟨r, hr⟩ := exists_circle_reparametrization (f := F) (g := G) hd
  have h : (f.comp p.toContinuousMap).Homotopic
      ((g.comp q.toContinuousMap).comp r.toContinuousMap) := by
    apply e.comp_homotopic_comp_iff.mp
    simpa only [F, G, comp_assoc] using hr
  refine ⟨p.symm.trans (r.trans q), (homotopic_comp_homeomorph_iff p).mp ?_⟩
  simpa only [Homeomorph.toContinuousMap_trans, comp_assoc, Homeomorph.symm_comp_toContinuousMap,
    comp_id] using h

end ContinuousMap
