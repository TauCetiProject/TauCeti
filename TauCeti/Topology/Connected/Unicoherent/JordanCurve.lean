/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Connected.Unicoherent.Basic
public import TauCeti.Topology.JordanCurve.Basic
import TauCeti.Topology.Arc.Separation

/-!
# Unicoherence of connected, locally path-connected Hausdorff spaces without Jordan curves

A connected, locally path-connected Hausdorff space that contains no Jordan curve is unicoherent.
The converse is false: the plane is unicoherent and contains Jordan curves.

No hypothesis can be dropped.

* A space with two points and the discrete topology is not connected.
* Join the ends of `[0, 1]` to the ends of the closed long ray `[0, ω₁]`. This compact, connected,
  locally connected Hausdorff space contains no Jordan curve and is not locally path-connected. It
  is not unicoherent, since `[0, 1]` and the closed long ray meet in two points.
* The interval `[-1, 1]` with two origins `0` and `0'` is connected, locally path-connected and
  contains no Jordan curve, and it is not Hausdorff. It is not unicoherent, since the closed
  connected sets `[-1, 0] ∪ {0'}` and `[0, 1] ∪ {0'}` cover it and meet in the two origins, which
  form a discrete subspace.
* The circle is not unicoherent.

## Main statements

* `TauCeti.UnicoherentSpace.of_forall_not_isJordanCurve`: a connected, locally path-connected
  Hausdorff space without Jordan curves is unicoherent.

## References

* S. B. Nadler, *Continuum Theory: An Introduction*, Dekker, 1992, 10.10 and 10.35, for compact
  metric spaces.

## Tags

unicoherent, Jordan curve, simple closed curve
-/

public section

namespace TauCeti

/-- A connected, locally path-connected Hausdorff space that contains no Jordan curve is
unicoherent. -/
theorem UnicoherentSpace.of_forall_not_isJordanCurve {X : Type*} [TopologicalSpace X] [T2Space X]
    [ConnectedSpace X] [LocallyPathConnectedSpace X] (h : ∀ C : Set X, ¬ IsJordanCurve C) :
    UnicoherentSpace X where
  isPreconnected_inter s t _ _ hs ht _ := by
    have : PathConnectedSpace X := .of_locallyPathConnectedSpace
    rw [← Set.sInter_pair]
    exact isPreconnected_sInter_of_existsUnique_isArcBetween (by simp [hs, ht]) fun x _ y _ hxy ↦
      (existsUnique_isArcBetween_iff h).2 ⟨PathConnectedSpace.joined x y, hxy⟩

end TauCeti
