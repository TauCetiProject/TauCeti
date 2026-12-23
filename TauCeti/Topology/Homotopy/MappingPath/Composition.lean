/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.HomotopyPullback.Cartesian
import TauCeti.Topology.Homotopy.MappingPath.PathFibration

/-!
# Homotopy fibres of a composite

For maps `X → Y → Z`, the homotopy fibre of the composite over `z` is the homotopy
pullback of `X → Y` along the projection from the homotopy fibre of `Y → Z` over `z`.
Thus the induced map between the two homotopy fibres has the same homotopy fibres as
`X → Y` at the corresponding points. This gives the fibre sequence used to control
finiteness and truncation under composition.
-/

public section

namespace TauCeti.MappingPathFiber

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The homotopy fibre of `g ∘ f` over `z` is the homotopy pullback of `f` along
the projection from the homotopy fibre of `g` over `z`. -/
theorem isHomotopyCartesian_proj_comp (f : C(X, Y)) (g : C(Y, Z)) (z : Z) :
    IsHomotopyCartesian (proj_comp_map f (.id Z) (ContinuousMap.id_comp (g.comp f))
      (rfl : ContinuousMap.id Z z = z) (f' := g) (k' := z)) := by
  refine (isHomotopyCartesian_iff_forall_mappingPathFiber _).mpr fun x ↦ ?_
  -- Both strict fibres identify with the path space from g (f x) to z.
  let e := projFiberHomeomorphPath (g.comp f) z x
  let e' := projFiberHomeomorphPath g z (f x)
  have hp := (isHurewiczFibration_proj.{0} (g.comp f) z).isWeakHomotopyEquivalence_ofFiber x
  have hq := (isHurewiczFibration_proj.{0} g z).isWeakHomotopyEquivalence_ofFiber (f x)
  apply (hp.comp e.symm.isWeakHomotopyEquivalence).precomp_iff.mp
  refine Eq.mpr (congrArg ContinuousMap.IsWeakHomotopyEquivalence ?_)
    (hq.comp e'.symm.isWeakHomotopyEquivalence)
  ext γ : 1
  -- The path comparison uses an equality subtype for the strict fibre, while ofFiber
  -- uses the preimage of a singleton. Unfold membership when matching these rewrites.
  erw [ContinuousMap.comp_apply, ContinuousMap.comp_apply (ofFiber _ x),
    ContinuousMap.comp_apply (ofFiber _ (f x)), map_ofFiber]
  apply congrArg (ofFiber (proj g z) (f x))
  apply Subtype.ext
  apply Subtype.ext
  unfold e e'
  erw [map_val, Homeomorph.coe_toContinuousMap, Homeomorph.coe_toContinuousMap,
    projFiberHomeomorphPath_symm_val_val, projFiberHomeomorphPath_symm_val_val,
    ContinuousMap.id_comp]

end TauCeti.MappingPathFiber
