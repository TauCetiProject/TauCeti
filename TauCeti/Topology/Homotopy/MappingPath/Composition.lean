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

-- Convert the equality subtype in the path homeomorphism to the preimage used by ofFiber.
private def pathToProjFiber (f : C(X, Y)) (k : Y) (x : X) :
    Path (f x) k ≃ₜ (proj f k ⁻¹' {x}) :=
  (projFiberHomeomorphPath f k x).symm.trans <|
    (Homeomorph.refl _).subtype fun _ ↦ by
      simp only [Homeomorph.refl_apply, id_eq, Set.mem_preimage, Set.mem_singleton_iff]

private theorem pathToProjFiber_val_val (f : C(X, Y)) (k : Y) (x : X) (γ : Path (f x) k) :
    (pathToProjFiber f k x γ).val.val = (x, γ.toContinuousMap) := by
  simp only [pathToProjFiber, Homeomorph.trans_apply, Homeomorph.subtype_apply_coe,
    Homeomorph.refl_apply, id_eq, projFiberHomeomorphPath_symm_val_val]

private def pathToProjHomotopyFiber (f : C(X, Y)) (k : Y) (x : X) :
    C(Path (f x) k, MappingPathFiber (proj f k) x) :=
  (ofFiber (proj f k) x).comp (pathToProjFiber f k x).toContinuousMap

private theorem isWeakHomotopyEquivalence_pathToProjHomotopyFiber
    (f : C(X, Y)) (k : Y) (x : X) :
    (pathToProjHomotopyFiber f k x).IsWeakHomotopyEquivalence :=
  ((isHurewiczFibration_proj.{0} f k).isWeakHomotopyEquivalence_ofFiber x).comp
    (pathToProjFiber f k x).isWeakHomotopyEquivalence

private theorem map_comp_pathToProjHomotopyFiber (f : C(X, Y)) (g : C(Y, Z)) (z : Z) (x : X) :
    (map (map f (.id Z) (ContinuousMap.id_comp (g.comp f)) (ContinuousMap.id_apply z)
      (f' := g) (k' := z)) f (proj_comp_map _ _ _ _).symm rfl).comp
        (pathToProjHomotopyFiber (g.comp f) z x) =
      pathToProjHomotopyFiber g z (f x) := by
  ext γ : 1
  simp only [pathToProjHomotopyFiber, ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap,
    map_ofFiber]
  congr 1
  ext : 2
  dsimp only
  simp [pathToProjFiber_val_val]

/-- The homotopy fibre of `g ∘ f` over `z` is the homotopy pullback of `f` along
the projection from the homotopy fibre of `g` over `z`. -/
theorem isHomotopyCartesian_proj_comp (f : C(X, Y)) (g : C(Y, Z)) (z : Z) :
    IsHomotopyCartesian (proj_comp_map f (.id Z) (ContinuousMap.id_comp (g.comp f))
      (ContinuousMap.id_apply z) (f' := g) (k' := z)) := by
  refine (isHomotopyCartesian_iff_forall_mappingPathFiber _).mpr fun x ↦ ?_
  apply (isWeakHomotopyEquivalence_pathToProjHomotopyFiber (g.comp f) z x).precomp_iff.mp
  rw [map_comp_pathToProjHomotopyFiber]
  exact isWeakHomotopyEquivalence_pathToProjHomotopyFiber g z (f x)

end TauCeti.MappingPathFiber
