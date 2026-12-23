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

open CategoryTheory

universe u

namespace TauCeti.MappingPathFiber

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The square from the source projection for `g ∘ f` to that for `g` is homotopy-cartesian.
Over `x` the map on strict fibres identifies with the identity of `Path (g (f x)) z`. -/
theorem isHomotopyCartesian_proj_comp (f : C(X, Y)) (g : C(Y, Z)) (z : Z) :
    IsHomotopyCartesian (proj_comp_map f (.id Z) (ContinuousMap.id_comp (g.comp f))
      (rfl : ContinuousMap.id Z z = z) (f' := g) (k' := z)) := by
  let a := map f (.id Z) (ContinuousMap.id_comp (g.comp f)) (rfl : ContinuousMap.id Z z = z)
    (f' := g) (k' := z)
  let sq : CommSq (_root_.TopCat.ofHom a) (_root_.TopCat.ofHom (proj (g.comp f) z))
      (_root_.TopCat.ofHom (proj g z)) (_root_.TopCat.ofHom f) :=
    ⟨_root_.TopCat.ext fun x ↦ ContinuousMap.congr_fun
      (proj_comp_map f (.id Z) (ContinuousMap.id_comp (g.comp f)) rfl (f' := g) (k' := z)) x⟩
  apply sq.isHomotopyCartesian_iff.mp
  refine (sq.isHomotopyCartesian_iff_forall_fiberMap
    (isHurewiczFibration_proj.{0} g z).mem_serreFibrations
    (isHurewiczFibration_proj.{0} (g.comp f) z).mem_serreFibrations).mpr fun x ↦ ?_
  let e : (_root_.TopCat.ofHom (proj (g.comp f) z)).fiber x ≃ₜ Path (g (f x)) z :=
    projFiberHomeomorphPath (g.comp f) z x
  let e' : (_root_.TopCat.ofHom (proj g z)).fiber (f x) ≃ₜ Path (g (f x)) z :=
    projFiberHomeomorphPath g z (f x)
  apply (Homeomorph.isWeakHomotopyEquivalence_comp_comp_iff e.symm e' (sq.fiberMap x).hom).mp
  suffices e'.toContinuousMap.comp ((sq.fiberMap x).hom.comp e.symm.toContinuousMap) =
      ContinuousMap.id (Path (g (f x)) z) by
    exact this.symm ▸ ContinuousMap.IsWeakHomotopyEquivalence.id
  ext γ t
  simp only [ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap, ContinuousMap.id_apply]
  refine (projFiberHomeomorphPath_apply g z (f x) ((sq.fiberMap x) (e.symm γ)) t).trans ?_
  rw [sq.fiberMap_apply_coe, _root_.TopCat.ofHom_apply]
  have ha : (a (e.symm γ).val).val = (f (e.symm γ).val.val.1, (e.symm γ).val.val.2) := by
    refine (map_val f (.id Z) (ContinuousMap.id_comp (g.comp f)) rfl (f' := g) (k' := z)
      (e.symm γ).val).trans ?_
    rw [ContinuousMap.id_comp]
  rw [ha]
  exact congrArg (fun p : X × C(unitInterval, Z) ↦ p.2 t)
    (projFiberHomeomorphPath_symm_val_val (g.comp f) z x γ)

end TauCeti.MappingPathFiber
