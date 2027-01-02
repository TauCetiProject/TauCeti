/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import TauCeti.Topology.Algebra.Module.GeneralLinearGroup
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic

/-!
# Stabilizers of lattices over a ring with open image are open

Let `A` be a commutative ring with a topology for which addition is continuous and multiplication is
separately continuous, `R` a commutative ring with a map `R → A` whose image is open, and `V` an
`A`-module. This file shows that the stabilizer of a full `R`-lattice in the group `V ≃ₗ[A] V`, with
the forward-and-inverse topology of `TauCeti.Topology.Algebra.Module.GeneralLinearGroup`, is an open
subgroup. The lattice itself is open for the module topology of `V`, by
`Submodule.isOpen_of_isOpen_range_algebraMap`.

Neither `R` nor `A` is assumed to be a domain. Besides the valuation ring of a valued field
(`TauCeti.NumberTheory.LocalField.Lattice`), this covers the integral closure of that ring in a
finite étale algebra over the field, which is open by `Submonoid.isOpen_integralClosure`.

## Main results

* `Submodule.IsFullLattice.isOpen_setOf_mapsTo_of_isOpen_range_algebraMap`: the endomorphisms
  of `V` preserving a full lattice form an open set.
* `Submodule.IsFullLattice.isOpen_stabilizer_of_isOpen_range_algebraMap`: the stabilizer of a full
  lattice is open.
-/

public section

open Set
open scoped Pointwise

namespace Submodule

variable {R A V : Type*} [CommRing R] [CommRing A] [Algebra R A] [TopologicalSpace A]
  [IsSemitopologicalRing A] [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]
  (L : Submodule R V) [L.IsFullLattice A]

/-- **The endomorphisms preserving a full lattice form an open set** of `Module.End A V`, when the
image of the coefficient ring is open. -/
theorem IsFullLattice.isOpen_setOf_mapsTo_of_isOpen_range_algebraMap
    (hR : IsOpen (range (algebraMap R A))) : IsOpen {f : Module.End A V | MapsTo f L L} := by
  let : TopologicalSpace V := moduleTopology A V
  have : IsModuleTopology A V := ⟨rfl⟩
  have : ContinuousAdd V := IsModuleTopology.toContinuousAdd A V
  obtain ⟨s, hs⟩ := IsLattice.fg (A := A) (M := L)
  have h : {f : Module.End A V | MapsTo f L L} = ⋂ v ∈ s, {f | f v ∈ L} := by
    ext f
    have h := image_span_subset (f.restrictScalars R) (s : Set V) L
    rw [hs] at h
    simpa [mapsTo_iff_image_subset] using h
  rw [h]
  exact isOpen_biInter_finset fun v _ ↦
    (isOpen_of_isOpen_range_algebraMap hR (IsFullLattice.span_eq_top (A := A))).preimage
      (IsModuleTopology.continuous_of_linearMap (LinearMap.applyₗ v : Module.End A V →ₗ[A] V))

/-- **The stabilizer of a full lattice is open** in the group of linear automorphisms, when the
image of the coefficient ring is open. -/
theorem IsFullLattice.isOpen_stabilizer_of_isOpen_range_algebraMap
    (hR : IsOpen (range (algebraMap R A))) :
    IsOpen (MulAction.stabilizer (V ≃ₗ[A] V) (L : Set V) : Set (V ≃ₗ[A] V)) := by
  have hc := TauCeti.continuous_linearEquiv_iff.mp
    (continuous_id : Continuous fun g : V ≃ₗ[A] V ↦ g)
  have h : (MulAction.stabilizer (V ≃ₗ[A] V) (L : Set V) : Set (V ≃ₗ[A] V)) =
      (fun g : V ≃ₗ[A] V ↦ (g : Module.End A V)) ⁻¹' {f | MapsTo f L L} ∩
        (fun g : V ≃ₗ[A] V ↦ ((g⁻¹ : V ≃ₗ[A] V) : Module.End A V)) ⁻¹' {f | MapsTo f L L} := by
    ext g
    rw [SetLike.mem_coe, TauCeti.mem_stabilizer_set_iff_mapsTo]
    simp [LinearEquiv.smul_def]
  rw [h]
  have hL := isOpen_setOf_mapsTo_of_isOpen_range_algebraMap L hR
  exact (hL.preimage hc.1).inter (hL.preimage hc.2)

end Submodule
