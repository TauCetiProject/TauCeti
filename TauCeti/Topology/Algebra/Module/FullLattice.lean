/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.RingTheory.Localization.Integral
public import TauCeti.Topology.Algebra.Module.GeneralLinearGroup
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Lattices over a ring with open image are open

Let `A` be a commutative topological ring, `R` a commutative ring with a map `R → A` whose image is
open, and `V` an `A`-module with its module topology. This file shows that an `R`-submodule of `V`
spanning `V` over `A` is open, and that the stabilizer of a full `R`-lattice in the group
`V ≃ₗ[A] V`, with the forward-and-inverse topology of
`TauCeti.Topology.Algebra.Module.GeneralLinearGroup`, is an open subgroup.

Neither `R` nor `A` is assumed to be a domain. Besides the valuation ring of a valued field
(`TauCeti.NumberTheory.LocalField.Lattice`), this covers the integral closure of that ring in a
finite étale algebra over the field.

## Main results

* `Submodule.isOpen_of_isOpen_range_algebraMap`: a spanning `R`-submodule of `V` is open.
* `Submodule.isOpen_integralClosure`: the integral closure of `R` in an integral algebra over a
  localization of `R` is open.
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
  [IsTopologicalRing A] [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]

/-- **A spanning submodule over a ring with open image is open.** -/
theorem isOpen_of_isOpen_range_algebraMap [TopologicalSpace V] [IsModuleTopology A V]
    (hR : IsOpen (range (algebraMap R A))) {L : Submodule R V} (hL : span A (L : Set V) = ⊤) :
    IsOpen (L : Set V) := by
  -- `L` is also a submodule over the image of `R`, an open subring of `A`
  let L' : Submodule (algebraMap R A).range V :=
    { L with
      smul_mem' := by
        rintro ⟨_, r, rfl⟩ x hx
        have h : algebraMap R A r • x ∈ L := (algebraMap_smul A r x).symm ▸ L.smul_mem r hx
        exact h }
  exact IsModuleTopology.isOpen_of_span_eq_top (S := (algebraMap R A).range)
    (by rwa [RingHom.coe_range]) (L := L') hL

/-- **An integral closure is open.** Let `A` be a localization of `R` in which the image of `R` is
open, for instance the fraction field of an open valuation ring `R`. The integral closure of `R` in
an integral `A`-algebra `E` with its module topology, for instance a finite étale algebra, is open
in `E`. -/
theorem isOpen_integralClosure {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (M : Submonoid R) [IsLocalization M A] [TopologicalSpace A] [IsTopologicalRing A]
    (hR : IsOpen (range (algebraMap R A))) (E : Type*) [CommRing E] [Algebra R E] [Algebra A E]
    [IsScalarTower R A E] [Algebra.IsIntegral A E] [TopologicalSpace E] [IsModuleTopology A E] :
    IsOpen (integralClosure R E : Set E) := by
  refine isOpen_of_isOpen_range_algebraMap hR (L := (integralClosure R E).toSubmodule) <|
    eq_top_iff'.2 fun e ↦ ?_
  obtain ⟨m, hm⟩ :=
    (Algebra.IsIntegral.isIntegral (R := A) e).exists_multiple_integral_of_isLocalization M e
  have hu := IsLocalization.map_units A m
  have h : e = ((hu.unit⁻¹ : Aˣ) : A) • ((m : R) • e) := by
    rw [← algebraMap_smul A (m : R) e, smul_smul, IsUnit.val_inv_mul, one_smul]
  rw [h]
  exact smul_mem _ _ (subset_span hm)

variable (L : Submodule R V) [L.IsFullLattice A]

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
