/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.MappingPath.Fiber
public import TauCeti.Topology.Homotopy.MappingPath.LiftingFunction
public import TauCeti.Topology.Homotopy.MappingPath.WeakHomotopyEquivalence
public import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence

/-!
# Strict fibres and mapping-path fibres of Serre fibrations

Every map `p : E → B` factors through its mapping-path replacement `MappingPathSpace p` as the
homotopy equivalence `MappingPathSpace.incl p` followed by the Hurewicz fibration
`MappingPathSpace.endpoint p`. When `p` is a Serre fibration in `TopCat`, this factorization is a
commutative square of Serre fibrations over the identity of `B` whose map of total spaces is a weak
homotopy equivalence. By `TauCeti.TopCat.isWeakHomotopyEquivalence_fiberMap`, the induced map on
every fibre is a weak homotopy equivalence; identifying the endpoint fibre with
`MappingPathFiber p b` shows that `MappingPathFiber.ofFiber p b : p⁻¹(b) → MappingPathFiber p b` is
a weak homotopy equivalence for every `b : B`, including when `p⁻¹(b)` is empty.

## Main results

* `ContinuousMap.liftedEndpoint` gives the mapping-path replacement in `TopCat` even when the
  source and target lie in different universes. Its strict fibres are homeomorphic to the
  mapping-path fibres of the original map.
* `TauCeti.TopCat.isWeakHomotopyEquivalence_ofFiber`: for a Serre fibration `p : E ⟶ B`, the
  constant-path inclusion `p⁻¹(b) → MappingPathFiber p.hom b` is a weak homotopy equivalence for
  every `b : B`.

## References

* A. Hatcher, *Algebraic Topology*, Proposition 4.65.
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapters I.7 and IV.8.
-/

public section

open CategoryTheory

universe u v

open TauCeti

/-- The endpoint map of the mapping-path replacement of any map is a Serre fibration. -/
theorem TauCeti.MappingPathSpace.mem_serreFibrations_endpoint {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B] (p : C(E, B)) :
    TauCeti.TopCat.serreFibrations (TopCat.ofHom (MappingPathSpace.endpoint p)) :=
  (MappingPathSpace.isHurewiczFibration_endpoint.{0} p).mem_serreFibrations

namespace TopCat.Hom

variable {E B : TopCat.{u}} (p : E ⟶ B)

/-- Constant paths give a square from `p` to its mapping-path replacement over the identity. -/
theorem commSq_mappingPathIncl :
    CommSq (TopCat.ofHom (MappingPathSpace.incl p.hom)) p
      (TopCat.ofHom (MappingPathSpace.endpoint p.hom)) (𝟙 B) :=
  ⟨TopCat.hom_ext (MappingPathSpace.endpoint_comp_incl p.hom)⟩

/-- Under the endpoint homeomorphism, inclusion by constant paths is the fibre map of
the square from `p` to its mapping-path replacement. -/
@[reassoc]
theorem ofFiber_comp_endpointHomeomorph (b : B) :
    TopCat.ofHom (MappingPathFiber.ofFiber p.hom b) ≫
      (TopCat.isoOfHomeo (X := TopCat.of (MappingPathFiber p.hom b))
        (Y := (TopCat.ofHom (MappingPathSpace.endpoint p.hom)).fiber b)
        (MappingPathFiber.endpointHomeomorph p.hom b)).hom =
      p.commSq_mappingPathIncl.fiberMap b := by
  ext z : 1
  exact Subtype.ext ((MappingPathFiber.endpointHomeomorph_ofFiber_val p.hom b z).trans
    (p.commSq_mappingPathIncl.fiberMap_apply_coe b z).symm)

end TopCat.Hom

namespace TauCeti.TopCat

/-- **Strict-to-homotopy fibre comparison for Serre fibrations.** For a Serre fibration
`p : E ⟶ B` and any point `b : B` (including when the fibre over `b` is empty), the constant-path
inclusion `MappingPathFiber.ofFiber p.hom b` from the strict fibre `p ⁻¹' {b}` to the mapping-path
fibre `MappingPathFiber p.hom b` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_ofFiber {E B : _root_.TopCat.{u}} {p : E ⟶ B}
    (hp : serreFibrations p) (b : B) :
    (MappingPathFiber.ofFiber p.hom b).IsWeakHomotopyEquivalence := by
  have h := isWeakHomotopyEquivalence_fiberMap hp
    (MappingPathSpace.mem_serreFibrations_endpoint p.hom) p.commSq_mappingPathIncl
    (MappingPathSpace.isWeakHomotopyEquivalence_incl p.hom) .id b
  -- The fibre over (𝟙 B) b reduces to the subtype of paths ending at b, and taking
  -- the underlying maps of the two TopCat.ofHom factors recovers the continuous maps.
  erw [← p.ofFiber_comp_endpointHomeomorph, TopCat.hom_comp, TopCat.isoOfHomeo_hom] at h
  exact (MappingPathFiber.endpointHomeomorph p.hom b).isWeakHomotopyEquivalence.of_postcomp h

end TauCeti.TopCat

namespace ContinuousMap

open TauCeti TauCeti.TopCat

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))

/-- The mapping-path endpoint map in `TopCat`. Only the base needs lifting since
`MappingPathSpace f` already lies in the common universe of the source and target. -/
noncomputable def liftedEndpoint :
    _root_.TopCat.of (MappingPathSpace f) ⟶ _root_.TopCat.of (ULift.{u} Y) :=
  _root_.TopCat.ofHom (Homeomorph.ulift.symm.toContinuousMap.comp (MappingPathSpace.endpoint f))

@[simp]
theorem liftedEndpoint_hom :
    (liftedEndpoint f).hom =
      Homeomorph.ulift.symm.toContinuousMap.comp (MappingPathSpace.endpoint f) := (rfl)

/-- The lifted mapping-path endpoint map is a Serre fibration. -/
theorem serreFibrations_liftedEndpoint : serreFibrations (liftedEndpoint f) :=
  ((Homeomorph.ulift : ULift.{u} Y ≃ₜ Y).symm.isHurewiczFibration.comp
    (MappingPathSpace.isHurewiczFibration_endpoint.{0} f)).mem_serreFibrations

/-- The homotopy fibre of `f` over `y` is homeomorphic to the strict fibre of its lifted
endpoint map over `ULift.up y`. -/
noncomputable def liftedEndpointFiberHomeomorph (y : Y) :
    MappingPathFiber f y ≃ₜ (liftedEndpoint f).fiber (ULift.up y) :=
  (MappingPathFiber.endpointHomeomorph f y).trans
    ((Homeomorph.refl _).subtype fun _ ↦ ULift.up_inj.symm)

-- Match these projections before simplification of their dependent arguments.
@[simp↓]
theorem liftedEndpointFiberHomeomorph_val (y : Y) (p : MappingPathFiber f y) :
    (liftedEndpointFiberHomeomorph f y p).val.val = p.val := by
  -- The subtype homeomorphism only changes the endpoint proof, leaving the pair unchanged.
  exact MappingPathFiber.endpointHomeomorph_val f y p

@[simp↓]
theorem liftedEndpointFiberHomeomorph_symm_val (y : Y)
    (p : (liftedEndpoint f).fiber (ULift.up y)) :
    ((liftedEndpointFiberHomeomorph f y).symm p).val = p.val.val := by
  obtain ⟨q, rfl⟩ := (liftedEndpointFiberHomeomorph f y).surjective p
  rw [Homeomorph.symm_apply_apply, liftedEndpointFiberHomeomorph_val]

end ContinuousMap
