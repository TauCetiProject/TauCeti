/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.Map
public import TauCeti.Topology.Algebra.Module.ModuleTopology
import TauCeti.Topology.Algebra.QuadraticForm.Continuity

/-!
# The module topology on quaternion algebras

For a topological commutative ring `R`, equip `Q = ℍ[R,a,b,c]` with the module topology.
Scalars embed topologically in `Q`, and coefficient change inherits continuity, openness
and the embedding property from the map of scalars.

The unit-group topology records both a quaternion and its inverse. The reduced norm and
coefficient change are continuous on units for this topology. The inclusion `Qˣ → Q` is
a topological embedding exactly when `Rˣ → R` is one. Thus one can use the subspace topology
over a topological field by `Units.isEmbedding_val₀`. Over the finite adeles of a number
field, `IsDedekindDomain.FiniteAdeleRing.not_isEmbedding_val` rules this out.

The results apply to any topology on `Q` satisfying `IsModuleTopology R Q`. The usual topology
on the real Hamilton quaternions `ℍ[ℝ]` satisfies this condition by
`isModuleTopologyOfFiniteDimensional`.
-/

public section

open scoped Quaternion
open Topology

namespace QuaternionAlgebra

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  (a b c : R) [TopologicalSpace ℍ[R,a,b,c]] [IsModuleTopology R ℍ[R,a,b,c]]

/-- The scalar inclusion is a topological embedding for the module topology. -/
@[fun_prop]
theorem isEmbedding_algebraMap : IsEmbedding (algebraMap R ℍ[R,a,b,c]) := by
  exact Function.LeftInverse.isEmbedding (g := algebraMap R ℍ[R,a,b,c])
    (f := reₗ a b c) (fun r ↦ by simp [algebraMap_eq])
    (IsModuleTopology.continuous_of_linearMap _) (continuous_algebraMap ..)

/-- Over a Hausdorff base the scalar quaternions form a closed copy of the base ring. -/
@[fun_prop]
theorem isClosedEmbedding_algebraMap [T2Space R] :
    IsClosedEmbedding (algebraMap R ℍ[R,a,b,c]) := by
  have := TauCeti.ModuleTopology.t2Space (basisOneIJK a b c)
  exact Function.LeftInverse.isClosedEmbedding (g := algebraMap R ℍ[R,a,b,c])
    (f := reₗ a b c) (fun r ↦ by simp [algebraMap_eq])
    (IsModuleTopology.continuous_of_linearMap _) (continuous_algebraMap ..)

/-- Quaternion conjugation is continuous for the module topology. -/
instance : ContinuousStar ℍ[R,a,b,c] where
  continuous_star := by
    have := IsModuleTopology.toContinuousAdd R ℍ[R,a,b,c]
    exact IsModuleTopology.continuous_of_linearMap
      (R := R) (A := ℍ[R,a,b,c]) (B := ℍ[R,a,b,c])
      { toFun := star, map_add' := star_add, map_smul' := star_smul }

/-- The reduced norm is continuous on units with their unit-group topologies. -/
@[fun_prop]
theorem continuous_units_map_normFormMonoidHom :
    Continuous (Units.map (normFormMonoidHom a b c)) := by
  apply Units.continuous_map
  exact (normForm a b c).continuous.congr fun x ↦ (normFormMonoidHom_apply a b c x).symm

/-- The quaternion units carry the subspace topology if and only if the scalar units do. -/
@[simp]
theorem isEmbedding_units_val_iff :
    IsEmbedding (Units.val : ℍ[R,a,b,c]ˣ → ℍ[R,a,b,c]) ↔ IsEmbedding (Units.val : Rˣ → R) := by
  constructor
  · -- The scalar embedding induces an embedding on units for the unit-group topologies.
    intro h
    have he : IsEmbedding (algebraMap R ℍ[R,a,b,c]).toMonoidHom :=
      isEmbedding_algebraMap a b c
    apply he.of_comp_iff.mp
    simpa only [Function.comp_def, Units.coe_map] using h.comp he.units_map
  · intro h
    have hinv : ContinuousOn Ring.inverse (Set.range (Units.val : Rˣ → R)) := by
      rw [← Set.image_univ, h.isInducing.continuousOn_image_iff]
      simpa only [Function.comp_def, Ring.inverse_unit] using Units.continuous_coe_inv.continuousOn
    refine Units.isEmbedding_val_mk' (f := fun x ↦ Ring.inverse (normForm a b c x) • star x)
      ?_ (fun u ↦ by rw [← ringInverse_eq_smul_star, Ring.inverse_unit])
    exact (hinv.comp (normForm a b c).continuous.continuousOn
      (fun x hx ↦ (isUnit_iff_normForm_isUnit a b c x).mp hx)).smul continuousOn_star

end QuaternionAlgebra

namespace TauCeti.QuaternionAlgebra

open _root_.QuaternionAlgebra

variable {R S : Type*} [CommRing R] [CommRing S]
  [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace S] [IsTopologicalRing S]
  (a b c : R) {a' b' c' : S} [TopologicalSpace ℍ[R,a,b,c]] [IsModuleTopology R ℍ[R,a,b,c]]
  [TopologicalSpace ℍ[S,a',b',c']] [IsModuleTopology S ℍ[S,a',b',c']]
  (f : R →+* S) (ha : f a = a') (hb : f b = b') (hc : f c = c')

omit [IsTopologicalRing R] [IsTopologicalRing S] in
/-- Continuous coefficient maps give continuous ring maps on quaternion algebras. -/
@[fun_prop]
theorem continuous_map (hf : Continuous f) : Continuous (map a b c f ha hb hc) := by
  have := IsModuleTopology.toContinuousAdd S ℍ[S,a',b',c']
  exact IsModuleTopology.continuous_of_linearMapₛₗ hf
    { (map a b c f ha hb hc).toAddMonoidHom with map_smul' := map_smulₛₗ a b c f ha hb hc }

omit [IsTopologicalRing R] [IsTopologicalRing S] in
/-- A continuous coefficient change also acts continuously on quaternion units. -/
@[fun_prop]
theorem continuous_units_map (hf : Continuous f) :
    Continuous (Units.map (map a b c f ha hb hc).toMonoidHom) :=
  Units.continuous_map (continuous_map a b c f ha hb hc hf)

private theorem map_eq_comp_piMap :
    ⇑(map a b c f ha hb hc) =
      (linearEquivTuple a' b' c').toContinuousLinearEquivOfIsModuleTopology.symm ∘
        Pi.map (fun _ : Fin 4 ↦ ⇑f) ∘
          (linearEquivTuple a b c).toContinuousLinearEquivOfIsModuleTopology := by
  funext q
  simp only [Function.comp_apply, LinearEquiv.symm_toContinuousLinearEquivOfIsModuleTopology,
    LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology, coe_linearEquivTuple,
    coe_linearEquivTuple_symm]
  symm
  apply (equivTuple a' b' c').symm_apply_eq.mpr
  ext i
  fin_cases i <;> simp [Pi.map]

/-- A topological embedding of coefficient rings induces one of quaternion algebras. -/
@[fun_prop]
theorem isEmbedding_map (hf : IsEmbedding f) : IsEmbedding (map a b c f ha hb hc) := by
  rw [map_eq_comp_piMap]
  exact (ContinuousLinearEquiv.isHomeomorph _).isEmbedding.comp
    ((IsEmbedding.piMap fun _ ↦ hf).comp (ContinuousLinearEquiv.isHomeomorph _).isEmbedding)

/-- An open homomorphism of coefficient rings induces an open map of quaternion algebras. -/
theorem isOpenMap_map (hf : IsOpenMap f) : IsOpenMap (map a b c f ha hb hc) := by
  rw [map_eq_comp_piMap]
  exact ContinuousLinearEquiv.isOpenMap _ |>.comp
    ((IsOpenMap.piMap (fun _ ↦ hf) (by simp)).comp (ContinuousLinearEquiv.isOpenMap _))

/-- A homeomorphism of coefficient rings induces one of quaternion algebras. -/
theorem isHomeomorph_map (hf : IsHomeomorph f) : IsHomeomorph (map a b c f ha hb hc) :=
  ⟨continuous_map a b c f ha hb hc hf.continuous, isOpenMap_map a b c f ha hb hc hf.isOpenMap,
    (map_bijective_iff a b c f ha hb hc).mpr hf.bijective⟩

end TauCeti.QuaternionAlgebra
