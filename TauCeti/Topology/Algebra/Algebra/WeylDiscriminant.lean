/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.IsOpenUnits
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import TauCeti.Algebra.Algebra.Subalgebra.WeylDiscriminant
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.LinearAlgebra.Determinant.Quotient
import TauCeti.Topology.Algebra.Algebra.Units
import TauCeti.Topology.Algebra.Module.GeneralLinearGroup

/-!
# The topology of a torus and its Weyl discriminant

Let `A` be a finite-dimensional algebra over a topological field `K`, with the module topology, let
`E` be a subalgebra, and let `T` be the group of the units of `E`, in the topology of `Aˣ`. The Weyl
discriminant `D(t) = det (1 - Ad(t)⁻¹ | A ⧸ E)` is a continuous function on `T`. If `E` is
commutative, `K` has open units and `D` does not vanish identically, then `T` is open in its
normalizer, so that the Weyl group `N(T) ⧸ T` is discrete.

## Main results

* `Subalgebra.continuous_weylDiscriminant`: the Weyl discriminant is continuous.
* `Subalgebra.isOpen_units_subgroupOf_normalizer`: if `D` does not vanish identically, `T` is open
  in its normalizer.
-/

public section

open TauCeti

namespace Subalgebra

variable {K A : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [Ring A] [Algebra K A]
  [FiniteDimensional K A] [TopologicalSpace A] [IsModuleTopology K A]

/-- The Weyl discriminant is a continuous function on the torus. -/
@[fun_prop]
theorem continuous_weylDiscriminant (E : Subalgebra K A) : Continuous E.weylDiscriminant := by
  obtain ⟨S, hS⟩ := E.toSubmodule.exists_isCompl
  have hl : Continuous (LinearMap.mulLeft K : A → Module.End K A) :=
    (IsModuleTopology.continuous_of_linearMap (LinearMap.mul K A)).congr fun a ↦
      LinearMap.ext fun b ↦ by rw [LinearMap.mul_apply', LinearMap.mulLeft_apply]
  have hr : Continuous (LinearMap.mulRight K : A → Module.End K A) :=
    (IsModuleTopology.continuous_of_linearMap (LinearMap.mul K A).flip).congr fun a ↦
      LinearMap.ext fun b ↦ by
        rw [LinearMap.flip_apply, LinearMap.mul_apply', LinearMap.mulRight_apply]
  have hφ : Continuous fun t : E.toSubmonoid.units ↦
      (LinearMap.id - LinearMap.mulLeftRight K ((t : Aˣ)⁻¹.val, (t : Aˣ).val) :
        Module.End K A) := by
    refine continuous_const.sub (((hr.comp (Units.continuous_val.comp continuous_subtypeVal)).mul
      (hl.comp (Units.continuous_coe_inv.comp continuous_subtypeVal))).congr fun t ↦ ?_)
    ext a
    simp
  -- The discriminant is the determinant of the compression of `1 - Ad(t)⁻¹` to a complement of `E`.
  let c : Module.End K A →ₗ[K] Module.End K S :=
    (LinearMap.lcomp K S S.subtype).comp (LinearMap.compRight K (S.projectionOnto _ hS.symm))
  have hc (f : Module.End K A) : c f = S.projectionOnto _ hS.symm ∘ₗ f ∘ₗ S.subtype := by
    rw [LinearMap.comp_apply, LinearMap.lcomp_apply', LinearMap.compRight_apply,
      LinearMap.comp_assoc]
  have : ContinuousAdd (Module.End K S) := IsModuleTopology.toContinuousAdd K (Module.End K S)
  refine (continuous_linearMap_det.comp
    ((IsModuleTopology.continuous_of_linearMap c).comp hφ)).congr fun t ↦ ?_
  rw [weylDiscriminant_def, LinearMap.det_mapQ_of_isCompl hS, Function.comp_apply,
    Function.comp_apply, hc]

/-- If the Weyl discriminant does not vanish identically, the torus `T` is open in its normalizer.
-/
theorem isOpen_units_subgroupOf_normalizer [IsOpenUnits K] {E : Subalgebra K A}
    [IsMulCommutative E] {t : E.toSubmonoid.units} (ht : E.weylDiscriminant t ≠ 0) :
    IsOpen (E.toSubmonoid.units.subgroupOf
      (Subgroup.normalizer (E.toSubmonoid.units : Set Aˣ)) :
        Set (Subgroup.normalizer (E.toSubmonoid.units : Set Aˣ))) := by
  obtain ⟨P, hP, hPl, hPr⟩ := E.exists_bimodule_projection ht
  have : IsTopologicalRing A := IsModuleTopology.isTopologicalRing K A
  have : ContinuousAdd E := IsModuleTopology.toContinuousAdd K E
  have : ContinuousSMul K E := IsModuleTopology.toContinuousSMul K E
  have hPc : Continuous P := IsModuleTopology.continuous_of_linearMap P
  -- An element `n` of the normalizer lies in `T` if `P n` is a unit.
  let N := Subgroup.normalizer (E.toSubmonoid.units : Set Aˣ)
  have hsub : {n : N | IsUnit (P (n : Aˣ).val)} ⊆ E.toSubmonoid.units.subgroupOf N := by
    intro n hn
    let t' : E.toSubmonoid.units := ⟨n * t * (n : Aˣ)⁻¹,
      (Subgroup.mem_normalizer_iff.1 n.property t).1 t.property⟩
    have hnt : (n : Aˣ).val * E.unitsHom t = E.unitsHom t' * (n : Aˣ).val := by
      rw [E.coe_unitsHom, E.coe_unitsHom, ← Units.val_mul, ← Units.val_mul]
      simp [t']
    have h1 := hPr (n : Aˣ) (E.unitsHom t)
    have h2 := hPl (E.unitsHom t') (n : Aˣ)
    have h3 : E.unitsHom t = E.unitsHom t' := by
      refine hn.mul_left_cancel ((h1.symm.trans ((congrArg P hnt).trans h2)).trans ?_)
      exact Subtype.ext (setLike_mul_comm (s := E) (Subtype.property _) (Subtype.property _))
    rw [SetLike.mem_coe, Subgroup.mem_subgroupOf, mem_units_iff_val_mem]
    refine E.mem_of_commute_of_weylDiscriminant_ne_zero ht ?_
    rw [commute_iff_eq, ← E.coe_unitsHom]
    exact (congrArg (fun e : E ↦ (e : A) * (n : Aˣ).val) h3).trans hnt.symm
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset ?_ hsub)
  have hP1 : P 1 = 1 := by simpa using hP 1
  have hone : IsUnit (P ((1 : N) : Aˣ).val) := by simp [hP1]
  exact ((IsModuleTopology.isOpenUnits K E).isOpenEmbedding_unitsVal.isOpen_range.preimage (hPc.comp
    (Units.continuous_val.comp continuous_subtypeVal))).mem_nhds hone

end Subalgebra
