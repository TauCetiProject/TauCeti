/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Topology.Algebra.MulAction
public import TauCeti.Analysis.Normed.Module.Normalize
public import TauCeti.LinearAlgebra.Ray.Hemisphere
import TauCeti.Analysis.Normed.Module.Ray
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# The sphere of rays

The rays `Module.Ray R M` of a topological module `M` over an ordered semiring carry the quotient
topology from the nonzero vectors, along `v ↦ rayOfNeZero R v hv`. For a real vector space this is
the sphere of rays: in a normed space each ray contains exactly one unit vector, and the unit sphere
is homeomorphic to the space of rays (`Module.Ray.sphereHomeomorph`). The quotient topology does not
mention the norm, so the action of the linear group is visible on it. That action does not preserve
the unit sphere.

Negation of rays, the antipodal map, is continuous, so `Homeomorph.neg` applies to it; it is an
involution without fixed points (`Module.Ray.ne_neg_self`). A group acting linearly on `M` by
homeomorphisms acts on the rays by homeomorphisms. Over an ordered field the quotient map is open,
so joint continuity of an action and second countability also pass to the rays. The space of rays of
a finite-dimensional real normed space is compact.

## Main definitions

* `Module.Ray.instTopologicalSpace`: the quotient topology on rays.
* `Module.Ray.sphereHomeomorph`: the unit sphere of a real normed space is homeomorphic to the
  space of rays.

## Main results

* `Module.Ray.isQuotientMap_rayOfNeZero`, `Module.Ray.isOpenQuotientMap_rayOfNeZero`: sending a
  nonzero vector to its ray is a quotient map, and an open one over an ordered field.
* `Module.Ray.continuous_rayOfNeZero`: the ray of a continuously varying nonzero vector varies
  continuously.
* `Module.Ray.instContinuousNeg`: the antipodal map is continuous.
* `Module.Ray.instContinuousConstSMul`, `Module.Ray.instContinuousSMul`: continuity of linear group
  actions on rays.
* `Module.Ray.isOpen_openHemisphere`: open hemispheres of continuous linear forms are open.
* `Module.Ray.exists_mem_openHemisphere`: they cover the space of rays when continuous linear forms
  separate points.
* `Module.Ray.instCompactSpace`: the space of rays of a finite-dimensional real normed space is
  compact.

## References

The topology on rays is modelled on the existing formalizations of the topology on projective space,
with positive scalars in place of all units:

* Mathlib's `Mathlib.Topology.Algebra.Projectivization`, by Zayn Blore, for the quotient topology,
  the quotient map and the continuity criteria.
* Tau Ceti's `Projectivization.instContinuousSMul`, in
  `TauCeti.Topology.Algebra.Projectivization.Action`, and
  `Projectivization.instSecondCountableTopology`, in `TauCeti.Topology.Algebra.Projectivization`,
  for the instances of the same names here.
-/

public section

open Set Topology

namespace Module.Ray

section Semiring

variable {R M : Type*} [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R]
  [AddCommMonoid M] [Module R M] [TopologicalSpace M]

/-- The quotient topology on rays, coinduced from the nonzero vectors. -/
instance instTopologicalSpace : TopologicalSpace (Module.Ray R M) :=
  .coinduced (fun v : {v : M // v ≠ 0} ↦ rayOfNeZero R (v : M) v.property) inferInstance

/-- Sending a nonzero vector to its ray is a quotient map. -/
theorem isQuotientMap_rayOfNeZero :
    IsQuotientMap fun v : {v : M // v ≠ 0} ↦ rayOfNeZero R (v : M) v.property :=
  ⟨⟨rfl⟩, fun x ↦ ⟨⟨_, x.someVector_ne_zero⟩, x.someVector_ray⟩⟩

variable {X : Type*} [TopologicalSpace X]

/-- A map out of the space of rays is continuous exactly when it is continuous in the vector. -/
theorem continuous_iff {f : Module.Ray R M → X} :
    Continuous f ↔ Continuous fun v : {v : M // v ≠ 0} ↦ f (rayOfNeZero R (v : M) v.property) :=
  isQuotientMap_rayOfNeZero.continuous_iff

/-- The ray of a continuously varying nonzero vector varies continuously. -/
@[fun_prop]
theorem continuous_rayOfNeZero {f : X → M} (hf : Continuous f) (hf₀ : ∀ x, f x ≠ 0) :
    Continuous fun x ↦ rayOfNeZero R (f x) (hf₀ x) :=
  isQuotientMap_rayOfNeZero.continuous.comp (hf.subtype_mk hf₀)

/-- A continuous linear equivalence induces a continuous map of rays. -/
@[fun_prop]
theorem continuous_map {N : Type*} [AddCommMonoid N] [Module R N] [TopologicalSpace N]
    {e : M ≃ₗ[R] N} (he : Continuous e) : Continuous (map e) :=
  continuous_iff.2 <| by
    simp only [map_apply]
    fun_prop

/-- A group acting linearly and by homeomorphisms on a module acts by homeomorphisms on its
rays. -/
instance instContinuousConstSMul {G : Type*} [Group G] [DistribMulAction G M] [SMulCommClass R G M]
    [ContinuousConstSMul G M] : ContinuousConstSMul G (Module.Ray R M) where
  continuous_const_smul g := continuous_iff.2 <| by
    simp only [smul_rayOfNeZero]
    fun_prop

end Semiring

/-- The antipodal map of the space of rays is continuous. -/
instance instContinuousNeg {R M : Type*} [CommRing R] [PartialOrder R] [IsStrictOrderedRing R]
    [AddCommGroup M] [Module R M] [TopologicalSpace M] [ContinuousNeg M] :
    ContinuousNeg (Module.Ray R M) where
  continuous_neg := continuous_iff.2 <| by
    simp only [neg_rayOfNeZero]
    fun_prop

section Field

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [TopologicalSpace V] [ContinuousConstSMul Kˣ V]

/-- Over an ordered field, sending a nonzero vector to its ray is an open quotient map. -/
theorem isOpenQuotientMap_rayOfNeZero :
    IsOpenQuotientMap fun v : {v : V // v ≠ 0} ↦ rayOfNeZero K (v : V) v.property := by
  -- The nonzero vectors on a ray form an orbit of the positive scalars.
  refine isQuotientMap_rayOfNeZero.isOpenQuotientMap_of_fibers_eq_orbits
    (G := Units.posSubgroup K) fun v w ↦ ?_
  rw [ray_eq_iff, MulAction.mem_orbit_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨r, hr, h⟩ := h.exists_pos_right v.property w.property
    exact ⟨⟨Units.mk0 r hr.ne', hr⟩, Subtype.ext h.symm⟩
  · rintro ⟨a, rfl⟩
    exact .sameRay_pos_smul_left _ a.property

/-- A group acting linearly and jointly continuously on a vector space over an ordered field acts
jointly continuously on its rays. -/
instance instContinuousSMul {G : Type*} [Group G] [TopologicalSpace G] [DistribMulAction G V]
    [SMulCommClass K G V] [ContinuousSMul G V] : ContinuousSMul G (Module.Ray K V) where
  continuous_smul := by
    rw [(IsOpenQuotientMap.id.prodMap isOpenQuotientMap_rayOfNeZero).isQuotientMap.continuous_iff]
    -- On representatives the action is `(g, v) ↦ [g • v]`.
    exact continuous_rayOfNeZero
      (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd))
      fun p ↦ (smul_ne_zero_iff_ne p.1).2 p.2.property

/-- The space of rays is second countable when the vector space is. -/
instance instSecondCountableTopology [SecondCountableTopology V] :
    SecondCountableTopology (Module.Ray K V) :=
  have : SecondCountableTopology {v : V // v ≠ 0} :=
    TopologicalSpace.secondCountableTopology_induced _ V Subtype.val
  isOpenQuotientMap_rayOfNeZero.secondCountableTopology

end Field

section Hemisphere

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
  [AddCommGroup V] [Module K V] [TopologicalSpace V]

/-- The open hemisphere of a continuous linear form is open. -/
theorem isOpen_openHemisphere [ClosedIicTopology K] {f : V →ₗ[K] K} (hf : Continuous f) :
    IsOpen (openHemisphere f) := by
  rw [← isQuotientMap_rayOfNeZero.isOpen_preimage]
  convert (isOpen_Ioi (a := (0 : K))).preimage (hf.comp continuous_subtypeVal) using 1
  ext v
  simp

/-- When continuous linear forms separate points, every ray lies in the open hemisphere of a
continuous linear form. -/
theorem exists_mem_openHemisphere [ContinuousNeg V] [SeparatingDual K V] (x : Module.Ray K V) :
    ∃ f : V →ₗ[K] K, Continuous f ∧ x ∈ openHemisphere f := by
  induction x using Module.Ray.ind with | h v hv =>
  obtain ⟨f, hf⟩ := SeparatingDual.exists_ne_zero (R := K) hv
  rcases lt_or_gt_of_ne hf with h | h
  · exact ⟨-f, (f.continuous.comp continuous_neg).congr (map_neg f), by simpa using h⟩
  · exact ⟨f, f.continuous, by simpa using h⟩

end Hemisphere

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Nonzero vectors on the same ray have the same normalization. -/
private theorem factorsThrough_normalizeToSphere :
    Function.FactorsThrough
      (TauCeti.normalizeToSphere (Subtype.val : {v : V // v ≠ 0} → V) continuous_subtypeVal
        Subtype.property)
      fun v : {v : V // v ≠ 0} ↦ rayOfNeZero ℝ (v : V) v.property := fun v w h ↦
  Subtype.ext <| by
    simpa only [TauCeti.coe_normalizeToSphere_apply] using
      (NormedSpace.sameRay_iff_normalize_eq_of_ne v.property w.property).1
        ((ray_eq_iff v.property w.property).1 h)

/-- The unit vector on a ray, as a continuous map: normalization descends to the rays. -/
private noncomputable def unitVector : C(Module.Ray ℝ V, Metric.sphere (0 : V) 1) :=
  IsQuotientMap.lift (f := ⟨_, isQuotientMap_rayOfNeZero.continuous⟩) isQuotientMap_rayOfNeZero _
    factorsThrough_normalizeToSphere

private theorem coe_unitVector_rayOfNeZero {v : V} (hv : v ≠ 0) :
    (unitVector (rayOfNeZero ℝ v hv) : V) = NormedSpace.normalize v :=
  (congrArg Subtype.val <| DFunLike.congr_fun
    (IsQuotientMap.lift_comp (f := ⟨_, isQuotientMap_rayOfNeZero.continuous⟩)
      isQuotientMap_rayOfNeZero _ factorsThrough_normalizeToSphere)
    (⟨v, hv⟩ : {v : V // v ≠ 0})).trans (TauCeti.coe_normalizeToSphere_apply _ _ _ _)

/-- **The sphere of rays is a sphere**: the unit sphere of a real normed space is homeomorphic to
the space of rays, by sending a unit vector to its ray. -/
noncomputable def sphereHomeomorph : Metric.sphere (0 : V) 1 ≃ₜ Module.Ray ℝ V where
  toFun v := rayOfNeZero ℝ (v : V) (ne_zero_of_mem_unit_sphere v)
  invFun := unitVector
  left_inv v := Subtype.ext <| by
    rw [coe_unitVector_rayOfNeZero,
      NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere v)]
  right_inv x := by
    induction x using Module.Ray.ind with | h v hv =>
    rw [ray_eq_iff, coe_unitVector_rayOfNeZero, NormedSpace.sameRay_normalize_left_iff]
  continuous_toFun := continuous_rayOfNeZero continuous_subtypeVal _
  continuous_invFun := unitVector.continuous

/-- The homeomorphism from the unit sphere sends a unit vector to its ray. -/
@[simp]
theorem sphereHomeomorph_apply (v : Metric.sphere (0 : V) 1) :
    sphereHomeomorph v = rayOfNeZero ℝ (v : V) (ne_zero_of_mem_unit_sphere v) :=
  (rfl)

/-- The unit vector on the ray of `v` is the normalization of `v`. -/
@[simp]
theorem coe_sphereHomeomorph_symm_rayOfNeZero {v : V} (hv : v ≠ 0) :
    (sphereHomeomorph.symm (rayOfNeZero ℝ v hv) : V) = NormedSpace.normalize v :=
  coe_unitVector_rayOfNeZero hv

/-- The space of rays of a finite-dimensional real normed space is compact. -/
instance instCompactSpace [FiniteDimensional ℝ V] : CompactSpace (Module.Ray ℝ V) :=
  have := FiniteDimensional.proper_real V
  sphereHomeomorph.compactSpace

end Normed

end Module.Ray
