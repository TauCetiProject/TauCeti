/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Topology.Algebra.MulAction
public import TauCeti.LinearAlgebra.Ray.Hemisphere
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# The sphere of rays

The rays `Module.Ray R M` of a topological module `M` over an ordered semiring carry the quotient
topology from the nonzero vectors, along `v ↦ rayOfNeZero R v hv`. For a real vector space this is
the sphere of rays. In a normed space it is homeomorphic to the unit sphere
(`Module.Ray.sphereHomeomorph`, in `TauCeti.Analysis.Normed.Module.Ray.Sphere`), but the quotient
topology does not mention the norm, so the action of the linear group is visible on it. That action
does not preserve the unit sphere.

Over an ordered ring, negation of rays, the antipodal map, is an involution. It is continuous when
negation on `M` is, so `Homeomorph.neg` applies to it. For a vector space over an ordered field it
has no fixed points (`Module.Ray.ne_neg_self`). A group acting linearly on `M` by homeomorphisms
acts on the rays by homeomorphisms. Over an ordered field the quotient map is open, so joint
continuity of an action and second countability also pass to the rays.

## Main definitions

* `Module.Ray.instTopologicalSpace`: the quotient topology on rays.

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
    refine ⟨⟨Units.mk0 r hr.ne', (Units.mem_posSubgroup _).2 hr⟩, Subtype.ext ?_⟩
    rw [Subgroup.mk_smul, Units.smul_coe, Units.smul_mk0, h]
  · rintro ⟨a, rfl⟩
    rw [Subgroup.smul_def, Units.smul_coe, Units.smul_def]
    exact .sameRay_pos_smul_left _ ((Units.mem_posSubgroup _).1 a.property)

/-- A group acting linearly and jointly continuously on a vector space over an ordered field acts
jointly continuously on its rays. -/
instance instContinuousSMul {G : Type*} [Group G] [TopologicalSpace G] [DistribMulAction G V]
    [SMulCommClass K G V] [ContinuousSMul G V] : ContinuousSMul G (Module.Ray K V) where
  continuous_smul := by
    rw [(IsOpenQuotientMap.id.prodMap isOpenQuotientMap_rayOfNeZero).isQuotientMap.continuous_iff]
    simp only [Function.comp_def, Prod.map, id_eq, smul_rayOfNeZero]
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

variable {R M : Type*} [LinearOrder R] [TopologicalSpace R] [TopologicalSpace M]

/-- The open hemisphere of a continuous linear form is open. -/
theorem isOpen_openHemisphere [CommSemiring R] [IsStrictOrderedRing R] [ClosedIicTopology R]
    [AddCommMonoid M] [Module R M] {f : M →ₗ[R] R} (hf : Continuous f) :
    IsOpen (openHemisphere f) := by
  rw [← isQuotientMap_rayOfNeZero.isOpen_preimage]
  convert (isOpen_Ioi (a := (0 : R))).preimage (hf.comp continuous_subtypeVal) using 1
  ext v
  simp

/-- When continuous linear forms separate points, every ray lies in the open hemisphere of a
continuous linear form. -/
theorem exists_mem_openHemisphere [CommRing R] [IsStrictOrderedRing R] [AddCommGroup M]
    [Module R M] [ContinuousNeg M] [SeparatingDual R M] (x : Module.Ray R M) :
    ∃ f : M →ₗ[R] R, Continuous f ∧ x ∈ openHemisphere f := by
  induction x using Module.Ray.ind with | h v hv =>
  obtain ⟨f, hf⟩ := SeparatingDual.exists_ne_zero (R := R) hv
  rcases lt_or_gt_of_ne hf with h | h
  · exact ⟨-f, (f.continuous.comp continuous_neg).congr (map_neg f), by simpa using h⟩
  · exact ⟨f, f.continuous, by simpa using h⟩

end Hemisphere

end Module.Ray
