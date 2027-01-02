/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Covering.Quotient
public import TauCeti.LinearAlgebra.Projectivization.Ray
public import TauCeti.Topology.Algebra.Module.Ray
public import TauCeti.Topology.Algebra.Projectivization
import TauCeti.LinearAlgebra.Ray.IntUnits
import TauCeti.Topology.SeparatedMap

/-!
# The sphere of rays double covers projective space

Let `V` be a topological vector space over an ordered topological field `K`. The map
`Module.Ray.toProjectivization : Module.Ray K V → ℙ K V` sending a ray to its line is continuous and
open. When continuous linear forms separate the points of `V`, for instance for a real normed space,
it is the quotient covering of the antipodal action of `ℤˣ = {1, -1}`: a continuous linear form `f`
that is positive on a ray `x` gives the open hemisphere `Module.Ray.openHemisphere f` containing
`x`, which is disjoint from its antipodal image. So the space of rays is Hausdorff, as a covering
space of the Hausdorff space `ℙ K V`.

The projection restricts to a homeomorphism from the open hemisphere of `f` onto the affine
chart `Projectivization.linearProjectionDomain f`, whose inverse sends a line to the ray of its
representative on which `f` is one. It also restricts to a homeomorphism from the opposite hemisphere,
that of `-f`, onto the same chart.

## Main definitions

* `LinearMap.openHemisphereHomeomorph`, `LinearMap.openHemisphereNegHomeomorph`: the open hemispheres
  of `f` and of `-f` are homeomorphic to the affine chart of `f`.

## Main results

* `Module.Ray.isOpenQuotientMap_toProjectivization`: the projection is an open quotient map.
* `Module.Ray.isQuotientCoveringMap_toProjectivization`: the projection is the quotient covering of
  the antipodal action, and in particular a covering map
  (`Module.Ray.isCoveringMap_toProjectivization`).
* `Module.Ray.instT2Space`: the space of rays is Hausdorff.

## References

* P.-L. Blayac, G. Viaggi, *Divisible convex sets with properly embedded cones*, Publ. Math. IHÉS
  141 (2025), 99–189, §3.1, which treats convex sets in the sphere of rays.
-/

public section

open Set Topology
open scoped LinearAlgebra.Projectivization

namespace Module.Ray

section PartialOrder

variable {K V : Type*} [Field K] [PartialOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [TopologicalSpace V]

/-- The line of a ray depends continuously on the ray. -/
@[continuity, fun_prop]
theorem continuous_toProjectivization :
    Continuous (toProjectivization : Module.Ray K V → ℙ K V) :=
  continuous_iff.2 <| by
    simpa only [toProjectivization_rayOfNeZero] using
      Projectivization.continuous_mk continuous_subtypeVal _

/-- Sending a ray to its line is an open quotient map. -/
theorem isOpenQuotientMap_toProjectivization [ContinuousConstSMul Kˣ V] :
    IsOpenQuotientMap (toProjectivization : Module.Ray K V → ℙ K V) := by
  refine ⟨toProjectivization_surjective, continuous_toProjectivization, ?_⟩
  refine .of_comp isQuotientMap_rayOfNeZero.continuous isQuotientMap_rayOfNeZero.surjective ?_
  -- The line of the ray of `v` is the line of `v`.
  have h : (toProjectivization ∘ fun v : {v : V // v ≠ 0} ↦ rayOfNeZero K (v : V) v.property) =
      Projectivization.mk' K := by
    ext v
    simp [Projectivization.mk'_eq_mk]
  rw [h]
  exact Projectivization.isOpenMap_mk'

end PartialOrder

section LinearOrder

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
  [AddCommGroup V] [Module K V] [TopologicalSpace V]

/-- **An open hemisphere is an affine chart**: the projection to projective space restricts to a
homeomorphism from the hemisphere of a continuous linear form `f` onto the affine chart where `f`
does not vanish. The inverse sends a line to the ray of its representative on which `f` is one. -/
noncomputable def _root_.LinearMap.openHemisphereHomeomorph [ContinuousInv₀ K] [ContinuousSMul K V]
    (f : V →ₗ[K] K) (hf : Continuous f) :
    openHemisphere f ≃ₜ Projectivization.linearProjectionDomain f where
  toFun x := ⟨toProjectivization x, (bijOn_toProjectivization_openHemisphere f).mapsTo x.property⟩
  invFun y := ⟨_, rayOfNeZero_normalizedRep_mem_openHemisphere y.property⟩
  left_inv x := by
    have hx := (bijOn_toProjectivization_openHemisphere f).mapsTo x.property
    exact Subtype.ext <| (bijOn_toProjectivization_openHemisphere f).injOn
      (rayOfNeZero_normalizedRep_mem_openHemisphere hx) x.property (by simp [hx])
  right_inv y := Subtype.ext <| by simp [y.property]
  continuous_toFun := (continuous_toProjectivization.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_rayOfNeZero (continuousOn_iff_continuous_domRestrict.1
    (Projectivization.continuousOn_normalizedRep hf)) _).subtype_mk _

@[simp]
theorem _root_.LinearMap.coe_openHemisphereHomeomorph_apply [ContinuousInv₀ K] [ContinuousSMul K V]
    (f : V →ₗ[K] K) (hf : Continuous f) (x : openHemisphere f) :
    (f.openHemisphereHomeomorph hf x : ℙ K V) = toProjectivization x :=
  (rfl)

@[simp]
theorem _root_.LinearMap.coe_openHemisphereHomeomorph_symm_apply [ContinuousInv₀ K]
    [ContinuousSMul K V] (f : V →ₗ[K] K) (hf : Continuous f)
    (y : Projectivization.linearProjectionDomain f) :
    ((f.openHemisphereHomeomorph hf).symm y : Module.Ray K V) =
      rayOfNeZero K (Projectivization.normalizedRep f y)
        (Projectivization.normalizedRep_ne_zero y.property) :=
  (rfl)

/-- **The opposite hemisphere is the same affine chart**: the projection to projective space also
restricts to a homeomorphism from the hemisphere of `-f` onto the affine chart where `f` does not
vanish. It is the antipodal map followed by `LinearMap.openHemisphereHomeomorph`, so its inverse
sends a line to the opposite of the ray of its representative on which `f` is one. -/
noncomputable def _root_.LinearMap.openHemisphereNegHomeomorph [ContinuousInv₀ K]
    [ContinuousSMul K V] (f : V →ₗ[K] K) (hf : Continuous f) :
    openHemisphere (-f) ≃ₜ Projectivization.linearProjectionDomain f :=
  have : ContinuousNeg V := .of_continuousConstSMul K V
  ((Homeomorph.neg (Module.Ray K V)).subtype fun _ ↦ by
    rw [Homeomorph.coe_neg, neg_mem_openHemisphere_iff]).trans (f.openHemisphereHomeomorph hf)

@[simp]
theorem _root_.LinearMap.coe_openHemisphereNegHomeomorph_apply [ContinuousInv₀ K]
    [ContinuousSMul K V] (f : V →ₗ[K] K) (hf : Continuous f) (x : openHemisphere (-f)) :
    (f.openHemisphereNegHomeomorph hf x : ℙ K V) = toProjectivization x := by
  simp [LinearMap.openHemisphereNegHomeomorph]

@[simp]
theorem _root_.LinearMap.coe_openHemisphereNegHomeomorph_symm_apply [ContinuousInv₀ K]
    [ContinuousSMul K V] (f : V →ₗ[K] K) (hf : Continuous f)
    (y : Projectivization.linearProjectionDomain f) :
    ((f.openHemisphereNegHomeomorph hf).symm y : Module.Ray K V) =
      -rayOfNeZero K (Projectivization.normalizedRep f y)
        (Projectivization.normalizedRep_ne_zero y.property) := by
  simp [LinearMap.openHemisphereNegHomeomorph]

/-- **The sphere of rays double covers projective space**: the projection is the quotient covering
of the antipodal action of `ℤˣ`, when continuous linear forms separate the points of `V`. -/
theorem isQuotientCoveringMap_toProjectivization [ClosedIicTopology K]
    [ContinuousConstSMul Kˣ V] [SeparatingDual K V] :
    IsQuotientCoveringMap (toProjectivization : Module.Ray K V → ℙ K V) ℤˣ := by
  have : ContinuousNeg V :=
    ⟨by simpa using continuous_const_smul (T := V) (-1 : Kˣ)⟩
  exact {
    __ := isOpenQuotientMap_toProjectivization.isQuotientMap
    continuous_const_smul u := by
      rcases Int.units_eq_one_or u with rfl | rfl
      · simpa only [one_smul] using continuous_id'
      · simpa only [neg_one_intUnits_smul] using continuous_neg
    apply_eq_iff_mem_orbit := toProjectivization_eq_iff.trans mem_orbit_intUnits_iff.symm
    disjoint x := by
      obtain ⟨f, hf, hx⟩ := exists_mem_openHemisphere x
      refine ⟨_, (isOpen_openHemisphere hf).mem_nhds hx, fun u ↦ ?_⟩
      rintro ⟨_, ⟨y, hy, rfl⟩, hy'⟩
      refine (Int.units_eq_one_or u).resolve_right ?_
      rintro rfl
      simp only [neg_one_intUnits_smul, neg_mem_openHemisphere_iff] at hy'
      exact (disjoint_openHemisphere_neg _).notMem_of_mem_left hy hy' }

/-- The projection from the sphere of rays to projective space is a covering map, when continuous
linear forms separate the points of `V`. -/
theorem isCoveringMap_toProjectivization [ClosedIicTopology K]
    [ContinuousConstSMul Kˣ V] [SeparatingDual K V] :
    IsCoveringMap (toProjectivization : Module.Ray K V → ℙ K V) :=
  isQuotientCoveringMap_toProjectivization.isCoveringMap

/-- **The space of rays is Hausdorff** when continuous linear forms separate the points of `V`,
being a covering space of projective space. -/
instance instT2Space [OrderClosedTopology K] [ContinuousMul K] [ContinuousConstSMul Kˣ V]
    [SeparatingDual K V] : T2Space (Module.Ray K V) :=
  isCoveringMap_toProjectivization.t2Space

end LinearOrder

end Module.Ray
