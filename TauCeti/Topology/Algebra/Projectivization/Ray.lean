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

/-!
# The sphere of rays double covers projective space

Let `V` be a topological vector space over an ordered topological field `K`. The map
`Module.Ray.toProjectivization : Module.Ray K V → ℙ K V` sending a ray to its line is continuous and
open. When continuous linear forms separate the points of `V`, for instance for a real normed space,
it is the quotient covering of the antipodal action of `ℤˣ = {1, -1}`, and the space of rays is
Hausdorff.

The reason is the same in both cases: a continuous linear form `f` that is positive on a ray `x`
gives the open hemisphere `Module.Ray.openHemisphere f` containing `x`, which is disjoint from its
antipodal image. The projection restricts to a homeomorphism from this hemisphere onto the affine
chart `Projectivization.linearProjectionDomain f`, whose inverse sends a line to the ray of its
representative on which `f` is one.

## Main definitions

* `Module.Ray.openHemisphereHomeomorph`: an open hemisphere is homeomorphic to the affine chart.

## Main results

* `Module.Ray.isOpenQuotientMap_toProjectivization`: the projection is an open quotient map.
* `Module.Ray.isOpen_openHemisphere`: open hemispheres of continuous linear forms are open.
* `Module.Ray.instT2Space`: the space of rays is Hausdorff.
* `Module.Ray.isQuotientCoveringMap_toProjectivization`: the projection is the quotient covering of
  the antipodal action, and in particular a covering map
  (`Module.Ray.isCoveringMap_toProjectivization`).

## References

* P.-L. Blayac, G. Viaggi, *Divisible convex sets with properly embedded cones*, Publ. Math. IHÉS
  141 (2025), 99–189, §3.1, which treats convex sets in the sphere of rays.
-/

public section

open Set Topology
open scoped LinearAlgebra.Projectivization

namespace Module.Ray

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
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

section Topology

variable [TopologicalSpace K]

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

/-- **The space of rays is Hausdorff** when continuous linear forms separate the points of `V`:
rays on different lines are separated in projective space, and opposite rays by opposite
hemispheres. -/
instance instT2Space [OrderClosedTopology K] [ContinuousMul K] [ContinuousConstSMul K V]
    [SeparatingDual K V] : T2Space (Module.Ray K V) where
  t2 x y hxy := by
    have : ContinuousNeg V := .of_continuousConstSMul K V
    by_cases h : toProjectivization x = toProjectivization y
    · obtain rfl := (toProjectivization_eq_iff.1 h).resolve_left hxy
      obtain ⟨f, hf, hy⟩ := exists_mem_openHemisphere y
      have hf' : Continuous (-f) := (hf.comp continuous_neg).congr (map_neg f)
      exact ⟨_, _, isOpen_openHemisphere hf', isOpen_openHemisphere hf, by simpa using hy, hy,
        (disjoint_openHemisphere_neg f).symm⟩
    · exact separated_by_continuous continuous_toProjectivization h

/-- **An open hemisphere is an affine chart**: the projection to projective space restricts to a
homeomorphism from the hemisphere of a continuous linear form `f` onto the affine chart where `f`
does not vanish. The inverse sends a line to the ray of its representative on which `f` is one. -/
noncomputable def openHemisphereHomeomorph [ContinuousInv₀ K] [ContinuousSMul K V]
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
theorem coe_openHemisphereHomeomorph_apply [ContinuousInv₀ K] [ContinuousSMul K V]
    (f : V →ₗ[K] K) (hf : Continuous f) (x : openHemisphere f) :
    (openHemisphereHomeomorph f hf x : ℙ K V) = toProjectivization x :=
  (rfl)

@[simp]
theorem coe_openHemisphereHomeomorph_symm_apply [ContinuousInv₀ K] [ContinuousSMul K V]
    (f : V →ₗ[K] K) (hf : Continuous f) (y : Projectivization.linearProjectionDomain f) :
    ((openHemisphereHomeomorph f hf).symm y : Module.Ray K V) =
      rayOfNeZero K (Projectivization.normalizedRep f y)
        (Projectivization.normalizedRep_ne_zero y.property) :=
  (rfl)

/-- **The sphere of rays double covers projective space**: the projection is the quotient covering
of the antipodal action of `ℤˣ`, when continuous linear forms separate the points of `V`. -/
theorem isQuotientCoveringMap_toProjectivization [ClosedIicTopology K]
    [ContinuousConstSMul K V] [SeparatingDual K V] :
    IsQuotientCoveringMap (toProjectivization : Module.Ray K V → ℙ K V) ℤˣ := by
  have : ContinuousNeg V := .of_continuousConstSMul K V
  have hneg (y : Module.Ray K V) : (-1 : ℤˣ) • y = -y := by
    induction y using Module.Ray.ind with | h v hv => simp [Units.smul_def]
  exact {
    __ := isOpenQuotientMap_toProjectivization.isQuotientMap
    continuous_const_smul u := by
      rcases Int.units_eq_one_or u with rfl | rfl
      · simpa only [one_smul] using continuous_id'
      · simpa only [hneg] using continuous_neg
    apply_eq_iff_mem_orbit {x y} := by
      rw [toProjectivization_eq_iff, MulAction.mem_orbit_iff]
      refine ⟨?_, ?_⟩
      · rintro (rfl | rfl)
        exacts [⟨1, one_smul _ _⟩, ⟨-1, hneg _⟩]
      · rintro ⟨u, rfl⟩
        rcases Int.units_eq_one_or u with rfl | rfl
        exacts [.inl (one_smul _ _), .inr (hneg _)]
    disjoint x := by
      obtain ⟨f, hf, hx⟩ := exists_mem_openHemisphere x
      refine ⟨_, (isOpen_openHemisphere hf).mem_nhds hx, fun u ↦ ?_⟩
      rintro ⟨_, ⟨y, hy, rfl⟩, hy'⟩
      refine (Int.units_eq_one_or u).resolve_right ?_
      rintro rfl
      simp only [hneg, neg_mem_openHemisphere_iff] at hy'
      exact (disjoint_openHemisphere_neg _).notMem_of_mem_left hy hy' }

/-- The projection from the sphere of rays to projective space is a covering map, when continuous
linear forms separate the points of `V`. -/
theorem isCoveringMap_toProjectivization [ClosedIicTopology K]
    [ContinuousConstSMul K V] [SeparatingDual K V] :
    IsCoveringMap (toProjectivization : Module.Ray K V → ℙ K V) :=
  isQuotientCoveringMap_toProjectivization.isCoveringMap

end Topology

end Module.Ray
