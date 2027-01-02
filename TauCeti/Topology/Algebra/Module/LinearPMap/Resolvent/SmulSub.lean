/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.LinearAlgebra.LinearPMap.SmulSub
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

/-!
# The shifts of a partial linear map, through its resolvent

Let `A` be a partial linear map on a topological module `X` and `z` a point of its resolvent set.
The resolvent `R = R_A(z) = (z I - A)⁻¹` is a linear equivalence from `X` onto `dom A`, whose
inverse is the shift `z I - A` (`LinearPMap.resolventEquivDomain`). For every scalar `w`, the shift
`w I - A : dom A → X` composed with `R` is the continuous operator

`(w I - A) R = 1 - (z - w) R`

(`LinearPMap.smulSub_resolvent`). So the shift and this operator have the same range
(`LinearPMap.range_one_sub_smul_resolvent`), and `R` maps the kernel of the operator isomorphically
onto the kernel of the shift (`LinearPMap.kerOneSubSmulResolventEquiv`). No norm, completeness,
closedness or self-adjointness is needed beyond the existence of the resolvent point `z`.

## Main declarations

* `LinearPMap.resolventEquivDomain`: the resolvent as a linear equivalence `X ≃ dom A`.
* `LinearPMap.smulSub_resolvent`: `(w I - A) R_A(z) y = y - (z - w) R_A(z) y`.
* `LinearPMap.range_one_sub_smul_resolvent`: the ranges of `1 - (z - w) R_A(z)` and of
  `w I - A` coincide.
* `LinearPMap.kerOneSubSmulResolventEquiv`: the resolvent maps the kernel of
  `1 - (z - w) R_A(z)` isomorphically onto that of `w I - A`.
* `LinearPMap.finiteDimensional_ker_one_sub_smul_resolvent_iff`: the two kernels are
  finite-dimensional together.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS 2009, §6.4, proof of Theorem 6.19.
-/

public section

namespace LinearPMap

section CommRing

variable {𝕜 X : Type*} [CommRing 𝕜] [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]
  {A : X →ₗ.[𝕜] X} {z : 𝕜}

/-- **The shift on the range of the resolvent.** For `z` in the resolvent set of `A` and every
scalar `w`, `(w I - A) R_A(z) y = y - (z - w) R_A(z) y`. -/
theorem smulSub_resolvent (hz : z ∈ A.continuousResolventSet) (w : 𝕜) (y : X) :
    A.smulSub w ⟨A.resolvent z y, A.resolvent_mem_domain z y⟩ =
      y - (z - w) • A.resolvent z y := by
  rw [smulSub_apply, apply_resolvent hz, sub_smul]
  abel

/-- The resolvent at a point `z` of the resolvent set, as a linear equivalence from `X` onto the
domain of `A`; its inverse is the shift `z I - A`. -/
noncomputable def resolventEquivDomain (hz : z ∈ A.continuousResolventSet) :
    X ≃ₗ[𝕜] A.domain :=
  .ofLinearMap ((A.resolvent z : X →ₗ[𝕜] X).codRestrict A.domain fun y ↦ by
      rw [ContinuousLinearMap.coe_coe]
      exact A.resolvent_mem_domain z y)
    (A.smulSub z)
    (LinearMap.ext fun x ↦ Subtype.ext (by simp [resolvent_smul_sub_apply hz x]))
    (LinearMap.ext fun y ↦ by
      have hy : (A.resolvent z : X →ₗ[𝕜] X).codRestrict A.domain (A.resolvent_mem_domain z) y =
          ⟨A.resolvent z y, A.resolvent_mem_domain z y⟩ :=
        Subtype.ext (by rw [LinearMap.codRestrict_apply, ContinuousLinearMap.coe_coe])
      rw [LinearMap.comp_apply, LinearMap.id_apply, smulSub_apply, hy]
      exact smul_sub_apply_resolvent hz y)

/-- The equivalence `LinearPMap.resolventEquivDomain` acts as the resolvent. -/
@[simp]
theorem coe_resolventEquivDomain_apply (hz : z ∈ A.continuousResolventSet) (y : X) :
    (resolventEquivDomain hz y : X) = A.resolvent z y :=
  (rfl)

/-- The inverse of `LinearPMap.resolventEquivDomain` is the shift `z I - A`. -/
@[simp]
theorem resolventEquivDomain_symm_apply (hz : z ∈ A.continuousResolventSet) (x : A.domain) :
    (resolventEquivDomain hz).symm x = z • (x : X) - A x :=
  smulSub_apply z A x

variable [IsTopologicalAddGroup X] [ContinuousConstSMul 𝕜 X]

/-- The shift `w I - A` composed with the resolvent at `z` is `1 - (z - w) R_A(z)`. -/
private theorem smulSub_comp_resolventEquivDomain (hz : z ∈ A.continuousResolventSet) (w : 𝕜) :
    (A.smulSub w).comp (resolventEquivDomain hz : X →ₗ[𝕜] A.domain) =
      ((1 - (z - w) • A.resolvent z : X →L[𝕜] X) : X →ₗ[𝕜] X) :=
  LinearMap.ext fun y ↦ by
    have hy : resolventEquivDomain hz y = ⟨A.resolvent z y, A.resolvent_mem_domain z y⟩ :=
      Subtype.ext (coe_resolventEquivDomain_apply hz y)
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hy, smulSub_resolvent hz]
    simp

/-- The continuous operator `1 - (z - w) R_A(z)` has the same range as the shift `w I - A`, for `z`
in the resolvent set of `A`. -/
theorem range_one_sub_smul_resolvent (hz : z ∈ A.continuousResolventSet) (w : 𝕜) :
    LinearMap.range ((1 - (z - w) • A.resolvent z : X →L[𝕜] X) : X →ₗ[𝕜] X) =
      LinearMap.range (A.smulSub w) := by
  rw [← smulSub_comp_resolventEquivDomain hz w,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]

/-- For `z` in the resolvent set of `A`, the resolvent maps the kernel of the continuous operator
`1 - (z - w) R_A(z)` isomorphically onto the kernel of the shift `w I - A`. -/
noncomputable def kerOneSubSmulResolventEquiv (hz : z ∈ A.continuousResolventSet) (w : 𝕜) :
    LinearMap.ker ((1 - (z - w) • A.resolvent z : X →L[𝕜] X) : X →ₗ[𝕜] X) ≃ₗ[𝕜]
      LinearMap.ker (A.smulSub w) :=
  (resolventEquivDomain hz).ofSubmodules _ _ <| by
    rw [← smulSub_comp_resolventEquivDomain hz w, LinearMap.ker_comp]
    exact Submodule.map_comap_eq_of_surjective (resolventEquivDomain hz).surjective _

/-- The equivalence `LinearPMap.kerOneSubSmulResolventEquiv` acts as the resolvent. This is not a
`simp` lemma: `simp` rewrites the coercion `X →L[𝕜] X → X →ₗ[𝕜] X` in the type of `y`. -/
theorem coe_kerOneSubSmulResolventEquiv_apply (hz : z ∈ A.continuousResolventSet) (w : 𝕜)
    (y : LinearMap.ker ((1 - (z - w) • A.resolvent z : X →L[𝕜] X) : X →ₗ[𝕜] X)) :
    ((kerOneSubSmulResolventEquiv hz w y : A.domain) : X) = A.resolvent z y :=
  (rfl)

end CommRing

section Field

variable {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]
  [IsTopologicalAddGroup X] [ContinuousConstSMul 𝕜 X] {A : X →ₗ.[𝕜] X} {z : 𝕜}

/-- The continuous operator `1 - (z - w) R_A(z)` has finite-dimensional kernel exactly when the
shift `w I - A` has, for `z` in the resolvent set of `A`. -/
theorem finiteDimensional_ker_one_sub_smul_resolvent_iff (hz : z ∈ A.continuousResolventSet)
    (w : 𝕜) :
    FiniteDimensional 𝕜 (LinearMap.ker ((1 - (z - w) • A.resolvent z : X →L[𝕜] X) : X →ₗ[𝕜] X)) ↔
      FiniteDimensional 𝕜 (LinearMap.ker (A.smulSub w)) :=
  Module.Finite.equiv_iff (kerOneSubSmulResolventEquiv hz w)

end Field

end LinearPMap
