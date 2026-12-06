/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Projectivization.Basic
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Representatives of projective points normalized by a linear form

Let `f` be a linear form on a vector space `V` over a division ring `K`. At a point `x` of `ℙ K V`
where `f` does not vanish, that is a point of `Projectivization.linearProjectionDomain f`, the
line `x` meets the affine hyperplane `f = 1` in exactly one vector, the representative
`(f x.rep)⁻¹ • x.rep` of `x` (`Projectivization.normalizedRep f x`,
`Projectivization.eq_normalizedRep_of_mem_submodule`). For `V = K^{n+1}` and `f` a coordinate
form this is the representative of the standard affine chart whose coordinate is `1`.

When `V` is a topological vector space and `f` is continuous, the normalized representative
depends continuously on the point over the open set where `f` does not vanish
(`Projectivization.continuousOn_normalizedRep`). It is therefore a nowhere-vanishing continuous
section of the tautological line `x ↦ x.submodule` over that set: a local frame of the tautological
line of a projective space, and, through the charts of a projective bundle, of the tautological
line of a projective bundle.

## Main definitions

* `Projectivization.normalizedRep f x`: the representative `(f x.rep)⁻¹ • x.rep` of `x`.

## Main results

* `Projectivization.normalizedRep_mk`: in homogeneous coordinates it is `(f v)⁻¹ • v`.
* `Projectivization.apply_normalizedRep`: `f` takes the value `1` on it where `f` does not vanish.
* `Projectivization.mk_normalizedRep`, `Projectivization.span_singleton_normalizedRep`: there it
  represents the point and spans its line.
* `Projectivization.eq_normalizedRep_of_mem_submodule`: it is the only vector of the line on which
  `f` takes the value `1`.
* `Projectivization.continuousOn_normalizedRep`: it depends continuously on the point where `f`
  does not vanish.
-/

public section

open Set Topology
open scoped LinearAlgebra.Projectivization

namespace Projectivization

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- The representative `(f x.rep)⁻¹ • x.rep` of a point `x` of `ℙ K V` normalized by a linear
form `f`. Where `f` does not vanish at `x` it is the unique vector of the line `x` on which `f`
takes the value `1` (`Projectivization.eq_normalizedRep_of_mem_submodule`); elsewhere it is `0`. -/
noncomputable def normalizedRep (f : V →ₗ[K] K) (x : ℙ K V) : V :=
  (f x.rep)⁻¹ • x.rep

theorem normalizedRep_def (f : V →ₗ[K] K) (x : ℙ K V) :
    normalizedRep f x = (f x.rep)⁻¹ • x.rep :=
  (rfl)

/-- In homogeneous coordinates the normalized representative of `[v]` is `(f v)⁻¹ • v`, whatever
the representative `v`. -/
@[simp]
theorem normalizedRep_mk (f : V →ₗ[K] K) {v : V} (hv : v ≠ 0) :
    normalizedRep f (mk K v hv) = (f v)⁻¹ • v := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K v hv
  rw [normalizedRep_def, ← ha, Units.smul_def, map_smul, smul_eq_mul, mul_inv_rev, mul_smul,
    inv_smul_smul₀ a.ne_zero]

/-- The normalized representative lies on the line of the point. -/
theorem normalizedRep_mem_submodule (f : V →ₗ[K] K) (x : ℙ K V) :
    normalizedRep f x ∈ x.submodule := by
  induction x using ind with | h v hv =>
  rw [normalizedRep_mk, submodule_mk]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)

/-- Where `f` does not vanish, it takes the value `1` on the normalized representative. -/
theorem apply_normalizedRep {f : V →ₗ[K] K} {x : ℙ K V} (hx : x ∈ linearProjectionDomain f) :
    f (normalizedRep f x) = 1 := by
  rw [mem_linearProjectionDomain_iff] at hx
  rw [normalizedRep_def, map_smul, smul_eq_mul, inv_mul_cancel₀ hx]

/-- Where `f` does not vanish, the normalized representative is nonzero. -/
theorem normalizedRep_ne_zero {f : V →ₗ[K] K} {x : ℙ K V} (hx : x ∈ linearProjectionDomain f) :
    normalizedRep f x ≠ 0 := fun h ↦ by
  simpa [h] using apply_normalizedRep hx

/-- Where `f` does not vanish, the normalized representative represents the point. -/
@[simp]
theorem mk_normalizedRep {f : V →ₗ[K] K} {x : ℙ K V} (hx : x ∈ linearProjectionDomain f) :
    mk K (normalizedRep f x) (normalizedRep_ne_zero hx) = x :=
  mem_submodule_iff.1 (normalizedRep_mem_submodule f x) _

/-- Where `f` does not vanish, the normalized representative spans the line of the point. -/
theorem span_singleton_normalizedRep {f : V →ₗ[K] K} {x : ℙ K V}
    (hx : x ∈ linearProjectionDomain f) : K ∙ normalizedRep f x = x.submodule := by
  conv_rhs => rw [← mk_normalizedRep hx]
  rw [submodule_mk]

/-- **The normalized representative is unique**: a vector of the line `x` on which `f` takes the
value `1` is the normalized representative of `x`. -/
theorem eq_normalizedRep_of_mem_submodule {f : V →ₗ[K] K} {x : ℙ K V} {v : V}
    (hv : v ∈ x.submodule) (hfv : f v = 1) : v = normalizedRep f x := by
  induction x using ind with | h w hw =>
  rw [submodule_mk, Submodule.mem_span_singleton] at hv
  obtain ⟨c, rfl⟩ := hv
  rw [map_smul, smul_eq_mul] at hfv
  rw [normalizedRep_mk, eq_inv_of_mul_eq_one_left hfv]

variable [TopologicalSpace K] [ContinuousInv₀ K] [TopologicalSpace V]
  [ContinuousSMul K V]

/-- **The normalized representative is continuous** on the open set of points where the continuous
linear form `f` does not vanish (`Projectivization.isOpen_linearProjectionDomain`). -/
theorem continuousOn_normalizedRep {f : V →ₗ[K] K} (hf : Continuous f) :
    ContinuousOn (normalizedRep f) (linearProjectionDomain f) := by
  intro x hx
  obtain ⟨v, rfl⟩ := isOpenQuotientMap_mk'.surjective x
  refine ContinuousAt.continuousWithinAt ?_
  rw [← isOpenQuotientMap_mk'.continuousAt_comp_iff]
  -- Read through the quotient map, the normalized representative is `v ↦ (f v)⁻¹ • v`.
  have hfv : f v.val ≠ 0 := by
    simpa [mk'_eq_mk, mk_mem_linearProjectionDomain_iff] using hx
  refine (((hf.comp continuous_subtypeVal).continuousAt.inv₀ hfv).smul
    continuous_subtypeVal.continuousAt).congr (Filter.Eventually.of_forall fun w ↦ ?_)
  simp [mk'_eq_mk]

end Projectivization
