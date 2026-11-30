/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.UnitBall
public import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Basic
import TauCeti.Analysis.Normed.Field.UnitSphere
import TauCeti.Analysis.Normed.Ring.CompactMonoid
import Mathlib.Topology.Algebra.ClopenNhdofOne
import TauCeti.Analysis.Normed.Algebra.NoSmallSubgroups
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Which powers `n ↦ a ^ n` extend continuously to `ℤ̂`

An element `a` of a topological monoid `M` is the value at `zHat.gen` of a continuous homomorphism
`ℤ̂ → M` exactly when `n ↦ a ^ n` extends continuously from `ℤ` to `ℤ̂`. This is the hypothesis
under which an unramified character `Φ ↦ a` of the absolute Galois group of a local field exists.
Every element of finite order of a Hausdorff monoid extends
(`TauCeti.zHat.exists_hom_gen_of_isOfFinOrder`): it generates a finite discrete group, to which
`zHat.lift` applies. This file decides the question in three cases.

* **Normed division rings.** A continuous homomorphism from a compact group such as `ℤ̂` into a
  normed division ring takes values of norm `1`
  (`ContinuousMonoidHom.norm_apply_eq_one_of_compactSpace_of_group`). Conversely, in a proper
  ultrametric normed division ring, such as a finite extension of `ℚ_ℓ`, the unit sphere is a
  compact totally disconnected group, so every `a` with `‖a‖ = 1` lifts. Hence `n ↦ a ^ n` extends
  exactly when `a` is a unit of the valuation ring.
* **Discrete groups.** The image of the compact group `ℤ̂` in a discrete group is finite, so `a`
  has finite order (`ContinuousMonoidHom.isOfFinOrder_apply_of_compactSpace`). In particular an
  element of infinite order, such as `1 + ℓ` in a discrete group, never extends.
* **Normed rings without small subgroups.** In a normed ring whose norm is homogeneous under
  integer scalars, such as `ℂ`, a continuous homomorphism `ψ : ℤ̂ → A` maps an open subgroup of
  `ℤ̂` into the ball of radius `1 / 2` around `1`, which contains no nontrivial subgroup
  (`TauCeti.eq_one_of_forall_norm_pow_sub_one_le`). That open subgroup has finite index `m`, so
  `ψ(gen) ^ m = 1`. Hence in `ℂ`, `n ↦ α ^ n` extends exactly when `α` is a root of unity.

## Main results

* `TauCeti.zHat.exists_hom_gen_iff_norm_eq_one`: in a proper ultrametric normed division ring,
  `n ↦ a ^ n` extends continuously to `ℤ̂` iff `‖a‖ = 1`.
* `TauCeti.zHat.exists_hom_gen_iff_isOfFinOrder`: in a discrete group, `n ↦ a ^ n` extends
  continuously to `ℤ̂` iff `a` has finite order.
* `TauCeti.zHat.exists_hom_gen_iff_isOfFinOrder_of_normSMulClass`: in a normed ring whose norm is
  homogeneous under integer scalars, such as `ℂ`, `n ↦ a ^ n` extends continuously to `ℤ̂` iff `a`
  has finite order.

## References

* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*, Invent. Math.
  211 (2018), 297–433; arXiv:1207.4224v2, pp. 7–8.
-/

public section

open Metric

namespace TauCeti

namespace zHat

universe u v

/-- **Elements of finite order extend to `ℤ̂`.** In a Hausdorff monoid, an element `a` of finite
order is the value at `zHat.gen` of a continuous homomorphism `ℤ̂ → M`: the cyclic group generated
by `a` is finite, hence discrete, and `zHat.lift` applies to it. -/
theorem exists_hom_gen_of_isOfFinOrder {M : Type v} [Monoid M] [TopologicalSpace M] [T2Space M]
    {a : M} (ha : IsOfFinOrder a) : ∃ ψ : zHat.{u} →ₜ* M, ψ gen = a := by
  have : Finite (Subgroup.zpowers ha.unit) := (Units.isOfFinOrder_val.1 ha).finite_zpowers
  let val : Mˣ →ₜ* M := ⟨Units.coeHom M, Units.continuous_val⟩
  refine ⟨(val.comp (ContinuousMonoidHom.subgroupSubtype _)).comp
    (lift ⟨ha.unit, Subgroup.mem_zpowers _⟩), ?_⟩
  simp only [ContinuousMonoidHom.comp_toFun, lift_gen, ContinuousMonoidHom.subgroupSubtype_apply]
  rfl

section NormedDivisionRing

variable {𝕜 : Type v} [NormedDivisionRing 𝕜]

/-- **Extension to `ℤ̂` in a local field.** In a proper ultrametric normed division ring (for
example a finite extension of `ℚ_ℓ`), `n ↦ a ^ n` extends to a continuous homomorphism `ℤ̂ → 𝕜`
exactly when `‖a‖ = 1`, that is when `a` is a unit of the valuation ring. -/
theorem exists_hom_gen_iff_norm_eq_one [ProperSpace 𝕜] [IsUltrametricDist 𝕜] (a : 𝕜) :
    (∃ ψ : zHat.{u} →ₜ* 𝕜, ψ gen = a) ↔ ‖a‖ = 1 := by
  refine ⟨fun ⟨ψ, hψ⟩ ↦ hψ ▸ ψ.norm_apply_eq_one_of_compactSpace_of_group gen, fun ha ↦ ?_⟩
  let s : sphere (0 : 𝕜) 1 := ⟨a, by simpa using ha⟩
  refine ⟨(ContinuousMonoidHom.unitSphereSubtype 𝕜).comp (lift s), ?_⟩
  rw [_root_.ContinuousMonoidHom.comp_toFun, lift_gen, ContinuousMonoidHom.unitSphereSubtype_apply]

end NormedDivisionRing

section Discrete

variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- **Extension to `ℤ̂` in a discrete group.** In a discrete group, `n ↦ a ^ n` extends to a
continuous homomorphism `ℤ̂ → G` exactly when `a` has finite order. -/
theorem exists_hom_gen_iff_isOfFinOrder (a : G) :
    (∃ ψ : zHat.{u} →ₜ* G, ψ gen = a) ↔ IsOfFinOrder a :=
  ⟨fun ⟨ψ, hψ⟩ ↦ hψ ▸ ψ.isOfFinOrder_apply_of_compactSpace gen, exists_hom_gen_of_isOfFinOrder⟩

end Discrete

section NormedRing

variable {A : Type v} [NormedRing A] [NormSMulClass ℤ A]

/-- **Values of continuous homomorphisms `ℤ̂ → A` have finite order** in a normed ring whose norm
is homogeneous under integer scalars, such as `ℂ`: `ψ` maps an open subgroup of finite index `m`
into the ball of radius `1 / 2` around `1`, which contains no nontrivial subgroup, so
`ψ(gen) ^ m = 1`. -/
theorem isOfFinOrder_of_exists_hom_gen {a : A} (h : ∃ ψ : zHat.{u} →ₜ* A, ψ gen = a) :
    IsOfFinOrder a := by
  obtain ⟨ψ, rfl⟩ := h
  have hU : IsOpen ((fun x ↦ ‖ψ x - 1‖) ⁻¹' Set.Iio (1 / 2)) :=
    isOpen_Iio.preimage (by fun_prop)
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU (by simp)
  have : H.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨H.toSubgroup.index,
    Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, ?_⟩
  rw [← map_pow]
  refine eq_one_of_forall_norm_pow_sub_one_le one_half_lt_one fun n ↦ ?_
  rw [← map_pow]
  exact (hH (H.toSubgroup.pow_mem (H.toSubgroup.pow_index_mem gen) n)).le

/-- **Extension to `ℤ̂` in a normed ring.** In a normed ring whose norm is homogeneous under
integer scalars, such as `ℂ`, `n ↦ a ^ n` extends to a continuous homomorphism `ℤ̂ → A` exactly
when `a` has finite order; in `ℂ`, when `a` is a root of unity. -/
theorem exists_hom_gen_iff_isOfFinOrder_of_normSMulClass (a : A) :
    (∃ ψ : zHat.{u} →ₜ* A, ψ gen = a) ↔ IsOfFinOrder a :=
  ⟨isOfFinOrder_of_exists_hom_gen, exists_hom_gen_of_isOfFinOrder⟩

end NormedRing

end zHat

end TauCeti
