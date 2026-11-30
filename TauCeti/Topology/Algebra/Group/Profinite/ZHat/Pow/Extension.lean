/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.UnitBall
public import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import TauCeti.Analysis.Normed.Field.UnitSphere
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Which powers `n ↦ a ^ n` extend continuously to `ℤ̂`

An element `a` of a topological monoid `M` is the value at `zHat.gen` of a continuous homomorphism
`ℤ̂ → M` exactly when `n ↦ a ^ n` extends continuously from `ℤ` to `ℤ̂`. This is the hypothesis
under which an unramified character `Φ ↦ a` of the absolute Galois group of a local field exists.
This file decides it in two cases.

* **Normed division rings.** In a normed division ring the image of the compact group `ℤ̂` is
  bounded, so `‖a‖ ^ n` and `‖a‖ ^ (-n)` are bounded and `‖a‖ = 1`. Conversely, in a proper
  ultrametric normed division ring, such as a finite extension of `ℚ_ℓ`, the unit sphere is a
  compact totally disconnected group, so every `a` with `‖a‖ = 1` lifts. Hence `n ↦ a ^ n` extends
  exactly when `a` is a unit of the valuation ring.
* **Discrete groups.** The kernel of a continuous homomorphism from `ℤ̂` to a discrete group is
  an open subgroup of a compact group, hence of finite index, so `a` has finite order. Conversely
  an element of finite order generates a finite discrete group, to which `zHat.lift` applies. In
  particular an element of infinite order, such as `1 + ℓ` in a discrete group, never extends.

## Main results

* `TauCeti.zHat.norm_eq_one_of_hom_gen`: in a normed division ring, `‖ψ zHat.gen‖ = 1`.
* `TauCeti.zHat.exists_hom_gen_iff_norm_eq_one`: in a proper ultrametric normed division ring,
  `n ↦ a ^ n` extends continuously to `ℤ̂` iff `‖a‖ = 1`.
* `TauCeti.zHat.isOfFinOrder_of_hom_gen`: in a discrete group, `ψ zHat.gen` has finite order.
* `TauCeti.zHat.exists_hom_gen_iff_isOfFinOrder`: in a discrete group, `n ↦ a ^ n` extends
  continuously to `ℤ̂` iff `a` has finite order.

## References

* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*, Invent. Math.
  211 (2018), 297–433; arXiv:1207.4224v2, pp. 7–8.
-/

public section

open Metric

namespace TauCeti

namespace zHat

universe u v

section NormedDivisionRing

variable {𝕜 : Type v} [NormedDivisionRing 𝕜]

/-- In a normed division ring, the value at the generator of a continuous homomorphism from `ℤ̂`
has norm at most `1`: the image of the compact group `ℤ̂` is bounded and contains every `a ^ n`. -/
theorem norm_le_one_of_hom_gen (ψ : zHat.{u} →ₜ* 𝕜) : ‖ψ gen‖ ≤ 1 := by
  have hK : IsCompact (Set.range ψ) := isCompact_range (map_continuous ψ)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
  by_contra! h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C h
  refine (hC _ ⟨gen ^ n, rfl⟩).not_gt ?_
  rwa [map_pow, norm_pow]

/-- **Values at the generator have norm one.** In a normed division ring, the value at the
generator of a continuous homomorphism from `ℤ̂` has norm `1`, since both it and its inverse, the
value at `zHat.gen⁻¹`, have norm at most `1`. -/
theorem norm_eq_one_of_hom_gen (ψ : zHat.{u} →ₜ* 𝕜) : ‖ψ gen‖ = 1 := by
  have h : ψ gen * ψ gen⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h₁ := norm_le_one_of_hom_gen ψ
  have h₂ : ‖ψ gen⁻¹‖ ≤ 1 := by
    simpa using norm_le_one_of_hom_gen (ψ.comp (lift (gen⁻¹ : zHat.{u}) : zHat.{u} →ₜ* zHat.{u}))
  have h₃ : ‖ψ gen‖ * ‖ψ gen⁻¹‖ = 1 := by rw [← norm_mul, h, norm_one]
  nlinarith [norm_nonneg (ψ gen), norm_nonneg (ψ gen⁻¹)]

/-- **Extension to `ℤ̂` in a local field.** In a proper ultrametric normed division ring (for
example a finite extension of `ℚ_ℓ`), `n ↦ a ^ n` extends to a continuous homomorphism `ℤ̂ → 𝕜`
exactly when `‖a‖ = 1`, that is when `a` is a unit of the valuation ring. -/
theorem exists_hom_gen_iff_norm_eq_one [ProperSpace 𝕜] [IsUltrametricDist 𝕜] (a : 𝕜) :
    (∃ ψ : zHat.{u} →ₜ* 𝕜, ψ gen = a) ↔ ‖a‖ = 1 := by
  refine ⟨fun ⟨ψ, hψ⟩ ↦ hψ ▸ norm_eq_one_of_hom_gen ψ, fun ha ↦ ?_⟩
  let s : sphere (0 : 𝕜) 1 := ⟨a, by simpa using ha⟩
  refine ⟨(ContinuousMonoidHom.unitSphereSubtype 𝕜).comp (lift s), ?_⟩
  rw [_root_.ContinuousMonoidHom.comp_toFun, lift_gen, ContinuousMonoidHom.unitSphereSubtype_apply]

end NormedDivisionRing

section Discrete

variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- **Values at the generator have finite order in a discrete group.** The kernel of a continuous
homomorphism from `ℤ̂` to a discrete group is an open subgroup of a compact group, so it has finite
index `n`, and `gen ^ n` lies in it. -/
theorem isOfFinOrder_of_hom_gen (ψ : zHat.{u} →ₜ* G) : IsOfFinOrder (ψ gen) := by
  set H := ψ.toMonoidHom.ker
  have : H.FiniteIndex := OpenSubgroup.finiteIndex_toSubgroup
    ⟨H, (isOpen_discrete ({1} : Set G)).preimage (map_continuous ψ)⟩
  have hmem : gen ^ H.index ∈ H := Subgroup.pow_index_mem H _
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨H.index,
    Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, ?_⟩
  rw [← map_pow]
  exact MonoidHom.mem_ker.1 hmem

/-- **Extension to `ℤ̂` in a discrete group.** In a discrete group, `n ↦ a ^ n` extends to a
continuous homomorphism `ℤ̂ → G` exactly when `a` has finite order. -/
theorem exists_hom_gen_iff_isOfFinOrder (a : G) :
    (∃ ψ : zHat.{u} →ₜ* G, ψ gen = a) ↔ IsOfFinOrder a := by
  refine ⟨fun ⟨ψ, hψ⟩ ↦ hψ ▸ isOfFinOrder_of_hom_gen ψ, fun ha ↦ ?_⟩
  have : Finite (Subgroup.zpowers a) := ha.finite_zpowers
  refine ⟨(ContinuousMonoidHom.subgroupSubtype (Subgroup.zpowers a)).comp
    (lift ⟨a, Subgroup.mem_zpowers a⟩), ?_⟩
  rw [_root_.ContinuousMonoidHom.comp_toFun, lift_gen, ContinuousMonoidHom.subgroupSubtype_apply]

end Discrete

end zHat

end TauCeti
