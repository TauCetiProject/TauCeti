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
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Which powers `n ↦ a ^ n` extend continuously to `ℤ̂`

An element `a` of a topological monoid `M` is the value at `zHat.gen` of a continuous homomorphism
`ℤ̂ → M` exactly when `n ↦ a ^ n` extends continuously from `ℤ` to `ℤ̂`. This is the hypothesis
under which an unramified character `Φ ↦ a` of the absolute Galois group of a local field exists.
This file decides it in two cases.

* **Normed division rings.** A continuous homomorphism from a compact group such as `ℤ̂` into a
  normed division ring takes values of norm `1`
  (`ContinuousMonoidHom.norm_apply_eq_one_of_compactSpace_of_group`). Conversely, in a proper
  ultrametric normed division ring, such as a finite extension of `ℚ_ℓ`, the unit sphere is a
  compact totally disconnected group, so every `a` with `‖a‖ = 1` lifts. Hence `n ↦ a ^ n` extends
  exactly when `a` is a unit of the valuation ring.
* **Discrete groups.** The image of the compact group `ℤ̂` in a discrete group is finite, so `a`
  has finite order (`ContinuousMonoidHom.isOfFinOrder_apply_of_compactSpace`). Conversely
  an element of finite order generates a finite discrete group, to which `zHat.lift` applies. In
  particular an element of infinite order, such as `1 + ℓ` in a discrete group, never extends.

## Main results

* `TauCeti.zHat.exists_hom_gen_iff_norm_eq_one`: in a proper ultrametric normed division ring,
  `n ↦ a ^ n` extends continuously to `ℤ̂` iff `‖a‖ = 1`.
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
    (∃ ψ : zHat.{u} →ₜ* G, ψ gen = a) ↔ IsOfFinOrder a := by
  refine ⟨fun ⟨ψ, hψ⟩ ↦ hψ ▸ ψ.isOfFinOrder_apply_of_compactSpace gen, fun ha ↦ ?_⟩
  have : Finite (Subgroup.zpowers a) := ha.finite_zpowers
  refine ⟨(ContinuousMonoidHom.subgroupSubtype (Subgroup.zpowers a)).comp
    (lift ⟨a, Subgroup.mem_zpowers a⟩), ?_⟩
  rw [_root_.ContinuousMonoidHom.comp_toFun, lift_gen, ContinuousMonoidHom.subgroupSubtype_apply]

end Discrete

end zHat

end TauCeti
