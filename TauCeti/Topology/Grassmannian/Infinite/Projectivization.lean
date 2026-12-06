/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Grassmannian.Infinite.Basic
public import TauCeti.Topology.Grassmannian.Projectivization

/-!
# Projective spaces as the finite stages of the rank-one infinite Grassmannian

The rank-one infinite Grassmannian `TauCeti.infiniteGrassmannian 𝕜 1` is the infinite projective
space over `𝕜` (`RP∞` for `ℝ`, `CP∞` for `ℂ`). Composing the comparison
`TauCeti.finiteGrassmannian.projectivizationHomeomorph` of `ℙ(𝕜ⁿ⁺¹)` with `Gr₁(𝕜ⁿ⁺¹)` and the
stage inclusion `Gr₁(𝕜ⁿ⁺¹) → Gr₁(𝕜^∞)` gives the stage
`TauCeti.infiniteGrassmannian.projectivizationStage 𝕜 n : ℙ(𝕜ⁿ⁺¹) → Gr₁(𝕜^∞)`, sending a line to
the same line in `ℕ →₀ 𝕜` (`TauCeti.infiniteGrassmannian.coe_projectivizationStage`). Its images
exhaust the infinite Grassmannian
(`TauCeti.infiniteGrassmannian.iUnion_range_projectivizationStage`), `ℙ(𝕜¹)` goes to the
basepoint (`TauCeti.infiniteGrassmannian.projectivizationStage_zero`), and over `ℝ` or `ℂ` the
stages are closed embeddings
(`TauCeti.infiniteGrassmannian.isClosedEmbedding_projectivizationStage`).

The sphere-quotient models `RPⁿ` and `CPⁿ` reach `RP∞` and `CP∞` through these stages
(`TauCeti.RealProjectiveSpace.toInfiniteGrassmannian`,
`TauCeti.ComplexProjectiveSpace.toInfiniteGrassmannian`).

## References

* J. Milnor and J. Stasheff, *Characteristic Classes*, §5 and §14 (`RP∞` and `CP∞` as the unions
  of the finite projective spaces).
-/

public section

noncomputable section

open Set Topology
open scoped LinearAlgebra.Projectivization

namespace TauCeti.infiniteGrassmannian

section Field

variable (𝕜 : Type*) [Field 𝕜] [TopologicalSpace 𝕜] (n : ℕ)

/-- **The stage `ℙ(𝕜ⁿ⁺¹) → Gr₁(𝕜^∞)`**: a line of `𝕜ⁿ⁺¹`, viewed in `ℕ →₀ 𝕜` through the
coordinate inclusion. -/
def projectivizationStage : C(ℙ 𝕜 (Fin (n + 1) → 𝕜), infiniteGrassmannian 𝕜 1) :=
  finiteGrassmannian.toInfiniteContinuousMap.comp
    (finiteGrassmannian.projectivizationHomeomorph 𝕜 (n + 1)).toContinuousMap

variable {𝕜 n}

/-- The stage `ℙ(𝕜ⁿ⁺¹) → Gr₁(𝕜^∞)` is the comparison with `Gr₁(𝕜ⁿ⁺¹)` followed by the stage
inclusion. -/
theorem projectivizationStage_apply (p : ℙ 𝕜 (Fin (n + 1) → 𝕜)) :
    projectivizationStage 𝕜 n p =
      (finiteGrassmannian.projectivizationHomeomorph 𝕜 (n + 1) p).toInfinite :=
  (rfl)

/-- The stage `ℙ(𝕜ⁿ⁺¹) → Gr₁(𝕜^∞)` sends a line to its image under the coordinate inclusion. -/
@[simp]
theorem coe_projectivizationStage (p : ℙ 𝕜 (Fin (n + 1) → 𝕜)) :
    (projectivizationStage 𝕜 n p).val = p.submodule.map (Finsupp.coordinateInclusion (n + 1)) := by
  rw [projectivizationStage_apply, finiteGrassmannian.coe_toInfinite,
    finiteGrassmannian.coe_projectivizationHomeomorph]

variable (𝕜 n)

/-- The range of the stage `ℙ(𝕜ⁿ⁺¹) → Gr₁(𝕜^∞)` is the range of the finite Grassmannian
`Gr₁(𝕜ⁿ⁺¹)`: the lines of functions vanishing from coordinate `n + 1` on
(`TauCeti.finiteGrassmannian.mem_range_toInfinite_iff`). -/
theorem range_projectivizationStage :
    range (projectivizationStage 𝕜 n) =
      range (finiteGrassmannian.toInfinite : finiteGrassmannian 𝕜 1 (n + 1) → _) :=
  (finiteGrassmannian.projectivizationHomeomorph 𝕜 (n + 1)).surjective.range_comp _

/-- **The stages `ℙ(𝕜ⁿ⁺¹)` exhaust `Gr₁(𝕜^∞)`.** -/
theorem iUnion_range_projectivizationStage :
    ⋃ n, range (projectivizationStage 𝕜 n) = univ := by
  refine eq_univ_of_forall fun W ↦ mem_iUnion.2 ?_
  obtain ⟨m, V, rfl⟩ := exists_toInfinite_eq W
  rw [← finiteGrassmannian.toInfinite_ambientStabilization V]
  exact ⟨m, by rw [range_projectivizationStage]; exact mem_range_self _⟩

/-- `ℙ(𝕜¹)` is the basepoint of `Gr₁(𝕜^∞)`, the line of the first coordinate vector. -/
theorem projectivizationStage_zero (p : ℙ 𝕜 (Fin 1 → 𝕜)) :
    projectivizationStage 𝕜 0 p = basepoint 𝕜 1 := by
  refine Subtype.ext ?_
  rw [projectivizationStage_apply, finiteGrassmannian.coe_toInfinite,
    finiteGrassmannian.coe_eq_top, coe_basepoint, Submodule.map_top,
    Finsupp.range_coordinateInclusion]

end Field

/-- Over the real or complex numbers, the stage `ℙ(𝕜ⁿ⁺¹) → Gr₁(𝕜^∞)` is a closed embedding. -/
theorem isClosedEmbedding_projectivizationStage (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    IsClosedEmbedding (projectivizationStage 𝕜 n) :=
  finiteGrassmannian.isClosedEmbedding_toInfinite.comp
    (finiteGrassmannian.projectivizationHomeomorph 𝕜 (n + 1)).isClosedEmbedding

end TauCeti.infiniteGrassmannian
