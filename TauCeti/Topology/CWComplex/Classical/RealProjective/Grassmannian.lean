/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Projectivization
public import TauCeti.Topology.CWComplex.Classical.RealProjective.Inclusion
public import TauCeti.Topology.Grassmannian.Infinite.Basic
public import TauCeti.Topology.Grassmannian.Projectivization

/-!
# Real projective spaces as the finite stages of `RP∞`

The sphere-quotient model `RPⁿ` of real projective space (`TauCeti.RealProjectiveSpace n`), which
carries the CW structure, is homeomorphic to the rank-one finite Grassmannian `Gr₁(ℝⁿ⁺¹)`
(`TauCeti.RealProjectiveSpace.homeomorphFiniteGrassmannian`): compose
`TauCeti.RealProjectiveSpace.homeomorphProjectivization` with
`TauCeti.finiteGrassmannian.projectivizationHomeomorph`. The class of a unit vector `x` goes to
the line `ℝ ∙ x`. Under these homeomorphisms the inclusion `RPⁿ → RPⁿ⁺¹`
(`TauCeti.RealProjectiveSpace.inclusion`) is ambient stabilization `Gr₁(ℝⁿ⁺¹) → Gr₁(ℝⁿ⁺²)`
(`TauCeti.RealProjectiveSpace.homeomorphFiniteGrassmannian_inclusion`).

The infinite real projective space `RP∞` is the rank-one infinite Grassmannian
`TauCeti.infiniteGrassmannian ℝ 1`, the union of the finite stages `Gr₁(ℝᵐ)` with the final
topology. Composing with the stage inclusions gives the closed embeddings
`TauCeti.RealProjectiveSpace.toInfiniteGrassmannian n : RPⁿ → RP∞`, sending the class of `x` to
the line spanned by `x` in `ℕ →₀ ℝ` (`TauCeti.RealProjectiveSpace.coe_toInfiniteGrassmannian_mk`).
They are compatible with the inclusions `RPⁿ → RPⁿ⁺¹`
(`TauCeti.RealProjectiveSpace.toInfiniteGrassmannian_inclusion`), their images exhaust `RP∞`
(`TauCeti.RealProjectiveSpace.iUnion_range_toInfiniteGrassmannian`), and `RP⁰` goes to the
basepoint (`TauCeti.RealProjectiveSpace.toInfiniteGrassmannian_zero`).

These are the finite-stage carriers through which the cohomology of `RPⁿ` computes that of `RP∞`.

## Main declarations

* `TauCeti.RealProjectiveSpace.homeomorphFiniteGrassmannian`: `RPⁿ ≃ₜ Gr₁(ℝⁿ⁺¹)`.
* `TauCeti.RealProjectiveSpace.toInfiniteGrassmannian`: the stage `RPⁿ → RP∞`, a closed embedding
  (`TauCeti.RealProjectiveSpace.isClosedEmbedding_toInfiniteGrassmannian`).
* `TauCeti.RealProjectiveSpace.toInfiniteGrassmannian_inclusion`: the stages are compatible with
  the inclusions `RPⁿ → RPⁿ⁺¹`.
* `TauCeti.RealProjectiveSpace.iUnion_range_toInfiniteGrassmannian`: the stages cover `RP∞`.

## References

* J. Milnor and J. Stasheff, *Characteristic Classes*, §5 (`RP∞` as the union of the `RPⁿ`).
* The construction and its API are adapted from the complex analogue
  `TauCeti.Topology.ComplexProjectiveSpace.Grassmannian` (the stages `CPⁿ → CP∞`).
-/

public section

noncomputable section

open Set Metric

namespace TauCeti.RealProjectiveSpace

variable (n : ℕ)

/-- **`RPⁿ` is the rank-one finite Grassmannian of `ℝⁿ⁺¹`**: the class of a unit vector goes to
the line it spans (`TauCeti.RealProjectiveSpace.coe_homeomorphFiniteGrassmannian_mk`). -/
def homeomorphFiniteGrassmannian : RealProjectiveSpace n ≃ₜ finiteGrassmannian ℝ 1 (n + 1) :=
  (homeomorphProjectivization n).trans (finiteGrassmannian.projectivizationHomeomorph ℝ (n + 1))

/-- The homeomorphism `RPⁿ ≃ₜ Gr₁(ℝⁿ⁺¹)` sends the class of a unit vector `x` to the line
`ℝ ∙ x`. -/
@[simp]
theorem coe_homeomorphFiniteGrassmannian_mk (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (homeomorphFiniteGrassmannian n (mk n x)).val =
      Submodule.span ℝ {WithLp.ofLp (x : EuclideanSpace ℝ (Fin (n + 1)))} := by
  rw [homeomorphFiniteGrassmannian, Homeomorph.trans_apply, homeomorphProjectivization_mk,
    finiteGrassmannian.coe_projectivizationHomeomorph, Projectivization.submodule_mk]

/-- The inverse of `RPⁿ ≃ₜ Gr₁(ℝⁿ⁺¹)` sends the line `ℝ ∙ x` of a unit vector `x` to its class. -/
@[simp]
theorem homeomorphFiniteGrassmannian_symm_mk (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (h : Module.finrank ℝ
      (Submodule.span ℝ {WithLp.ofLp (x : EuclideanSpace ℝ (Fin (n + 1)))}) = 1) :
    (homeomorphFiniteGrassmannian n).symm
        ⟨Submodule.span ℝ {WithLp.ofLp (x : EuclideanSpace ℝ (Fin (n + 1)))}, h⟩ = mk n x :=
  (homeomorphFiniteGrassmannian n).symm_apply_eq.2
    (Subtype.ext (coe_homeomorphFiniteGrassmannian_mk n x).symm)

/-- **The inclusion `RPⁿ → RPⁿ⁺¹` is ambient stabilization** `Gr₁(ℝⁿ⁺¹) → Gr₁(ℝⁿ⁺²)`, appending a
zero last coordinate, under the homeomorphisms `RPᵐ ≃ₜ Gr₁(ℝᵐ⁺¹)`. -/
theorem homeomorphFiniteGrassmannian_inclusion (p : RealProjectiveSpace n) :
    homeomorphFiniteGrassmannian (n + 1) (inclusion n p) =
      (homeomorphFiniteGrassmannian n p).ambientStabilization := by
  induction p using RealProjectiveSpace.inductionOn with | h x => ?_
  refine Subtype.ext ?_
  rw [inclusion_mk, coe_homeomorphFiniteGrassmannian_mk, ← finiteGrassmannian.ambientInclusion_succ,
    finiteGrassmannian.coe_ambientInclusion, coe_homeomorphFiniteGrassmannian_mk,
    Submodule.map_span, Set.image_singleton]
  -- Appending a zero coordinate to `x` in `ℓ²` is zero extension of its coordinates.
  congr 2
  ext i
  simp

/-- **The stage `RPⁿ → RP∞`**: the line of `ℝⁿ⁺¹` represented by a point of `RPⁿ`, viewed in
`ℕ →₀ ℝ` through the coordinate inclusion. -/
def toInfiniteGrassmannian : C(RealProjectiveSpace n, infiniteGrassmannian ℝ 1) :=
  finiteGrassmannian.toInfiniteContinuousMap.comp
    (homeomorphFiniteGrassmannian n).toContinuousMap

/-- The stage `RPⁿ → RP∞` is the comparison with `Gr₁(ℝⁿ⁺¹)` followed by the stage inclusion. -/
theorem toInfiniteGrassmannian_apply (p : RealProjectiveSpace n) :
    toInfiniteGrassmannian n p = (homeomorphFiniteGrassmannian n p).toInfinite :=
  (rfl)

/-- The stage `RPⁿ → RP∞` as a function: `toInfinite ∘ homeomorphFiniteGrassmannian n`. -/
theorem coe_toInfiniteGrassmannian :
    ⇑(toInfiniteGrassmannian n) =
      finiteGrassmannian.toInfinite ∘ homeomorphFiniteGrassmannian n :=
  funext (toInfiniteGrassmannian_apply n)

/-- The stage `RPⁿ → RP∞` sends the class of a unit vector `x` to the line spanned by `x` in
`ℕ →₀ ℝ`. -/
@[simp]
theorem coe_toInfiniteGrassmannian_mk (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (toInfiniteGrassmannian n (mk n x)).val = Submodule.span ℝ
      {Finsupp.coordinateInclusion (R := ℝ) (n + 1)
        (WithLp.ofLp (x : EuclideanSpace ℝ (Fin (n + 1))))} := by
  rw [toInfiniteGrassmannian_apply, finiteGrassmannian.coe_toInfinite,
    coe_homeomorphFiniteGrassmannian_mk, Submodule.map_span, Set.image_singleton]

/-- **The stages `RPⁿ → RP∞` are compatible with the inclusions `RPⁿ → RPⁿ⁺¹`.** -/
@[simp]
theorem toInfiniteGrassmannian_inclusion (p : RealProjectiveSpace n) :
    toInfiniteGrassmannian (n + 1) (inclusion n p) = toInfiniteGrassmannian n p := by
  rw [toInfiniteGrassmannian_apply, homeomorphFiniteGrassmannian_inclusion,
    finiteGrassmannian.toInfinite_ambientStabilization, toInfiniteGrassmannian_apply]

/-- The stage `RPⁿ → RP∞` is a closed embedding. -/
theorem isClosedEmbedding_toInfiniteGrassmannian :
    Topology.IsClosedEmbedding (toInfiniteGrassmannian n) :=
  coe_toInfiniteGrassmannian n ▸ finiteGrassmannian.isClosedEmbedding_toInfinite.comp
    (homeomorphFiniteGrassmannian n).isClosedEmbedding

/-- The range of the stage `RPⁿ → RP∞` is the range of the finite Grassmannian `Gr₁(ℝⁿ⁺¹)`: the
lines of functions vanishing from coordinate `n + 1` on
(`TauCeti.finiteGrassmannian.mem_range_toInfinite_iff`). -/
theorem range_toInfiniteGrassmannian :
    range (toInfiniteGrassmannian n) =
      range (finiteGrassmannian.toInfinite : finiteGrassmannian ℝ 1 (n + 1) → _) :=
  coe_toInfiniteGrassmannian n ▸ (homeomorphFiniteGrassmannian n).surjective.range_comp _

/-- **The stages `RPⁿ` exhaust `RP∞`.** -/
theorem iUnion_range_toInfiniteGrassmannian :
    ⋃ n, range (toInfiniteGrassmannian n) = univ := by
  refine eq_univ_of_forall fun W ↦ mem_iUnion.2 ?_
  obtain ⟨m, V, rfl⟩ := infiniteGrassmannian.exists_toInfinite_eq W
  rw [← finiteGrassmannian.toInfinite_ambientStabilization V]
  exact ⟨m, by rw [range_toInfiniteGrassmannian]; exact mem_range_self _⟩

/-- `RP⁰` is the basepoint of `RP∞`, the line of the first coordinate vector. -/
theorem toInfiniteGrassmannian_zero (p : RealProjectiveSpace 0) :
    toInfiniteGrassmannian 0 p = infiniteGrassmannian.basepoint ℝ 1 := by
  refine Subtype.ext ?_
  rw [toInfiniteGrassmannian_apply, finiteGrassmannian.coe_toInfinite,
    finiteGrassmannian.coe_eq_top, infiniteGrassmannian.coe_basepoint, Submodule.map_top,
    Finsupp.range_coordinateInclusion]

end TauCeti.RealProjectiveSpace
