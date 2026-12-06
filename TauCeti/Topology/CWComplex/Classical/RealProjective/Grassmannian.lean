/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Projectivization
public import TauCeti.Topology.CWComplex.Classical.RealProjective.Inclusion
public import TauCeti.Topology.Grassmannian.Infinite.Projectivization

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
topology. Composing `TauCeti.RealProjectiveSpace.homeomorphProjectivization` with the generic
stages `TauCeti.infiniteGrassmannian.projectivizationStage ℝ n : ℙ(ℝⁿ⁺¹) → RP∞` gives the stages
`TauCeti.RealProjectiveSpace.toInfiniteGrassmannian n : RPⁿ → RP∞`, sending the class of `x` to
the line spanned by `x` in `ℕ →₀ ℝ` (`TauCeti.RealProjectiveSpace.coe_toInfiniteGrassmannian_mk`).
They are compatible with the inclusions `RPⁿ → RPⁿ⁺¹`
(`TauCeti.RealProjectiveSpace.toInfiniteGrassmannian_inclusion`). That they are closed embeddings
exhausting `RP∞`, with `RP⁰` at the basepoint, is stated once for the generic stages, in
`TauCeti.Topology.Grassmannian.Infinite.Projectivization`.

These are the finite-stage carriers through which the cohomology of `RPⁿ` computes that of `RP∞`.

## Main declarations

* `TauCeti.RealProjectiveSpace.homeomorphFiniteGrassmannian`: `RPⁿ ≃ₜ Gr₁(ℝⁿ⁺¹)`.
* `TauCeti.RealProjectiveSpace.toInfiniteGrassmannian`: the stage `RPⁿ → RP∞`.
* `TauCeti.RealProjectiveSpace.toInfiniteGrassmannian_inclusion`: the stages are compatible with
  the inclusions `RPⁿ → RPⁿ⁺¹`.

## References

* J. Milnor and J. Stasheff, *Characteristic Classes*, §5 (`RP∞` as the union of the `RPⁿ`).
* The construction and its API are adapted from the complex analogue
  `TauCeti.Topology.ComplexProjectiveSpace.Grassmannian` (the stages `CPⁿ → CP∞`).
-/

public section

noncomputable section

open Metric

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
`ℕ →₀ ℝ` through the coordinate inclusion. It is the generic stage
`TauCeti.infiniteGrassmannian.projectivizationStage` after `RPⁿ ≃ₜ ℙ(ℝⁿ⁺¹)`. -/
def toInfiniteGrassmannian : C(RealProjectiveSpace n, infiniteGrassmannian ℝ 1) :=
  (infiniteGrassmannian.projectivizationStage ℝ n).comp
    (homeomorphProjectivization n).toContinuousMap

/-- The stage `RPⁿ → RP∞` as a function: the generic stage
`TauCeti.infiniteGrassmannian.projectivizationStage` after `RPⁿ ≃ₜ ℙ(ℝⁿ⁺¹)`. Through it the
generic closed-embedding, range, exhaustion and basepoint lemmas apply to these stages. -/
theorem coe_toInfiniteGrassmannian :
    ⇑(toInfiniteGrassmannian n) =
      infiniteGrassmannian.projectivizationStage ℝ n ∘ homeomorphProjectivization n :=
  (rfl)

/-- The stage `RPⁿ → RP∞` is the comparison with `Gr₁(ℝⁿ⁺¹)` followed by the stage inclusion. -/
theorem toInfiniteGrassmannian_apply (p : RealProjectiveSpace n) :
    toInfiniteGrassmannian n p = (homeomorphFiniteGrassmannian n p).toInfinite :=
  infiniteGrassmannian.projectivizationStage_apply _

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

end TauCeti.RealProjectiveSpace
