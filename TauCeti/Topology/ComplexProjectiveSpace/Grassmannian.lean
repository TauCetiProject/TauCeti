/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ComplexProjectiveSpace.Inclusion
public import TauCeti.Topology.ComplexProjectiveSpace.Projectivization
public import TauCeti.Topology.Grassmannian.Infinite.Projectivization

/-!
# Complex projective spaces as the finite stages of `CP∞`

The sphere-quotient model `CPⁿ` of complex projective space
(`TauCeti.ComplexProjectiveSpace n`), which carries the CW structure, is homeomorphic to the
rank-one finite Grassmannian `Gr₁(ℂⁿ⁺¹)`
(`TauCeti.ComplexProjectiveSpace.homeomorphFiniteGrassmannian`): compose
`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization` with
`TauCeti.finiteGrassmannian.projectivizationHomeomorph`. The class of a unit vector `x` goes to
the line `ℂ ∙ x`.

The infinite complex projective space `CP∞` is the rank-one infinite Grassmannian
`TauCeti.infiniteGrassmannian ℂ 1`, the union of the finite stages `Gr₁(ℂᵐ)` with the final
topology. Composing `TauCeti.ComplexProjectiveSpace.homeomorphProjectivization` with the generic
stages `TauCeti.infiniteGrassmannian.projectivizationStage ℂ n : ℙ(ℂⁿ⁺¹) → CP∞` gives the stages
`TauCeti.ComplexProjectiveSpace.toInfiniteGrassmannian n : CPⁿ → CP∞`, sending the class of `x` to
the line spanned by `x` in `ℕ →₀ ℂ`
(`TauCeti.ComplexProjectiveSpace.coe_toInfiniteGrassmannian_mk`). That they are closed embeddings
exhausting `CP∞`, with `CP⁰` at the basepoint, is stated once for the generic stages, in
`TauCeti.Topology.Grassmannian.Infinite.Projectivization`.

These are the finite-stage carriers through which the cellular homology of `CPⁿ` computes the
homology of `CP∞`.

## Main declarations

* `TauCeti.ComplexProjectiveSpace.homeomorphFiniteGrassmannian`: `CPⁿ ≃ₜ Gr₁(ℂⁿ⁺¹)`.
* `TauCeti.ComplexProjectiveSpace.toInfiniteGrassmannian`: the stage `CPⁿ → CP∞`.
* `TauCeti.ComplexProjectiveSpace.toInfiniteGrassmannian_inclusion`: the stages are compatible
  with the inclusions `CPⁿ → CPⁿ⁺¹`.

## References

* J. Milnor and J. Stasheff, *Characteristic Classes*, §5 and §14 (`CP∞` as the union of the
  `CPⁿ`).
-/

public section

noncomputable section

open Metric
open scoped LinearAlgebra.Projectivization

namespace TauCeti.ComplexProjectiveSpace

variable (n : ℕ)

/-- **`CPⁿ` is the rank-one finite Grassmannian of `ℂⁿ⁺¹`**: the class of a unit vector goes to
the line it spans (`TauCeti.ComplexProjectiveSpace.coe_homeomorphFiniteGrassmannian_mk`). -/
def homeomorphFiniteGrassmannian : ComplexProjectiveSpace n ≃ₜ finiteGrassmannian ℂ 1 (n + 1) :=
  (homeomorphProjectivization n).trans (finiteGrassmannian.projectivizationHomeomorph ℂ (n + 1))

/-- The homeomorphism `CPⁿ ≃ₜ Gr₁(ℂⁿ⁺¹)` sends the class of a unit vector `x` to the line
`ℂ ∙ x`. -/
@[simp]
theorem coe_homeomorphFiniteGrassmannian_mk (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    (homeomorphFiniteGrassmannian n (mk n x)).val =
      Submodule.span ℂ {WithLp.ofLp (x : EuclideanSpace ℂ (Fin (n + 1)))} := by
  rw [homeomorphFiniteGrassmannian, Homeomorph.trans_apply, homeomorphProjectivization_mk,
    finiteGrassmannian.coe_projectivizationHomeomorph, Projectivization.submodule_mk]

/-- The homeomorphism `CPⁿ ≃ₜ Gr₁(ℂⁿ⁺¹)` sends the point of `CPⁿ` of a line `p` of
`ℙ ℂ (Fin (n + 1) → ℂ)`, under `TauCeti.ComplexProjectiveSpace.homeomorphProjectivization`, to the
line `p` itself. -/
@[simp]
theorem coe_homeomorphFiniteGrassmannian_homeomorphProjectivization_symm
    (p : ℙ ℂ (Fin (n + 1) → ℂ)) :
    (homeomorphFiniteGrassmannian n ((homeomorphProjectivization n).symm p)).val =
      p.submodule := by
  rw [homeomorphFiniteGrassmannian, Homeomorph.trans_apply, Homeomorph.apply_symm_apply,
    finiteGrassmannian.coe_projectivizationHomeomorph]

/-- The inverse of `CPⁿ ≃ₜ Gr₁(ℂⁿ⁺¹)` sends the line `ℂ ∙ x` of a unit vector `x` to its class. -/
@[simp]
theorem homeomorphFiniteGrassmannian_symm_mk (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (h : Module.finrank ℂ
      (Submodule.span ℂ {WithLp.ofLp (x : EuclideanSpace ℂ (Fin (n + 1)))}) = 1) :
    (homeomorphFiniteGrassmannian n).symm
        ⟨Submodule.span ℂ {WithLp.ofLp (x : EuclideanSpace ℂ (Fin (n + 1)))}, h⟩ = mk n x :=
  (homeomorphFiniteGrassmannian n).symm_apply_eq.2
    (Subtype.ext (coe_homeomorphFiniteGrassmannian_mk n x).symm)

/-- **The inclusion `CPⁿ → CPⁿ⁺¹` is ambient stabilization** `Gr₁(ℂⁿ⁺¹) → Gr₁(ℂⁿ⁺²)`, appending a
zero last coordinate, under the homeomorphisms `CPᵐ ≃ₜ Gr₁(ℂᵐ⁺¹)`. -/
theorem homeomorphFiniteGrassmannian_inclusion (p : ComplexProjectiveSpace n) :
    homeomorphFiniteGrassmannian (n + 1) (inclusion n p) =
      (homeomorphFiniteGrassmannian n p).ambientStabilization := by
  induction p using ComplexProjectiveSpace.inductionOn with | h x => ?_
  refine Subtype.ext ?_
  rw [inclusion_mk, coe_homeomorphFiniteGrassmannian_mk, ← finiteGrassmannian.ambientInclusion_succ,
    finiteGrassmannian.coe_ambientInclusion, coe_homeomorphFiniteGrassmannian_mk,
    Submodule.map_span, Set.image_singleton]
  -- Appending a zero coordinate to `x` in `ℓ²` is zero extension of its coordinates.
  congr 2
  ext i
  simp

/-- **The stage `CPⁿ → CP∞`**: the line of `ℂⁿ⁺¹` represented by a point of `CPⁿ`, viewed in
`ℕ →₀ ℂ` through the coordinate inclusion. It is the generic stage
`TauCeti.infiniteGrassmannian.projectivizationStage` after `CPⁿ ≃ₜ ℙ(ℂⁿ⁺¹)`. -/
def toInfiniteGrassmannian : C(ComplexProjectiveSpace n, infiniteGrassmannian ℂ 1) :=
  (infiniteGrassmannian.projectivizationStage ℂ n).comp
    (homeomorphProjectivization n).toContinuousMap

/-- The stage `CPⁿ → CP∞` as a function: the generic stage
`TauCeti.infiniteGrassmannian.projectivizationStage` after `CPⁿ ≃ₜ ℙ(ℂⁿ⁺¹)`. Through it the
generic closed-embedding, range, exhaustion and basepoint lemmas apply to these stages. -/
theorem coe_toInfiniteGrassmannian :
    ⇑(toInfiniteGrassmannian n) =
      infiniteGrassmannian.projectivizationStage ℂ n ∘ homeomorphProjectivization n :=
  (rfl)

/-- The stage `CPⁿ → CP∞` is the comparison with `Gr₁(ℂⁿ⁺¹)` followed by the stage inclusion. -/
theorem toInfiniteGrassmannian_apply (p : ComplexProjectiveSpace n) :
    toInfiniteGrassmannian n p = (homeomorphFiniteGrassmannian n p).toInfinite :=
  infiniteGrassmannian.projectivizationStage_apply _

/-- The stage `CPⁿ → CP∞` sends the class of a unit vector `x` to the line spanned by `x` in
`ℕ →₀ ℂ`. -/
@[simp]
theorem coe_toInfiniteGrassmannian_mk (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    (toInfiniteGrassmannian n (mk n x)).val = Submodule.span ℂ
      {Finsupp.coordinateInclusion (R := ℂ) (n + 1)
        (WithLp.ofLp (x : EuclideanSpace ℂ (Fin (n + 1))))} := by
  rw [toInfiniteGrassmannian_apply, finiteGrassmannian.coe_toInfinite,
    coe_homeomorphFiniteGrassmannian_mk, Submodule.map_span, Set.image_singleton]

/-- **The stages `CPⁿ → CP∞` are compatible with the inclusions `CPⁿ → CPⁿ⁺¹`.** -/
@[simp]
theorem toInfiniteGrassmannian_inclusion (p : ComplexProjectiveSpace n) :
    toInfiniteGrassmannian (n + 1) (inclusion n p) = toInfiniteGrassmannian n p := by
  rw [toInfiniteGrassmannian_apply, homeomorphFiniteGrassmannian_inclusion,
    finiteGrassmannian.toInfinite_ambientStabilization, toInfiniteGrassmannian_apply]

end TauCeti.ComplexProjectiveSpace
