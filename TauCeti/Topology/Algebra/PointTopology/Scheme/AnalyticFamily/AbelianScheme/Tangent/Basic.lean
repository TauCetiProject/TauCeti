/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.AbelianScheme.Lattice
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Uniformization.Tangent

/-!
# The tangent space at zero of a complex abelian scheme

Let `A` be an abelian scheme over `Spec ℂ`, with its uniformisation `exp : ℂᵍ → A(ℂ)` and period
lattice `Λ = ker exp` (`TauCeti.AlgebraicGeometry.AbelianScheme.periodLattice`). The uniformising
space `ℂᵍ` is the tangent space of the complex Lie group `A(ℂ)` at zero, and `exp` is its
exponential map, so `Λ` is the kernel of the exponential of `A(ℂ)`. The map of period lattices
induced by a homomorphism is the restriction of its derivative at zero.

## Main definitions

* `TauCeti.AlgebraicGeometry.AbelianScheme.tangentEquiv`: the isomorphism of `ℂᵍ` with the tangent
  space of `A(ℂ)` at zero.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.uniformization_eq_mulInvariantExp`: the uniformisation
  is the exponential map.
* `TauCeti.AlgebraicGeometry.AbelianScheme.mem_periodLattice_iff_mulInvariantExp_eq_one`: the
  period lattice is the kernel of the exponential map.
* `TauCeti.AlgebraicGeometry.AbelianScheme.tangentEquiv_periodLatticeMap`: maps of period lattices
  are derivatives.

## References

* Stanford VIGRE notes, *Complex theory of abelian varieties* (2004), Theorem 1.8 and § 1.2,
  pp. 2–4, <https://math.stanford.edu/~conrad/vigregroup/vigre04/abvaran.pdf>.
* D. Mumford, *Abelian Varieties*, §§1–2, for the uniformisation of a complex abelian variety by
  the exponential map of its tangent space at `0`.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry MonObj

open scoped ContDiff Manifold TauCeti.PointTopology

namespace TauCeti.AlgebraicGeometry.AbelianScheme

open TauCeti.SchemePointTopology

attribute [local instance] lieGroup_real_points LieGroup.minSmoothness_of_isRCLikeNormedField

variable (A : AbelianScheme (Spec (.of ℂ)))

/-- **The uniformising space of a complex abelian scheme is its tangent space at zero**: the
derivative at `0` of the uniformisation `ℂᵍ → A(ℂ)` is an isomorphism with the tangent space at the
zero point of the complex Lie group `A(ℂ)`. -/
def tangentEquiv :
    (Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ) ≃L[ℂ]
      TangentSpace 𝓘(ℂ, Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ)
        (1 : Points (R := ℂ) A.toOver.hom) :=
  A.isUniformization_uniformization.tangentEquiv _

/-- The identification with the tangent space at zero is the one given by the chosen
uniformisation. -/
theorem tangentEquiv_def :
    A.tangentEquiv = A.isUniformization_uniformization.tangentEquiv _ :=
  (rfl)

/-- **The uniformisation of a complex abelian scheme is the exponential map** of the complex Lie
group `A(ℂ)`, on its tangent space at zero. -/
theorem uniformization_eq_mulInvariantExp
    (v : Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ) :
    (A.uniformization v).toMul =
      mulInvariantExp (I := 𝓘(ℝ, Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ))
        (A.tangentEquiv v) :=
  A.isUniformization_uniformization.toMul_eq_mulInvariantExp v

/-- **The period lattice of a complex abelian scheme is the kernel of the exponential map** of
`A(ℂ)`. -/
theorem mem_periodLattice_iff_mulInvariantExp_eq_one
    {v : Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ} :
    v ∈ A.periodLattice ↔
      mulInvariantExp (I := 𝓘(ℝ, Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ))
        (G := Points (R := ℂ) A.toOver.hom) (A.tangentEquiv v) = 1 :=
  A.isUniformization_uniformization.mem_ker_iff_mulInvariantExp_eq_one

variable {A} {B : AbelianScheme (Spec (.of ℂ))}

/-- **The map of period lattices is the derivative at zero**: for a homomorphism `f : A ⟶ B` of
complex abelian schemes and a period `x` of `A`, the tangent vector of the period
`periodLatticeMap f x` of `B` is the image of that of `x` under the derivative of `f` at zero. -/
theorem tangentEquiv_periodLatticeMap (f : A ⟶ B) (x : A.periodLattice) :
    B.tangentEquiv (periodLatticeMap f x) =
      mfderiv 𝓘(ℂ, Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ)
        𝓘(ℂ, Fin (B.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ)
        (map (R := ℂ) (toOverHom f).left (Over.w (toOverHom f))) 1 (A.tangentEquiv x) := by
  rw [coe_periodLatticeMap_apply]
  exact A.isUniformization_uniformization.tangentEquiv_linearLift B.isUniformization_uniformization
    (toOverHom f) x

end TauCeti.AlgebraicGeometry.AbelianScheme
