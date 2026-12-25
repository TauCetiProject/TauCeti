/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Topology.Algebra.PointTopology.Smooth.TangentSpace

/-!
# The tangent space at the identity of the points of a smooth affine group

Let `K` be a complete nontrivially normed field and `G = Spec H` a smooth affine group, or monoid,
over `K`. The identity of `G(K)` is the counit of `H`, and `TauCeti.Bialgebra.CotangentSpace K H` is
the cotangent space there. So for an analytic chart `e` of `G(K)` at the identity,
`TauCeti.PointTopology.IsAnalyticChart.tangentEquiv` identifies the space of coordinates with the
`K`-linear dual of this cotangent space, and the derivative of a coordinate `h ∈ H` evaluates a
tangent vector on the cotangent class of `h`
(`TauCeti.PointTopology.IsAnalyticChart.tangentEquiv_cotangentMap`).

Through `Derivation.cotangentLinearEquiv` this compares the tangent space of `G(K)` at the identity
with the Lie algebra of `G`, the derivations of `H` with values in the counit module: a coordinate
vector `v` acts on `H` by differentiating evaluations in the direction `v`
(`TauCeti.PointTopology.IsAnalyticChart.algEquivSelf_cotangentLinearEquiv_tangentEquiv_apply`). The
characteristic of `K` is arbitrary.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  §4, p. 11.
* V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, vol. 1,
  second edition, §3.1.
-/

public section

namespace TauCeti.PointTopology.IsAnalyticChart

variable {K H E : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CommRing H]
  [_root_.Bialgebra K H] [Algebra.Smooth K H] [NormedAddCommGroup E] [NormedSpace K E]
  {e : OpenPartialHomeomorph (H →ₐ[K] K) E}

/-- **The tangent space at the identity of `G(K)`.** The tangent vector of a coordinate vector `v`
sends the cotangent class of `h` to the derivative of the coordinate `h` in the direction `v`. -/
@[simp]
theorem tangentEquiv_cotangentMap (he : IsAnalyticChart e)
    (h₁ : _root_.Bialgebra.counitAlgHom K H ∈ e.source) (v : E) (h : H) :
    he.tangentEquiv h₁ v (Bialgebra.cotangentMap K H h) =
      fderiv K (fun w ↦ e.symm w h) (e (_root_.Bialgebra.counitAlgHom K H)) v := by
  rw [Bialgebra.cotangentMap_apply]
  refine (he.tangentEquiv_toCotangent h₁ v _).trans ?_
  simp [fderiv_sub_const]

/-- The derivation of `H` attached to a coordinate vector `v` differentiates evaluations in the
direction `v`. -/
theorem algEquivSelf_cotangentLinearEquiv_tangentEquiv_apply (he : IsAnalyticChart e)
    (h₁ : _root_.Bialgebra.counitAlgHom K H ∈ e.source) (v : E) (h : H) :
    Bialgebra.CounitAlgebra.algEquivSelf K H K
        (Derivation.cotangentLinearEquiv (he.tangentEquiv h₁ v) h) =
      fderiv K (fun w ↦ e.symm w h) (e (_root_.Bialgebra.counitAlgHom K H)) v := by
  rw [Derivation.algEquivSelf_cotangentLinearEquiv_apply, tangentEquiv_cotangentMap]

end TauCeti.PointTopology.IsAnalyticChart
