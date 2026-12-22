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
the cotangent space there. In an analytic chart `e` of `G(K)` at the identity, the space of
coordinates is the `K`-linear dual of this cotangent space
(`TauCeti.PointTopology.IsAnalyticChart.tangentEquivOne`): the derivative of a coordinate `h ∈ H`
evaluates a tangent vector on the cotangent class of `h`.

Through `Derivation.cotangentLinearEquiv` this compares the tangent space of `G(K)` at the identity
with the Lie algebra of `G`, the derivations of `H` with values in the counit module: a coordinate
vector `v` acts on `H` by differentiating evaluations in the direction `v`
(`TauCeti.PointTopology.IsAnalyticChart.cotangentLinearEquiv_tangentEquivOne`). In particular an
analytic chart at the identity has as many coordinates as the dimension of the Lie algebra. The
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

/-- **The tangent space at the identity of `G(K)`.** For an analytic chart `e` at the identity, a
coordinate vector `v` corresponds to the functional on the cotangent space of `H` that sends the
class of `h` to the derivative of the evaluation at `h` in the direction `v`. -/
noncomputable def tangentEquivOne (he : IsAnalyticChart e)
    (h₁ : _root_.Bialgebra.counitAlgHom K H ∈ e.source) :
    E ≃ₗ[K] Module.Dual K (Bialgebra.CotangentSpace K H) :=
  he.tangentEquiv h₁

/-- The derivative of a coordinate `h` evaluates a tangent vector on the cotangent class of `h`. -/
@[simp]
theorem tangentEquivOne_cotangentMap (he : IsAnalyticChart e)
    (h₁ : _root_.Bialgebra.counitAlgHom K H ∈ e.source) (v : E) (h : H) :
    he.tangentEquivOne h₁ v (Bialgebra.cotangentMap K H h) =
      fderiv K (fun w ↦ e.symm w h) (e (_root_.Bialgebra.counitAlgHom K H)) v := by
  rw [Bialgebra.cotangentMap_apply]
  refine (he.tangentEquiv_toCotangent h₁ v _).trans ?_
  simp [fderiv_sub_const]

/-- The derivation of `H` attached to a coordinate vector `v` differentiates evaluations in the
direction `v`. -/
theorem cotangentLinearEquiv_tangentEquivOne (he : IsAnalyticChart e)
    (h₁ : _root_.Bialgebra.counitAlgHom K H ∈ e.source) (v : E) (h : H) :
    Bialgebra.CounitAlgebra.algEquivSelf K H K
        (Derivation.cotangentLinearEquiv (he.tangentEquivOne h₁ v) h) =
      fderiv K (fun w ↦ e.symm w h) (e (_root_.Bialgebra.counitAlgHom K H)) v := by
  rw [Derivation.algEquivSelf_cotangentLinearEquiv_apply, tangentEquivOne_cotangentMap]

/-- An analytic chart at the identity has as many coordinates as the dimension of the cotangent
space there. -/
theorem finrank_eq_finrank_cotangentSpace (he : IsAnalyticChart e)
    (h₁ : _root_.Bialgebra.counitAlgHom K H ∈ e.source) :
    Module.finrank K E = Module.finrank K (Bialgebra.CotangentSpace K H) :=
  he.finrank_eq_finrank_cotangent h₁

end TauCeti.PointTopology.IsAnalyticChart
