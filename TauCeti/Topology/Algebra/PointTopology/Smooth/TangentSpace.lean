/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Topology.Algebra.PointTopology.TangentSpace
import TauCeti.RingTheory.Kaehler.Section
import TauCeti.Topology.Algebra.PointTopology.Smooth.Chart

/-!
# The tangent space of the points of a smooth algebra

Let `K` be a complete nontrivially normed field, `A` a smooth `K`-algebra and `x : A →ₐ[K] K` a
point, with kernel `𝔪`. For an analytic chart `e` at `x`, the differential of the inverse chart
(`TauCeti.PointTopology.IsAnalyticChart.tangentMap`) is a linear isomorphism from the space of
coordinates onto the dual of the cotangent space `𝔪 ⧸ 𝔪 ^ 2`
(`TauCeti.PointTopology.IsAnalyticChart.tangentEquiv`). So the tangent space of the analytic space
of points is the Zariski tangent space, and differentiating the coordinate `a` evaluates a tangent
vector on the class of `a`. This does not depend on the chart: a change of charts acts on coordinate
vectors by its derivative
(`TauCeti.PointTopology.IsAnalyticChart.tangentEquiv_fderiv_symm_trans`).

Smoothness is needed. The only real point of `x ^ 2 + y ^ 2 = 0` is the origin, so there the
constant map to `ℝ ^ 0` is an analytic chart, while the cotangent space has dimension two.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  §4, p. 11.
* V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, vol. 1,
  second edition, §3.1.
-/

public section

namespace TauCeti.PointTopology.IsAnalyticChart

variable {K A E E' : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CommRing A]
  [Algebra K A] [Algebra.Smooth K A] [NormedAddCommGroup E] [NormedSpace K E]
  [NormedAddCommGroup E'] [NormedSpace K E'] {x : A →ₐ[K] K}
  {e : OpenPartialHomeomorph (A →ₐ[K] K) E} {e' : OpenPartialHomeomorph (A →ₐ[K] K) E'}

/-- For a smooth algebra over a complete field, the differential of the inverse of an analytic
chart at `x` is bijective: every functional on the cotangent space `𝔪 ⧸ 𝔪 ^ 2` is the differential
in exactly one coordinate direction. -/
theorem tangentMap_bijective (he : IsAnalyticChart e) (hx : x ∈ e.source) :
    Function.Bijective (he.tangentMap hx) := by
  refine ⟨he.tangentMap_injective hx, ?_⟩
  -- in a chart with as many coordinates as the dimension of the cotangent space, count dimensions
  obtain ⟨e₀, _, _, hx₀, -, -, -, he₀⟩ := Algebra.Smooth.exists_openPartialHomeomorph_points x
  have hs : Function.Surjective (he₀.tangentMap hx₀) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Module.finrank_fin_fun, Subspace.dual_finrank_eq])).1 (he₀.tangentMap_injective hx₀)
  intro ℓ
  obtain ⟨v, rfl⟩ := hs ℓ
  exact ⟨_, he₀.tangentMap_fderiv_symm_trans he hx₀ hx v⟩

/-- **The tangent space of the points of a smooth algebra.** For an analytic chart `e` at `x`, a
coordinate vector `v` corresponds to the functional on the cotangent space `𝔪 ⧸ 𝔪 ^ 2` at `x` that
sends the class of `a` to the derivative of the evaluation at `a` in the direction `v`. -/
noncomputable def tangentEquiv (he : IsAnalyticChart e) (hx : x ∈ e.source) :
    E ≃ₗ[K] Module.Dual K (RingHom.ker (x : A →+* K)).Cotangent :=
  .ofBijective (he.tangentMap hx) (he.tangentMap_bijective hx)

/-- The isomorphism `tangentEquiv` is the differential of the inverse chart. -/
@[simp]
theorem coe_tangentEquiv (he : IsAnalyticChart e) (hx : x ∈ e.source) :
    (he.tangentEquiv hx : E →ₗ[K] _) = he.tangentMap hx :=
  (rfl)

/-- The tangent vector of a coordinate vector `v`, on the class of an element `a` vanishing at `x`,
is the derivative of the evaluation at `a` in the direction `v`. -/
@[simp]
theorem tangentEquiv_toCotangent (he : IsAnalyticChart e) (hx : x ∈ e.source) (v : E)
    (a : RingHom.ker (x : A →+* K)) :
    he.tangentEquiv hx v ((RingHom.ker (x : A →+* K)).toCotangent a) =
      fderiv K (fun w ↦ e.symm w a) (e x) v :=
  he.tangentMap_toCotangent hx v a

/-- **The tangent space does not depend on the chart**: a change of coordinates acts on coordinate
vectors by its derivative. -/
theorem tangentEquiv_fderiv_symm_trans (he : IsAnalyticChart e) (he' : IsAnalyticChart e')
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) (v : E) :
    he'.tangentEquiv hx' (fderiv K (e.symm.trans e') (e x) v) = he.tangentEquiv hx v :=
  he.tangentMap_fderiv_symm_trans he' hx hx' v

/-- An analytic chart at a point of a smooth algebra has as many coordinates as the dimension of the
cotangent space there. -/
theorem finrank_eq_finrank_cotangent (he : IsAnalyticChart e) (hx : x ∈ e.source) :
    Module.finrank K E = Module.finrank K (RingHom.ker (x : A →+* K)).Cotangent :=
  (he.tangentEquiv hx).finrank_eq.trans Subspace.dual_finrank_eq

end TauCeti.PointTopology.IsAnalyticChart
