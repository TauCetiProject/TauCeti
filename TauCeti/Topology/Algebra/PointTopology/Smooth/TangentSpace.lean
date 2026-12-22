/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Topology.Algebra.PointTopology.AnalyticChart
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.RingTheory.Kaehler.Section
import TauCeti.Topology.Algebra.PointTopology.Smooth.Chart

/-!
# The tangent space of the points of a smooth algebra

Let `K` be a nontrivially normed field, `A` a `K`-algebra and `x : A →ₐ[K] K` a point, with kernel
`𝔪`. A family `f` of points through `x = f w` whose evaluations `z ↦ (f z) a` are differentiable at
`w` has a differential at `w`: the linear map that sends a direction `v` to the functional

`[a] ↦ D (z ↦ (f z) a) (w) v`

on the cotangent space `𝔪 ⧸ 𝔪 ^ 2` (`TauCeti.PointTopology.pointDifferential`). It is well defined
by the rule of Leibniz.

For a complete field `K`, a smooth algebra `A` and an analytic chart `e` at `x`, the differential of
the inverse chart is a linear isomorphism from the space of coordinates onto the dual of the
cotangent space (`TauCeti.PointTopology.IsAnalyticChart.tangentEquiv`). So the tangent space of the
analytic space of points is the Zariski tangent space, and differentiating the coordinate `a`
evaluates a tangent vector on the class of `a`. This does not depend on the chart: a change of
charts acts on coordinate vectors by its derivative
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

open Filter Topology

namespace TauCeti.PointTopology

variable {K A E E' F G : Type*} [NontriviallyNormedField K] [CommRing A] [Algebra K A]
  [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup E'] [NormedSpace K E']
  [NormedAddCommGroup F] [NormedSpace K F] [NormedAddCommGroup G] [NormedSpace K G]
  {x : A →ₐ[K] K}

section Differential

variable {f : F → A →ₐ[K] K} {w : F}

/-- The **differential** at `w` of a family `f` of points of `A` with differentiable evaluations and
`f w = x`. It sends a direction `v` to the functional on the cotangent space of `A` at `x` that
takes the class of `a` to the derivative of `z ↦ f z a` at `w` in the direction `v`. -/
noncomputable def pointDifferential (hx : f w = x)
    (hf : ∀ a, DifferentiableAt K (fun z ↦ f z a) w) :
    F →ₗ[K] Module.Dual K (RingHom.ker (x : A →+* K)).Cotangent where
  toFun v := (Ideal.Cotangent.lift
    ({ toFun := fun a ↦ fderiv K (fun z ↦ f z a) w v
       map_add' := fun a b ↦ by simp [fderiv_fun_add (hf a) (hf b)]
       map_smul' := fun c a ↦ by
        simp [fderiv_const_mul (hf a)] } :
      RingHom.ker (x : A →+* K) →ₗ[K] K) fun a b ↦ by
        have ha : f w a = 0 := hx ▸ a.property
        have hb : f w b = 0 := hx ▸ b.property
        simp [fderiv_fun_mul (hf a) (hf b), ha, hb])
  map_add' u v := by
    ext c
    obtain ⟨a, rfl⟩ := Ideal.toCotangent_surjective _ c
    simp
  map_smul' r v := by
    ext c
    obtain ⟨a, rfl⟩ := Ideal.toCotangent_surjective _ c
    simp

/-- The differential evaluated on the class of an element `a` vanishing at `x`. -/
@[simp]
theorem pointDifferential_toCotangent (hx : f w = x)
    (hf : ∀ a, DifferentiableAt K (fun z ↦ f z a) w) (v : F) (a : RingHom.ker (x : A →+* K)) :
    pointDifferential hx hf v ((RingHom.ker (x : A →+* K)).toCotangent a) =
      fderiv K (fun z ↦ f z a) w v := by
  simp [pointDifferential]

/-- A direction is in the kernel of the differential if and only if the derivatives of all
evaluations vanish in it. -/
theorem pointDifferential_eq_zero_iff (hx : f w = x)
    (hf : ∀ a, DifferentiableAt K (fun z ↦ f z a) w) {v : F} :
    pointDifferential hx hf v = 0 ↔ ∀ a, fderiv K (fun z ↦ f z a) w v = 0 := by
  refine ⟨fun h a ↦ ?_, fun h ↦ ?_⟩
  · have ha : a - algebraMap K A (x a) ∈ RingHom.ker (x : A →+* K) := by simp [RingHom.mem_ker]
    have := pointDifferential_toCotangent hx hf v ⟨_, ha⟩
    rw [h] at this
    simpa [fderiv_sub_const] using this.symm
  · ext c
    obtain ⟨a, rfl⟩ := Ideal.toCotangent_surjective _ c
    rw [pointDifferential_toCotangent, h, LinearMap.zero_apply]

/-- **The chain rule** for a change of parameters `c`. -/
theorem pointDifferential_comp {c : G → F}
    {c' : G →L[K] F} {u : G} (hx : f w = x)
    (hf : ∀ a, DifferentiableAt K (fun z ↦ f z a) w) (hu : c u = w) (hc : HasFDerivAt c c' u)
    (hfc : ∀ a, DifferentiableAt K (fun z ↦ f (c z) a) u) (v : G) :
    pointDifferential (f := fun z ↦ f (c z)) (hu ▸ hx) hfc v = pointDifferential hx hf (c' v) := by
  subst hu
  ext b
  obtain ⟨a, rfl⟩ := Ideal.toCotangent_surjective _ b
  have h : HasFDerivAt (fun z ↦ f (c z) a) ((fderiv K (fun z ↦ f z a) (c u)).comp c') u :=
    (hf a).hasFDerivAt.comp u hc
  simp [pointDifferential_toCotangent, h.fderiv]

/-- The differential depends only on the germ of the family. -/
theorem pointDifferential_congr {g : F → A →ₐ[K] K} (hx : f w = x)
    (hf : ∀ a, DifferentiableAt K (fun z ↦ f z a) w) (hx' : g w = x)
    (hg : ∀ a, DifferentiableAt K (fun z ↦ g z a) w) (h : f =ᶠ[𝓝 w] g) :
    pointDifferential hx hf = pointDifferential hx' hg := by
  ext v b
  obtain ⟨a, rfl⟩ := Ideal.toCotangent_surjective _ b
  rw [pointDifferential_toCotangent, pointDifferential_toCotangent]
  exact congrArg (fun L : F →L[K] K ↦ L v)
    (Filter.EventuallyEq.fderiv_eq (Filter.EventuallyEq.fun_comp h (· a)))

end Differential

namespace IsAnalyticChart

variable {e : OpenPartialHomeomorph (A →ₐ[K] K) E} {e' : OpenPartialHomeomorph (A →ₐ[K] K) E'}

/-- The differential of the inverse of an analytic chart at a point `x` of its source. For a smooth
algebra over a complete field it is an isomorphism, `IsAnalyticChart.tangentEquiv`. -/
noncomputable def tangentMap (he : IsAnalyticChart e) (hx : x ∈ e.source) :
    E →ₗ[K] Module.Dual K (RingHom.ker (x : A →+* K)).Cotangent :=
  pointDifferential (f := e.symm) (w := e x) (e.left_inv hx) fun a ↦
    (he.analyticAt_symm_apply (e.map_source hx) a).differentiableAt

/-- The differential evaluated on the class of an element `a` vanishing at `x`. -/
@[simp]
theorem tangentMap_toCotangent (he : IsAnalyticChart e) (hx : x ∈ e.source) (v : E)
    (a : RingHom.ker (x : A →+* K)) :
    he.tangentMap hx v ((RingHom.ker (x : A →+* K)).toCotangent a) =
      fderiv K (fun w ↦ e.symm w a) (e x) v :=
  pointDifferential_toCotangent ..

/-- The coordinates of an analytic chart separate directions: the derivatives of the evaluations
determine a coordinate vector. The algebra need not be smooth. -/
theorem tangentMap_injective (he : IsAnalyticChart e) (hx : x ∈ e.source) :
    Function.Injective (he.tangentMap hx) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have hd := (pointDifferential_eq_zero_iff _ _).1 hv
  obtain ⟨ι, _, a, Φ, hΦ, heΦ⟩ := he.exists_eventually_eq hx
  have hw := e.map_source hx
  have hs : HasFDerivAt (fun w i ↦ e.symm w (a i))
      (ContinuousLinearMap.pi fun i ↦ fderiv K (fun w ↦ e.symm w (a i)) (e x)) (e x) :=
    hasFDerivAt_pi.2 fun i ↦ (he.analyticAt_symm_apply hw (a i)).differentiableAt.hasFDerivAt
  have hΦ' : HasFDerivAt Φ (fderiv K Φ fun i ↦ x (a i)) (fun i ↦ e.symm (e x) (a i)) := by
    rw [e.left_inv hx]; exact hΦ.differentiableAt.hasFDerivAt
  have hid : (fun w ↦ Φ fun i ↦ e.symm w (a i)) =ᶠ[𝓝 (e x)] id := by
    have hc : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := e.tendsto_symm hx
    filter_upwards [hc.eventually heΦ, e.open_target.mem_nhds hw] with w h1 h2
    rw [← h1, e.right_inv h2, id]
  have h := ((hΦ'.comp (e x) hs).congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id (e x))
  have := congrArg (fun L : E →L[K] E ↦ L v) h
  simpa [show (ContinuousLinearMap.pi fun i ↦ fderiv K (fun w ↦ e.symm w (a i)) (e x)) v = 0 from
    funext fun i ↦ hd (a i)] using this.symm

/-- The differentials of two analytic charts at `x` differ by the derivative of the change of
coordinates. -/
theorem tangentMap_fderiv_symm_trans (he : IsAnalyticChart e) (he' : IsAnalyticChart e')
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) (v : E) :
    he'.tangentMap hx' (fderiv K (e.symm.trans e') (e x) v) = he.tangentMap hx v := by
  have hw : e x ∈ (e.symm.trans e').source := by simp [hx, hx']
  have hc := (he.analyticAt_symm_trans he' hw).differentiableAt.hasFDerivAt
  have hu : e.symm.trans e' (e x) = e' x := by simp [hx]
  have heq : (fun w ↦ e'.symm (e.symm.trans e' w)) =ᶠ[𝓝 (e x)] e.symm := by
    filter_upwards [(e.symm.trans e').open_source.mem_nhds hw] with w hw'
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hw'
    exact e'.left_inv hw'.2
  have hd (a : A) : DifferentiableAt K (fun w ↦ e'.symm (e.symm.trans e' w) a) (e x) :=
    ((he.analyticAt_symm_apply (e.map_source hx) a).differentiableAt).congr_of_eventuallyEq
      (Filter.EventuallyEq.fun_comp heq (· a))
  rw [tangentMap, tangentMap, ← pointDifferential_comp _ _ hu hc hd,
    pointDifferential_congr _ _ (e.left_inv hx) _ heq]

section Smooth

variable [CompleteSpace K] [Algebra.Smooth K A]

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

end Smooth

end IsAnalyticChart

end TauCeti.PointTopology
