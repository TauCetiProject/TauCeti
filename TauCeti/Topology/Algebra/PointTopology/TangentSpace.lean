/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.RingTheory.Ideal.Cotangent
public import TauCeti.Topology.Algebra.PointTopology.AnalyticChart
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Differentials of families of points of an algebra

Let `K` be a nontrivially normed field, `A` a `K`-algebra and `x : A →ₐ[K] K` a point, with kernel
`𝔪`. A family `f` of points through `x = f w` whose evaluations `z ↦ (f z) a` are differentiable at
`w` has a differential at `w`: the linear map that sends a direction `v` to the functional

`[a] ↦ D (z ↦ (f z) a) (w) v`

on the cotangent space `𝔪 ⧸ 𝔪 ^ 2` (`TauCeti.PointTopology.pointDifferential`). It is well defined
by the rule of Leibniz. More generally, the same formula gives functionals on `I ⧸ I ^ 2` for every
ideal `I` on which `f w` vanishes
(`TauCeti.PointTopology.cotangentDifferential`).

The differential of the inverse of an analytic chart at `x`
(`TauCeti.PointTopology.IsAnalyticChart.tangentMap`) is injective, and a change of charts acts on
coordinate vectors by its derivative
(`TauCeti.PointTopology.IsAnalyticChart.tangentMap_fderiv_symm_trans`). For a smooth algebra over a
complete field it is an isomorphism onto the dual of the cotangent space; see
`TauCeti.Topology.Algebra.PointTopology.Smooth.TangentSpace`.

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

section CotangentDifferential

variable {k B : Type*} [CommRing k] [Algebra k K] [CommRing B] [Algebra k B] {f : F → B →ₐ[k] K}
  {w : F} {I : Ideal B}

/-- The **differential** at `w` of a family `f` of points of a `k`-algebra `B`, with values in a
`k`-algebra `K` and differentiable evaluations, for an ideal `I` of `B` on which `f w` vanishes. It
sends a direction `v` to the functional on `I ⧸ I ^ 2` that takes the class of `a` to the derivative
of `z ↦ f z a` at `w` in the direction `v`. -/
noncomputable def cotangentDifferential (hI : ∀ a ∈ I, f w a = 0)
    (hf : ∀ a, DifferentiableAt K (fun z ↦ f z a) w) : F →ₗ[K] (I.Cotangent →ₗ[k] K) where
  toFun v := Ideal.Cotangent.lift
    ({ toFun := fun a ↦ fderiv K (fun z ↦ f z a) w v
       map_add' := fun a b ↦ by simp [fderiv_fun_add (hf a) (hf b)]
       map_smul' := fun c a ↦ by simp [Algebra.smul_def, fderiv_const_mul (hf a)] } :
      I →ₗ[k] K) fun a b ↦ by
        simp [fderiv_fun_mul (hf a) (hf b), hI a a.property, hI b b.property]
  map_add' u v := by
    ext c
    obtain ⟨a, rfl⟩ := Ideal.toCotangent_surjective _ c
    simp
  map_smul' r v := by
    ext c
    obtain ⟨a, rfl⟩ := Ideal.toCotangent_surjective _ c
    simp

/-- The differential evaluated on the class of an element `a` of the ideal. -/
@[simp]
theorem cotangentDifferential_toCotangent (hI : ∀ a ∈ I, f w a = 0)
    (hf : ∀ a, DifferentiableAt K (fun z ↦ f z a) w) (v : F) (a : I) :
    cotangentDifferential hI hf v (I.toCotangent a) = fderiv K (fun z ↦ f z a) w v := by
  simp [cotangentDifferential]

/-- **The chain rule** for a change of parameters `c`. -/
theorem cotangentDifferential_comp {c : G → F} {c' : G →L[K] F} {u : G}
    (hI : ∀ a ∈ I, f (c u) a = 0) (hf : ∀ a, DifferentiableAt K (fun z ↦ f z a) (c u))
    (hc : HasFDerivAt c c' u) (hfc : ∀ a, DifferentiableAt K (fun z ↦ f (c z) a) u) (v : G) :
    cotangentDifferential (f := fun z ↦ f (c z)) hI hfc v = cotangentDifferential hI hf (c' v) := by
  ext b
  obtain ⟨a, rfl⟩ := Ideal.toCotangent_surjective _ b
  have h : HasFDerivAt (fun z ↦ f (c z) a) ((fderiv K (fun z ↦ f z a) (c u)).comp c') u :=
    (hf a).hasFDerivAt.comp u hc
  simp [h.fderiv]

/-- The differential depends only on the germ of the family. -/
theorem cotangentDifferential_congr {g : F → B →ₐ[k] K} (hI : ∀ a ∈ I, f w a = 0)
    (hf : ∀ a, DifferentiableAt K (fun z ↦ f z a) w) (hI' : ∀ a ∈ I, g w a = 0)
    (hg : ∀ a, DifferentiableAt K (fun z ↦ g z a) w) (h : f =ᶠ[𝓝 w] g) :
    cotangentDifferential hI hf = cotangentDifferential hI' hg := by
  ext v b
  obtain ⟨a, rfl⟩ := Ideal.toCotangent_surjective _ b
  have ha : (fun z ↦ f z a) =ᶠ[𝓝 w] fun z ↦ g z a := h.fun_comp (· (a : B))
  rw [cotangentDifferential_toCotangent, cotangentDifferential_toCotangent, ha.fderiv_eq]

end CotangentDifferential

section Differential

variable {f : F → A →ₐ[K] K} {w : F}

/-- The **differential** at `w` of a family `f` of points of `A` with differentiable evaluations and
`f w = x`. It sends a direction `v` to the functional on the cotangent space of `A` at `x` that
takes the class of `a` to the derivative of `z ↦ f z a` at `w` in the direction `v`. -/
noncomputable def pointDifferential (hx : f w = x)
    (hf : ∀ a, DifferentiableAt K (fun z ↦ f z a) w) :
    F →ₗ[K] Module.Dual K (RingHom.ker (x : A →+* K)).Cotangent :=
  cotangentDifferential (fun _ ha ↦ by simpa [hx] using RingHom.mem_ker.1 ha) hf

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
  exact cotangentDifferential_comp _ hf hc hfc v

/-- The differential depends only on the germ of the family. -/
theorem pointDifferential_congr {g : F → A →ₐ[K] K} (hx : f w = x)
    (hf : ∀ a, DifferentiableAt K (fun z ↦ f z a) w) (hx' : g w = x)
    (hg : ∀ a, DifferentiableAt K (fun z ↦ g z a) w) (h : f =ᶠ[𝓝 w] g) :
    pointDifferential hx hf = pointDifferential hx' hg :=
  cotangentDifferential_congr _ hf _ hg h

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

omit [Algebra K A] in
/-- **The coordinates of an analytic chart separate directions**: a coordinate vector along which
the derivatives of all evaluations vanish is zero. The algebra need not be smooth. -/
theorem eq_zero_of_forall_fderiv_symm_apply_eq_zero {k : Type*} [CommSemiring k] [Algebra k K]
    [Algebra k A] {e : OpenPartialHomeomorph (A →ₐ[k] K) E} (he : IsAnalyticChart e) {w : E}
    (hw : w ∈ e.target) {v : E} (hv : ∀ a, fderiv K (fun w ↦ e.symm w a) w v = 0) : v = 0 := by
  obtain ⟨ι, _, a, Φ, hΦ, heΦ⟩ := he.exists_eventually_eq (e.map_target hw)
  have hs : HasFDerivAt (fun w i ↦ e.symm w (a i))
      (ContinuousLinearMap.pi fun i ↦ fderiv K (fun w ↦ e.symm w (a i)) w) w :=
    hasFDerivAt_pi.2 fun i ↦ (he.analyticAt_symm_apply hw (a i)).differentiableAt.hasFDerivAt
  have hid : (fun w ↦ Φ fun i ↦ e.symm w (a i)) =ᶠ[𝓝 w] id := by
    filter_upwards [(e.continuousAt_symm hw).eventually heΦ, e.open_target.mem_nhds hw] with w h1 h2
    rw [← h1, e.right_inv h2, id]
  have h := ((hΦ.differentiableAt.hasFDerivAt.comp w hs).congr_of_eventuallyEq hid.symm).unique
    (hasFDerivAt_id w)
  have hpi : (ContinuousLinearMap.pi fun i ↦ fderiv K (fun w ↦ e.symm w (a i)) w) v = 0 := by
    ext i
    simpa using hv (a i)
  simpa [hpi] using (congrArg (fun L : E →L[K] E ↦ L v) h).symm

/-- The coordinates of an analytic chart separate directions: the derivatives of the evaluations
determine a coordinate vector. The algebra need not be smooth. -/
theorem tangentMap_injective (he : IsAnalyticChart e) (hx : x ∈ e.source) :
    Function.Injective (he.tangentMap hx) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  exact he.eq_zero_of_forall_fderiv_symm_apply_eq_zero (e.map_source hx)
    ((pointDifferential_eq_zero_iff _ _).1 hv)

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

end IsAnalyticChart

end TauCeti.PointTopology
