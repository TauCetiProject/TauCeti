/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.Topology.Algebra.WithConv
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Topology.Algebra.PointTopology.Group
public import TauCeti.Topology.Algebra.PointTopology.TangentSpace
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Algebra.Coalgebra.Convolution.Points

/-!
# The left logarithmic derivative of a family of points of an affine group

Let `G = Spec H` be an affine group over a commutative ring `k`, and `K` a nontrivially normed field
that is a `k`-algebra, for instance a completion of a number field `k`. Let `ψ` be a family of
points of `G(K) = WithConv (H →ₐ[k] K)` parametrized by a normed space `F` over `K`, with
differentiable evaluations `z ↦ ψ z h` at `w`. Its left logarithmic derivative at `w` is the
differential at `w` of the family `z ↦ (ψ w)⁻¹ * ψ z` through the identity. It sends a direction
`v ∈ F` to the tangent vector

`[h] ↦ D (z ↦ ((ψ w)⁻¹ * ψ z) h) (w) v`

of `G` at the identity, a `k`-linear map from the cotangent space `𝔪 ⧸ 𝔪 ^ 2` at the identity to `K`
(`TauCeti.PointTopology.leftLogDeriv`). In other words it is the pullback `ψ⁻¹ dψ` along `ψ` of the
Maurer-Cartan form of `G`, and it is unchanged when `ψ` is translated on the left by a point.
Left-invariant differential forms on `G` are pulled back along `ψ` by evaluating them on it. It
satisfies the chain rule (`TauCeti.PointTopology.leftLogDeriv_comp`), and if `G` is of finite type
and the evaluations of `ψ` are analytic, so is the left logarithmic derivative
(`TauCeti.PointTopology.analyticAt_leftLogDeriv_apply`).

For the inverse of an analytic chart of `G(K)` it is injective
(`TauCeti.PointTopology.IsAnalyticChart.leftLogDeriv_symm_injective`).

## References

* V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, vol. 1,
  second edition, §3.1.
-/

public section

open Coalgebra Filter Topology WithConv
open TauCeti.Bialgebra (CotangentSpace cotangentMap)
open scoped TauCeti.PointTopology

namespace TauCeti.PointTopology

variable {k H K F G : Type*} [NontriviallyNormedField K] [NormedAddCommGroup F] [NormedSpace K F]
  [NormedAddCommGroup G] [NormedSpace K G]

section Evaluation

variable [CommSemiring k] [Semiring H] [Algebra k H] [Algebra.FiniteType k H] [CompleteSpace K]
  [Algebra k K] {ψ : F → WithConv (H →ₐ[k] K)} {w : F}

/-- If the evaluations of a family of points of an algebra of finite type are analytic at `w`, then
near `w` they are all analytic, on a neighbourhood that does not depend on the evaluation. -/
theorem eventually_forall_analyticAt_ofConv (hψ : ∀ h, AnalyticAt K (fun z ↦ (ψ z).ofConv h) w) :
    ∀ᶠ y in 𝓝 w, ∀ h, AnalyticAt K (fun z ↦ (ψ z).ofConv h) y := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := H)
  filter_upwards [(eventually_all_finset s).2 fun a _ ↦ (hψ a).eventually_analyticAt] with y hy h
  have hh : h ∈ Algebra.adjoin k (s : Set H) := hs ▸ Algebra.mem_top
  induction hh using Algebra.adjoin_induction with
  | mem a ha => exact hy a ha
  | algebraMap c => simpa using analyticAt_const
  | add a b _ _ ha hb => simpa using ha.fun_add hb
  | mul a b _ _ ha hb => simpa using ha.fun_mul hb

/-- A family of points of an algebra of finite type whose evaluations are analytic at `w` is
continuous near `w`. -/
theorem eventually_continuousAt_of_analyticAt_ofConv
    (hψ : ∀ h, AnalyticAt K (fun z ↦ (ψ z).ofConv h) w) : ∀ᶠ z in 𝓝 w, ContinuousAt ψ z := by
  filter_upwards [eventually_forall_analyticAt_ofConv hψ] with z hz
  exact isHomeomorph_ofConv.isInducing.continuousAt_iff.2
    (continuousAt_iff.2 fun h ↦ (hz h).continuousAt)

end Evaluation

section Translation

variable [CommSemiring k] [Semiring H] [Bialgebra k H] [Algebra k K] {ψ : F → WithConv (H →ₐ[k] K)}
  {w : F}

/-- A left translate of a family of points with analytic evaluations has analytic evaluations. -/
theorem analyticAt_mul_ofConv_apply (hψ : ∀ h, AnalyticAt K (fun z ↦ (ψ z).ofConv h) w)
    (g : WithConv (H →ₐ[k] K)) (h : H) : AnalyticAt K (fun z ↦ (g * ψ z).ofConv h) w := by
  simp_rw [AlgHom.convMul_apply_eq_sum _ _ (ℛ k h)]
  exact Finset.analyticAt_fun_sum _ fun i _ ↦ analyticAt_const.mul (hψ _)

/-- A left translate of a family of points with differentiable evaluations has differentiable
evaluations. -/
theorem differentiableAt_mul_ofConv_apply
    (hψ : ∀ h, DifferentiableAt K (fun z ↦ (ψ z).ofConv h) w) (g : WithConv (H →ₐ[k] K)) (h : H) :
    DifferentiableAt K (fun z ↦ (g * ψ z).ofConv h) w := by
  simp_rw [AlgHom.convMul_apply_eq_sum _ _ (ℛ k h)]
  exact DifferentiableAt.fun_sum fun i _ ↦ (hψ _).const_mul _

/-- If the derivatives of all evaluations of a family of points vanish in the direction `v`, so do
those of its left translates. -/
private theorem fderiv_mul_ofConv_apply_eq_zero
    (hψ : ∀ h, DifferentiableAt K (fun z ↦ (ψ z).ofConv h) w) {v : F}
    (hv : ∀ h, fderiv K (fun z ↦ (ψ z).ofConv h) w v = 0) (g : WithConv (H →ₐ[k] K)) (h : H) :
    fderiv K (fun z ↦ (g * ψ z).ofConv h) w v = 0 := by
  simp_rw [AlgHom.convMul_apply_eq_sum _ _ (ℛ k h)]
  rw [fderiv_fun_sum fun i _ ↦ (hψ _).const_mul _]
  simp [fderiv_const_mul (hψ _), hv]

end Translation

variable [CommRing k] [CommRing H] [HopfAlgebra k H] [Algebra k K] {ψ : F → WithConv (H →ₐ[k] K)}
  {w : F}

open Classical in
variable (ψ w) in
/-- The **left logarithmic derivative** `ψ⁻¹ dψ` at `w` of a family `ψ` of points of the affine
group `Spec H`. It sends a direction `v` to the functional on the cotangent space at the identity
that takes the class of `h` to the derivative of `z ↦ ((ψ w)⁻¹ * ψ z) h` at `w` in the direction
`v`. By convention it is zero if some evaluation of `ψ` is not differentiable at `w`. -/
noncomputable def leftLogDeriv : F →ₗ[K] (CotangentSpace k H →ₗ[k] K) :=
  if hψ : ∀ h, DifferentiableAt K (fun z ↦ (ψ z).ofConv h) w then
    cotangentDifferential (I := TauCeti.Bialgebra.AugmentationIdeal k H)
      (f := fun z ↦ ((ψ w)⁻¹ * ψ z).ofConv) (fun a ha ↦ by
        have ha' : counit (R := k) a = 0 := by simpa using RingHom.mem_ker.1 ha
        simp [ha']) (differentiableAt_mul_ofConv_apply hψ (ψ w)⁻¹)
  else 0

/-- If some evaluation of `ψ` is not differentiable at `w`, the left logarithmic derivative is zero
by convention. -/
theorem leftLogDeriv_of_not_differentiableAt
    (hψ : ¬ ∀ h, DifferentiableAt K (fun z ↦ (ψ z).ofConv h) w) : leftLogDeriv ψ w = 0 :=
  dite_eq_right hψ

/-- The left logarithmic derivative evaluated on the cotangent class of `h`. -/
theorem leftLogDeriv_cotangentMap (hψ : ∀ h, DifferentiableAt K (fun z ↦ (ψ z).ofConv h) w)
    (v : F) (h : H) :
    leftLogDeriv ψ w v (cotangentMap k H h) =
      fderiv K (fun z ↦ ((ψ w)⁻¹ * ψ z).ofConv h) w v := by
  rw [Bialgebra.cotangentMap_apply, leftLogDeriv, dite_eq_left hψ]
  simp [fderiv_sub_const]

/-- The left logarithmic derivative is invariant under left translation by a point. -/
@[simp]
theorem leftLogDeriv_const_mul (g : WithConv (H →ₐ[k] K)) :
    leftLogDeriv (fun z ↦ g * ψ z) w = leftLogDeriv ψ w := by
  by_cases hψ : ∀ h, DifferentiableAt K (fun z ↦ (ψ z).ofConv h) w
  · ext v c
    obtain ⟨h, rfl⟩ := Bialgebra.cotangentMap_surjective k H c
    rw [leftLogDeriv_cotangentMap (differentiableAt_mul_ofConv_apply hψ g),
      leftLogDeriv_cotangentMap hψ]
    simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  · have hg : ¬ ∀ h, DifferentiableAt K (fun z ↦ (g * ψ z).ofConv h) w := fun hg ↦ hψ <| by
      simpa only [inv_mul_cancel_left] using differentiableAt_mul_ofConv_apply hg g⁻¹
    rw [leftLogDeriv_of_not_differentiableAt hψ, leftLogDeriv_of_not_differentiableAt hg]

/-- The left logarithmic derivative depends only on the germ of the family. -/
theorem leftLogDeriv_congr {ψ' : F → WithConv (H →ₐ[k] K)} (h : ψ =ᶠ[𝓝 w] ψ') :
    leftLogDeriv ψ w = leftLogDeriv ψ' w := by
  have hd (a : H) : (fun z ↦ (ψ z).ofConv a) =ᶠ[𝓝 w] fun z ↦ (ψ' z).ofConv a :=
    h.fun_comp fun x ↦ x.ofConv a
  by_cases hψ : ∀ a, DifferentiableAt K (fun z ↦ (ψ z).ofConv a) w
  · ext v c
    obtain ⟨a, rfl⟩ := Bialgebra.cotangentMap_surjective k H c
    have ha : (fun z ↦ ((ψ w)⁻¹ * ψ z).ofConv a) =ᶠ[𝓝 w] fun z ↦ ((ψ w)⁻¹ * ψ' z).ofConv a :=
      h.fun_comp fun x ↦ ((ψ w)⁻¹ * x).ofConv a
    rw [leftLogDeriv_cotangentMap hψ,
      leftLogDeriv_cotangentMap fun a ↦ (hd a).differentiableAt_iff.1 (hψ a), ← h.self_of_nhds,
      ha.fderiv_eq]
  · rw [leftLogDeriv_of_not_differentiableAt hψ, leftLogDeriv_of_not_differentiableAt fun hψ' ↦
      hψ fun a ↦ (hd a).differentiableAt_iff.2 (hψ' a)]

/-- **The chain rule** for the left logarithmic derivative and a change of parameters `φ`. -/
theorem leftLogDeriv_comp {φ : G → F} {φ' : G →L[K] F} {u : G}
    (hψ : ∀ h, DifferentiableAt K (fun z ↦ (ψ z).ofConv h) (φ u)) (hφ : HasFDerivAt φ φ' u)
    (v : G) : leftLogDeriv (fun z ↦ ψ (φ z)) u v = leftLogDeriv ψ (φ u) (φ' v) := by
  ext c
  obtain ⟨h, rfl⟩ := Bialgebra.cotangentMap_surjective k H c
  have hd : HasFDerivAt (fun z ↦ ((ψ (φ u))⁻¹ * ψ (φ z)).ofConv h)
      ((fderiv K (fun z ↦ ((ψ (φ u))⁻¹ * ψ z).ofConv h) (φ u)).comp φ') u :=
    (differentiableAt_mul_ofConv_apply hψ _ h).hasFDerivAt.comp u hφ
  rw [leftLogDeriv_cotangentMap hψ,
    leftLogDeriv_cotangentMap fun h ↦ (hψ h).comp u hφ.differentiableAt, hd.fderiv,
    ContinuousLinearMap.comp_apply]

/-- **The left logarithmic derivative is analytic**: for an algebra of finite type and a family of
points with analytic evaluations at `w`, its values are analytic functions of the parameter. -/
theorem analyticAt_leftLogDeriv_apply [Algebra.FiniteType k H] [CompleteSpace K]
    (hψ : ∀ h, AnalyticAt K (fun z ↦ (ψ z).ofConv h) w) (v : F) (c : CotangentSpace k H) :
    AnalyticAt K (fun z ↦ leftLogDeriv ψ z v c) w := by
  obtain ⟨h, rfl⟩ := Bialgebra.cotangentMap_surjective k H c
  have hsum : AnalyticAt K (fun z ↦ ∑ i ∈ (ℛ k h).index,
      (ψ z).ofConv (HopfAlgebra.antipode k ((ℛ k h).left i)) *
        fderiv K (fun y ↦ (ψ y).ofConv ((ℛ k h).right i)) z v) w :=
    Finset.analyticAt_fun_sum _ fun i _ ↦ (hψ _).fun_mul <|
      ((ContinuousLinearMap.apply K K v).analyticAt _).fun_comp (hψ _).fderiv
  refine hsum.congr ?_
  filter_upwards [eventually_forall_analyticAt_ofConv hψ] with z hz
  have hz' (h : H) := (hz h).differentiableAt
  rw [leftLogDeriv_cotangentMap hz']
  simp_rw [AlgHom.convMul_apply_eq_sum _ _ (ℛ k h)]
  rw [fderiv_fun_sum fun i _ ↦ (hz' _).const_mul _]
  simp [fderiv_const_mul (hz' _), WithConv.algHom_inv_apply]

/-- **Directions in the kernel of the left logarithmic derivative** are those in which the
derivatives of all evaluations vanish. -/
theorem leftLogDeriv_eq_zero_iff (hψ : ∀ h, DifferentiableAt K (fun z ↦ (ψ z).ofConv h) w) {v : F} :
    leftLogDeriv ψ w v = 0 ↔ ∀ h, fderiv K (fun z ↦ (ψ z).ofConv h) w v = 0 := by
  refine ⟨fun hv h ↦ ?_, fun hv ↦ ?_⟩
  · have hv' (h : H) : fderiv K (fun z ↦ ((ψ w)⁻¹ * ψ z).ofConv h) w v = 0 := by
      rw [← leftLogDeriv_cotangentMap hψ, hv, LinearMap.zero_apply]
    simpa using fderiv_mul_ofConv_apply_eq_zero (differentiableAt_mul_ofConv_apply hψ _) hv' (ψ w) h
  · ext c
    obtain ⟨h, rfl⟩ := Bialgebra.cotangentMap_surjective k H c
    rw [leftLogDeriv_cotangentMap hψ, fderiv_mul_ofConv_apply_eq_zero hψ hv, LinearMap.zero_apply]

/-- **The left logarithmic derivative of the inverse of an analytic chart is injective.** -/
theorem IsAnalyticChart.leftLogDeriv_symm_injective
    {e : OpenPartialHomeomorph (WithConv (H →ₐ[k] K)) F}
    (he : IsAnalyticChart ((WithConv.homeomorph _).symm.toOpenPartialHomeomorph.trans e))
    (hw : w ∈ e.target) : Function.Injective (leftLogDeriv e.symm w) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have hw' : w ∈ ((WithConv.homeomorph _).symm.toOpenPartialHomeomorph.trans e).target := by
    simpa using hw
  have h := (leftLogDeriv_eq_zero_iff fun h ↦ by
    simpa using (he.analyticAt_symm_apply hw' h).differentiableAt).1 hv
  exact he.eq_zero_of_forall_fderiv_symm_apply_eq_zero hw' fun a ↦ by simpa using h a

end TauCeti.PointTopology
