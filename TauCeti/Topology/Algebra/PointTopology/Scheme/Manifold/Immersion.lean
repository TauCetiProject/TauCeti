/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Immersion
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Manifold.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Immersions into the manifold of points of a smooth scheme

Let `X` be a scheme smooth of relative dimension `n` over a complete nontrivially normed field `K`,
so that `X(K)` is an analytic manifold modelled on `Kⁿ`, and let `φ : P → X(K)` be an analytic
family of points parametrised by a normed space `P`. The family is constant to first order at `w`
in the direction `v`
(`TauCeti.SchemePointTopology.IsFirstOrderConstAt`), a condition on the derivatives of the regular
functions near `φ w`, exactly when the derivative of `φ` at `w`, a map of tangent spaces of
manifolds, vanishes on `v`. So the analytic immersions in the sense of families of points are the
analytic maps whose derivative is injective.

## Main results

* `TauCeti.SchemePointTopology.isFirstOrderConstAt_iff_mfderiv_apply_eq_zero`: constancy to first
  order in terms of the derivative.
* `TauCeti.SchemePointTopology.isAnalyticImmersionAt_iff_injective_mfderiv`: an analytic family is
  an analytic immersion at `w` exactly when its derivative at `w` is injective.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 4, for immersions of manifolds.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing Filter

open scoped ContDiff Manifold TauCeti.PointTopology

universe u

namespace TauCeti.SchemePointTopology

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] {X : Scheme.{u}}
  {f : X ⟶ Spec (.of K)} {n : ℕ} [SmoothOfRelativeDimension n f]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace K P] {φ : P → Points (R := K) f} {w v : P}

/-- **Constancy to first order is the vanishing of the derivative.** An analytic family `φ` of
points of a smooth scheme is constant to first order at `w` in the direction `v` exactly when its
derivative at `w`, as a map to the manifold of points, vanishes on `v`. -/
theorem isFirstOrderConstAt_iff_mfderiv_apply_eq_zero (hφ : IsAnalyticFamilyAt φ w) :
    IsFirstOrderConstAt φ w v ↔ mfderiv 𝓘(K, P) 𝓘(K, Fin n → K) φ w v = 0 := by
  have hd : MDifferentiableAt 𝓘(K, P) 𝓘(K, Fin n → K) φ w :=
    (contMDiffAt_iff_isAnalyticFamilyAt.2 hφ).mdifferentiableAt (by simp)
  constructor
  · intro h
    -- In the étale chart at `φ w` the coordinates of `φ` are values of regular functions.
    obtain ⟨U, z, -, hz⟩ := isEtaleChart_iff.1 (isEtaleChart_chartAt (n := n) (φ w))
    have hw := mem_chart_source (Fin n → K) (φ w)
    have hdc : DifferentiableAt K (fun p ↦ chartAt (Fin n → K) (φ w) (φ p)) w :=
      ((isEtaleChart_chartAt (n := n) (φ w)).analyticAt_comp hφ hw).differentiableAt
    have hm : mfderiv 𝓘(K, P) 𝓘(K, Fin n → K) φ w =
        fderiv K (fun p ↦ chartAt (Fin n → K) (φ w) (φ p)) w := by
      rw [hd.mfderiv]
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
        PartialEquiv.refl_coe, extChartAt_coe, modelWithCornersSelf_coe, Set.range_id,
        fderivWithin_univ, id_eq, Function.comp_def]
      -- The tangent spaces of `P` and of the manifold of points are `P` and `Kⁿ` themselves.
      rfl
    rw [hm]
    refine funext fun i ↦ ?_
    have hi : (fun p ↦ (φ p).val.sectionValue (z i)) =ᶠ[nhds w]
        fun p ↦ chartAt (Fin n → K) (φ w) (φ p) i := by
      filter_upwards [hφ.continuousAt.preimage_mem_nhds
        ((chartAt (Fin n → K) (φ w)).open_source.mem_nhds hw)] with p hp
      exact ((hz _ hp).2 i).symm
    have h0 := isFirstOrderConstAt_iff.1 h U (hz _ hw).1 (z i)
    rw [hi.fderiv_eq, fderiv_apply hdc] at h0
    exact h0
  · intro h
    refine isFirstOrderConstAt_iff.2 fun U hU s ↦ ?_
    have hs : MDifferentiableAt 𝓘(K, Fin n → K) 𝓘(K)
        (fun p : Points (R := K) f ↦ p.val.sectionValue s) (φ w) :=
      (contMDiffAt_sectionValue s hU).mdifferentiableAt (by simp)
    have hc := mfderiv_comp_apply w hs hd v
    rw [h, map_zero, mfderiv_eq_fderiv] at hc
    exact hc

/-- **Analytic immersions are the analytic maps with injective derivative**: a family `φ` of points
of a smooth scheme, analytic at `w`, is an analytic immersion at `w` exactly when its derivative
at `w`, as a map to the manifold of points, is injective. -/
theorem isAnalyticImmersionAt_iff_injective_mfderiv (hφ : IsAnalyticFamilyAt φ w) :
    IsAnalyticImmersionAt φ w ↔
      Function.Injective (mfderiv 𝓘(K, P) 𝓘(K, Fin n → K) φ w) := by
  rw [isAnalyticImmersionAt_iff, and_iff_right hφ, injective_iff_map_eq_zero]
  exact forall_congr' fun v ↦
    imp_congr_left (isFirstOrderConstAt_iff_mfderiv_apply_eq_zero (n := n) hφ)

end TauCeti.SchemePointTopology
