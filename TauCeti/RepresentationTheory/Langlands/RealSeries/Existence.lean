/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.RealSeries.Model
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion.Smooth
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Geometry.Lie.Subgroup.Transport
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MaximalCompact
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Existence of models of the real points

A closed matrix immersion realizes the real points as a closed subgroup of a general
linear group. Its entries are smooth in the induced charts, hence so are the restrictions
of all regular functions. We can choose the maximal compact subgroup to contain any given
compact subgroup. For a commutative Hopf algebra of finite type, the regular comodule
supplies the required closed immersion.
-/

public section

open TauCeti.Lie Matrix
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.Operator

namespace TauCeti.Langlands.RealSeries.Model

attribute [local instance] Matrix.linftyOpTopologicalSpace
  LieGroup.minSmoothness_of_isRCLikeNormedField ContMDiffMul.boundarylessManifold

variable {H : Type*} [Semiring H] [HopfAlgebra ℝ H]
  [Nonempty (GeneralLinear.ClosedImmersion ℝ H)]

/-- A compact subgroup is contained in the maximal compact subgroup of some model. -/
theorem _root_.IsCompact.exists_realSeriesModel_le {K : Subgroup (points H)}
    (hK : IsCompact (K : Set (points H))) :
    ∃ m : Model.{0} H, K ≤ m.K := by
  obtain ⟨e⟩ := (inferInstance : Nonempty (GeneralLinear.ClosedImmersion ℝ H))
  have he := e.isClosedEmbedding_onPoints ℝ
  obtain ⟨L, hKL, hL⟩ := MonoidHom.exists_le_maximal_isCompact (e.onPoints ℝ) he.isProperMap hK
  let φ : points H →ₜ* GL (Fin e.dim) ℝ := ⟨e.onPoints ℝ, he.continuous⟩
  let f : points H ≃ₜ* (e.onPoints ℝ).range := φ.equivRangeOfIsEmbedding he.isEmbedding
  have h (x : points H) : (f x : GL (Fin e.dim) ℝ) = e.onPoints ℝ x :=
    congrArg Subtype.val (φ.equivRangeOfIsEmbedding_apply he.isEmbedding x)
  obtain ⟨c, hc⟩ := exists_isLieGroupAtlas_units_of_isClosed
    (K := (e.onPoints ℝ).range) (ι := fun x ↦ (e.onPoints ℝ x).val)
    (by rw [MonoidHom.coe_range]; exact he.isClosed_range)
    f (fun x ↦ congrArg Units.val (h x))
  let : ChartedSpace _ (points H) := c
  let := hc.lieGroup
  refine ⟨{ E := _
            charts := c
            lie := hc.lieGroup
            K := L
            maximal := hL
            smooth := ?_ }, hKL⟩
  refine (e.contMDiff_eval_iff (RingHom.id ℝ) (fun x : points H ↦ x)).mpr ?_
  intro i j
  have hentry := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff.contMDiff.comp
    hc.contMDiff
  refine ⟨hentry, ?_⟩
  simp_rw [← map_inv]
  exact hentry.comp (contMDiff_inv _ ∞)

instance : Nonempty (Model.{0} H) := by
  obtain ⟨m, _⟩ := IsCompact.exists_realSeriesModel_le (H := H) (K := ⊥) (by simp)
  exact ⟨m⟩

end TauCeti.Langlands.RealSeries.Model
