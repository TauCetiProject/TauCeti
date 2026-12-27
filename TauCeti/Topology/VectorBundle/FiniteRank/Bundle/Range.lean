/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Topology.VectorBundle.FiniteRank.Bundle.Basic
public import TauCeti.Topology.VectorBundle.IdempotentRange

import TauCeti.Topology.LocallyConstant.Fiber

/-!
# The bundle of ranges of a continuous family of idempotents

A continuous family `p : X → F →L[𝕜] F` of idempotent operators on a finite-dimensional normed space
`F` has ranges of locally constant dimension. They form a variable-rank bundle over `X`, topologized
as a subspace of the trivial bundle, over any base and any complete nontrivially normed field.

## Main definitions

* `TauCeti.FiniteRankBundle.range`: the bundle of ranges of a continuous family of idempotents.

## Main results

* `TauCeti.FiniteRankBundle.rank_range_apply`: its rank at `x` is the rank of `p x`.
* `TauCeti.FiniteRankBundle.continuous_mk_range_iff`: a section of the range bundle is continuous
  exactly when it is continuous as a family of vectors.

## References

* M. Karoubi, *K-Theory: An Introduction*, Grundlehren **226**, Springer (1978), Chapter I, §6, for
  the bundle image of a projection.
* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), Chapter I, §1.3.
-/

public section

open Bundle

namespace TauCeti

universe u v w

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {X : Type u}
  [TopologicalSpace X] {F : Type w} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [FiniteDimensional 𝕜 F] (p : C(X, F →L[𝕜] F)) (hp : ∀ x, IsIdempotentElem (p x))

/-- The bundle of ranges of a continuous family `p` of idempotent operators on a finite-dimensional
normed space `F`. Its rank at `x` is the rank of `p x`, and its fibre there is the subspace
`(p x).range`. -/
-- Expose the fibres, so that vectors in the range of `p x` are points of the fibre over `x`.
@[expose] noncomputable def FiniteRankBundle.range : FiniteRankBundle.{w} 𝕜 X :=
  have := FiniteDimensional.completeSpace 𝕜 F
  let r : LocallyConstant X ℕ :=
    ⟨fun x ↦ Module.finrank 𝕜 (p x).range, isLocallyConstant_finrank_range p.continuous hp⟩
  have e (n : ℕ) (x : {x : X // r x = n}) : Nonempty ((Fin n → 𝕜) ≃L[𝕜] (p x.val).range) :=
    ⟨.ofFinrankEq ((Module.finrank_fin_fun 𝕜).trans x.property.symm)⟩
  have hc (n : ℕ) : Continuous fun x : {x : X // r x = n} ↦ p x.val :=
    p.continuous.comp continuous_subtypeVal
  { rank := r
    Fiber x := (p x).range
    topologicalSpaceStratum n :=
      instTopologicalSpaceTotalSpaceRange (Fin n → 𝕜) fun x : {x : X // r x = n} ↦ p x.val
    fiberBundleStratum n := rangeFiberBundle (hc n) (fun x ↦ hp x) (e n)
    vectorBundleStratum n := rangeVectorBundle (hc n) (fun x ↦ hp x) (e n) }

namespace FiniteRankBundle

/-- The fibre of the bundle of ranges at `x` is the range of `p x`. -/
@[simp] theorem fiber_range (x : X) : (range p hp).Fiber x = (p x).range := (rfl)

/-- The rank of the bundle of ranges at `x` is the rank of `p x`. -/
@[simp] theorem rank_range_apply (x : X) :
    (range p hp).rank x = Module.finrank 𝕜 (p x).range := (rfl)

/-- A map into the total space of the bundle of ranges, over a continuous base map, is continuous
exactly when it is continuous as a family of vectors in `F`. -/
theorem continuous_mk_range_iff {Y : Type*} [TopologicalSpace Y] {b : Y → X} (hb : Continuous b)
    (s : ∀ y, (p (b y)).range) :
    Continuous (fun y ↦ (⟨b y, s y⟩ : TotalSpace Unit (range p hp).Fiber)) ↔
      Continuous fun y ↦ (s y : F) := by
  refine ((range p hp).continuous_mk_iff_rankStrata hb s).trans ?_
  -- By definition of `range`, its stratum of rank `n` has the topology of `rangeFiberBundle`, for
  -- which the total space is embedded in the trivial bundle.
  have h (n : ℕ) := (isEmbedding_totalSpace_range (Fin n → 𝕜)
    fun x : {x : X // (range p hp).rank x = n} ↦ p x.val).isInducing.continuous_iff
      (f := fun y : {y : Y // (range p hp).rank (b y) = n} ↦
        (⟨⟨b y.val, y.property⟩, s y.val⟩ : TotalSpace (Fin n → 𝕜)
          fun x : {x : X // (range p hp).rank x = n} ↦ (p x.val).range))
  refine (forall_congr' fun n ↦ (h n).trans (continuous_prodMk.trans (and_iff_right
    ((hb.comp continuous_subtypeVal).subtype_mk _)))).trans ?_
  have hr : IsLocallyConstant fun y ↦ (range p hp).rank (b y) :=
    (range p hp).rank.isLocallyConstant.comp_continuous hb
  exact (hr.continuous_iff (g := fun y ↦ (s y : F))).symm

end FiniteRankBundle

end TauCeti
