/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.HolderNorm
import TauCeti.Topology.MetricSpace.Lipschitz.Limit

/-!
# The Banach space of Lipschitz maps vanishing at a base point

Let `α` be a metric space with a base point `x₀` and let `X` be a normed group. The Lipschitz maps
`α → X` that vanish at `x₀` form a normed group `TauCeti.LipschitzZeroAt x₀ X` whose norm is the
least Lipschitz constant. No boundedness of the maps or of `α` is needed: the norm `‖f x‖` of the
value at `x` is at most `‖f‖ * dist x x₀`. This is the space usually written `Lip₀(α, X)`. It is
complete when `X` is, and it is a normed space over every normed field over which `X` is a normed
space.

An arbitrary Lipschitz map differs from an element of this space by the constant `f x₀`, and the
least Lipschitz constant does not see that constant.

The norm is Mathlib's Hölder seminorm `nnHolderNorm` of exponent one, which on maps vanishing at
`x₀` separates points.

## Main declarations

* `TauCeti.LipschitzZeroAt`: the Lipschitz maps vanishing at a base point.
* `TauCeti.LipschitzZeroAt.nnnorm_le_iff`: `‖f‖₊ ≤ K` if and only if `f` is `K`-Lipschitz.
* `TauCeti.LipschitzZeroAt.isLeast_nnnorm`: the norm is the least Lipschitz constant.
* `TauCeti.LipschitzZeroAt.norm_apply_le`: the pointwise bound `‖f x‖ ≤ ‖f‖ * dist x x₀`.
* `TauCeti.LipschitzZeroAt.lipschitzWith_eval_const`: evaluation at `x` is Lipschitz with constant
  `dist x x₀`, so convergence in norm implies pointwise convergence.
* `TauCeti.LipschitzZeroAt.instCompleteSpace`: completeness for a complete codomain.

## References

* N. Weaver, *Lipschitz Algebras*, second edition, World Scientific, 2018, Chapter 2 (the spaces
  `Lip₀`).
-/

public section

noncomputable section

open Filter Topology
open scoped NNReal

namespace TauCeti

/-- The Lipschitz maps from `α` to `X` that vanish at the base point `x₀`. The norm, defined
below, is the least Lipschitz constant. -/
structure LipschitzZeroAt {α : Type*} [PseudoEMetricSpace α] (x₀ : α) (X : Type*)
    [SeminormedAddCommGroup X] where
  /-- The underlying map. -/
  toFun : α → X
  exists_lipschitzWith' : ∃ K : ℝ≥0, LipschitzWith K toFun
  map_base' : toFun x₀ = 0

namespace LipschitzZeroAt

section Algebra

variable {α X 𝕜 : Type*} [PseudoEMetricSpace α] {x₀ : α} [SeminormedAddCommGroup X]
  [SeminormedRing 𝕜] [Module 𝕜 X] [IsBoundedSMul 𝕜 X]

instance : FunLike (LipschitzZeroAt x₀ X) α X where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Two Lipschitz maps vanishing at the base point are equal when they agree pointwise. -/
@[ext]
theorem ext {f g : LipschitzZeroAt x₀ X} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem coe_mk (f : α → X) (hf : ∃ K : ℝ≥0, LipschitzWith K f) (h₀ : f x₀ = 0) :
    ⇑(mk f hf h₀) = f :=
  (rfl)

/-- An element of the space is Lipschitz with some constant. For the least one see
`TauCeti.LipschitzZeroAt.isLeast_nnnorm`. -/
theorem exists_lipschitzWith (f : LipschitzZeroAt x₀ X) : ∃ K : ℝ≥0, LipschitzWith K f :=
  f.exists_lipschitzWith'

/-- An element of the space vanishes at the base point. -/
@[simp]
theorem map_base (f : LipschitzZeroAt x₀ X) : f x₀ = 0 :=
  f.map_base'

instance : Zero (LipschitzZeroAt x₀ X) :=
  ⟨⟨0, ⟨0, .const 0⟩, rfl⟩⟩

instance : Add (LipschitzZeroAt x₀ X) :=
  ⟨fun f g ↦ ⟨f + g, by
    obtain ⟨K, hK⟩ := f.exists_lipschitzWith
    obtain ⟨L, hL⟩ := g.exists_lipschitzWith
    exact ⟨K + L, hK.add hL⟩, by simp⟩⟩

instance : Neg (LipschitzZeroAt x₀ X) :=
  ⟨fun f ↦ ⟨-f, f.exists_lipschitzWith.imp fun _ ↦ .neg, by simp⟩⟩

instance : Sub (LipschitzZeroAt x₀ X) :=
  ⟨fun f g ↦ ⟨f - g, by
    obtain ⟨K, hK⟩ := f.exists_lipschitzWith
    obtain ⟨L, hL⟩ := g.exists_lipschitzWith
    exact ⟨K + L, hK.sub hL⟩, by simp⟩⟩

instance : SMul 𝕜 (LipschitzZeroAt x₀ X) :=
  ⟨fun c f ↦ ⟨c • f, by
    obtain ⟨K, hK⟩ := f.exists_lipschitzWith
    exact ⟨‖c‖₊ * K, (lipschitzWith_smul c).comp hK⟩, by simp⟩⟩

instance : SMul ℕ (LipschitzZeroAt x₀ X) :=
  ⟨fun n f ↦ ⟨n • f, by
    obtain ⟨K, hK⟩ := f.exists_lipschitzWith
    exact ⟨_, (AddMonoidHomClass.lipschitz_of_bound (nsmulAddMonoidHom n : X →+ X) n
      fun x ↦ by simpa using norm_nsmul_le (a := x)).comp hK⟩, by simp⟩⟩

instance : SMul ℤ (LipschitzZeroAt x₀ X) :=
  ⟨fun n f ↦ ⟨n • f, by
    obtain ⟨K, hK⟩ := f.exists_lipschitzWith
    exact ⟨_, (AddMonoidHomClass.lipschitz_of_bound (zsmulAddGroupHom n : X →+ X) ‖n‖
      fun x ↦ by simpa using norm_zsmul_le n x).comp hK⟩, by simp⟩⟩

instance : IsZeroApply (LipschitzZeroAt x₀ X) where

instance : IsAddApply (LipschitzZeroAt x₀ X) where

instance : IsNegApply (LipschitzZeroAt x₀ X) where

instance : IsSubApply (LipschitzZeroAt x₀ X) where

instance : IsSMulApply 𝕜 (LipschitzZeroAt x₀ X) where

instance : IsSMulApply ℕ (LipschitzZeroAt x₀ X) where

instance : IsSMulApply ℤ (LipschitzZeroAt x₀ X) where

instance : AddCommGroup (LipschitzZeroAt x₀ X) := fast_instance% FunLike.addCommGroup

instance : Module 𝕜 (LipschitzZeroAt x₀ X) := fast_instance% FunLike.module

end Algebra

section Norm

variable {α X : Type*} [MetricSpace α] {x₀ : α} [NormedAddCommGroup X]

instance : Norm (LipschitzZeroAt x₀ X) :=
  ⟨fun f ↦ nnHolderNorm 1 f⟩

/-- The norm is Mathlib's Hölder seminorm of exponent one. -/
theorem norm_def (f : LipschitzZeroAt x₀ X) : ‖f‖ = nnHolderNorm 1 f :=
  (rfl)

private theorem memHolder (f : LipschitzZeroAt x₀ X) : MemHolder 1 f :=
  f.exists_lipschitzWith.imp fun _ ↦ holderWith_one.2

instance instNormedAddCommGroup : NormedAddCommGroup (LipschitzZeroAt x₀ X) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := norm
      map_zero' := by simp [norm_def]
      add_le' := fun f g ↦ by
        simpa only [norm_def, FunLike.coe_add] using
          mod_cast f.memHolder.nnHolderNorm_add_le g.memHolder
      neg' := fun f ↦ by
        have h (g : LipschitzZeroAt x₀ X) : nnHolderNorm 1 (-g) ≤ nnHolderNorm 1 g :=
          (holderWith_one.2 (holderWith_one.1 g.memHolder.holderWith).neg).nnholderNorm_le
        simpa only [norm_def, FunLike.coe_neg, neg_neg, NNReal.coe_inj] using
          le_antisymm (h f) (by simpa using h (-f))
      eq_zero_of_map_eq_zero' := fun f hf ↦ by
        ext x
        simpa using f.memHolder.nnHolderNorm_eq_zero.1 (by simpa [norm_def] using hf) x x₀ }

/-- A Lipschitz map vanishing at the base point has norm at most `K` if and only if it is
`K`-Lipschitz. -/
theorem nnnorm_le_iff {f : LipschitzZeroAt x₀ X} {K : ℝ≥0} : ‖f‖₊ ≤ K ↔ LipschitzWith K f :=
  ⟨(holderWith_one.1 f.memHolder.holderWith).weaken, fun h ↦ (holderWith_one.2 h).nnholderNorm_le⟩

/-- A Lipschitz map vanishing at the base point is Lipschitz with constant its norm. -/
theorem lipschitzWith (f : LipschitzZeroAt x₀ X) : LipschitzWith ‖f‖₊ f :=
  nnnorm_le_iff.1 le_rfl

/-- The norm of a Lipschitz map vanishing at the base point is its least Lipschitz constant. -/
theorem isLeast_nnnorm (f : LipschitzZeroAt x₀ X) :
    IsLeast {K : ℝ≥0 | LipschitzWith K f} ‖f‖₊ :=
  ⟨f.lipschitzWith, fun _ ↦ nnnorm_le_iff.2⟩

/-- A Lipschitz map on `[a, b]` vanishing at a base point, extended to the line by its values at the
endpoints, is Lipschitz with constant its norm. -/
theorem lipschitzWith_IccExtend {a b : ℝ} {t₀ : Set.Icc a b} (f : LipschitzZeroAt t₀ X)
    (hab : a ≤ b) : LipschitzWith ‖f‖₊ (Set.IccExtend hab f) := by
  simpa [Set.IccExtend] using f.lipschitzWith.comp (.projIcc hab)

/-- The norm `‖f x‖` of the value at `x` of a Lipschitz map `f` vanishing at `x₀` is at most
`‖f‖ * dist x x₀`. -/
theorem norm_apply_le (f : LipschitzZeroAt x₀ X) (x : α) : ‖f x‖ ≤ ‖f‖ * dist x x₀ := by
  simpa using f.lipschitzWith.dist_le_mul x x₀

/-- Evaluation at `x` is Lipschitz on the space of Lipschitz maps vanishing at `x₀`, with constant
the distance from `x` to `x₀`. -/
theorem lipschitzWith_eval_const (x : α) :
    LipschitzWith (nnDist x x₀) fun f : LipschitzZeroAt x₀ X ↦ f x :=
  .of_dist_le_mul fun f g ↦ by
    simpa [dist_eq_norm, mul_comm] using (f - g).norm_apply_le x

instance : ContinuousEvalConst (LipschitzZeroAt x₀ X) α X where
  continuous_eval_const x := (lipschitzWith_eval_const x).continuous

instance {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 X] : NormedSpace 𝕜 (LipschitzZeroAt x₀ X) where
  norm_smul_le c f := by
    simpa only [norm_def, FunLike.coe_smul] using mod_cast (f.memHolder.nnHolderNorm_smul c).le

/-- Lipschitz maps vanishing at a base point, with values in a Banach space, form a Banach
space. -/
instance instCompleteSpace [CompleteSpace X] : CompleteSpace (LipschitzZeroAt x₀ X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  -- Evaluation at a point is Lipschitz, so the sequence converges pointwise.
  have hlim (x : α) : ∃ y, Tendsto (fun n ↦ u n x) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete ((lipschitzWith_eval_const x).uniformContinuous.comp_cauchySeq hu)
  choose f hf using hlim
  -- A uniform Lipschitz bound for `u n - u m` passes to the pointwise limit in `m`.
  have hsub {ε : ℝ≥0} (hε : 0 < ε) : ∃ N, ∀ n ≥ N, LipschitzWith ε (⇑(u n) - f) := by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨N, fun n hn ↦ lipschitzWith_of_tendsto (q := fun m ↦ ⇑(u n - u m))
      (fun x ↦ by simpa using (hf x).const_sub (u n x)) tendsto_const_nhds ?_⟩
    filter_upwards [eventually_ge_atTop N] with m hm
    exact nnnorm_le_iff.1 (NNReal.coe_le_coe.1 (by simpa [dist_eq_norm] using (hN n hn m hm).le))
  obtain ⟨N, hN⟩ := hsub one_pos
  have hfK : LipschitzWith (‖u N‖₊ + 1) f := by
    simpa using (u N).lipschitzWith.sub (hN N le_rfl)
  let F : LipschitzZeroAt x₀ X :=
    ⟨f, ⟨_, hfK⟩, tendsto_nhds_unique (hf x₀) (by simp)⟩
  refine ⟨F, Metric.tendsto_atTop'.2 fun ε hε ↦ ?_⟩
  lift ε to ℝ≥0 using hε.le
  obtain ⟨M, hM⟩ := hsub (half_pos (NNReal.coe_pos.1 hε))
  refine ⟨M, fun n hn ↦ ?_⟩
  have hle : ‖u n - F‖₊ ≤ ε / 2 := nnnorm_le_iff.2 (hM n hn.le)
  rw [dist_eq_norm]
  exact NNReal.coe_lt_coe.2 (hle.trans_lt (NNReal.half_lt_self (NNReal.coe_pos.1 hε).ne'))

end Norm

end LipschitzZeroAt

end TauCeti
