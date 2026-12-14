/-
Copyright (c) 2026 The Tau Ceti contributors and Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jon Crall, GPT-6
-/
module

public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Analysis.RCLike.ContinuousMap
public import Mathlib.Topology.Order.Compact

/-!
# Maps on compactly supported continuous functions

Order and `nnrealPart` lemmas for Mathlib's `CompactlySupportedContinuousMap.toReal`, the map
`C_c(X, ℝ≥0) → C_c(X, ℝ)`: it sends `0` to `0`, it is an order embedding, and on nonnegative
functions it is inverse to `CompactlySupportedContinuousMap.nnrealPart`.

`CompactlySupportedContinuousMap.realToRCLike` views a compactly supported real function as a
compactly supported `𝕜`-valued function, the `C_c` form of `ContinuousMap.realToRCLike`.

The forgetful map from compactly supported to continuous functions preserves
addition and constant scalar multiplication whenever those operations are defined.

On a linearly ordered domain, a compactly supported continuous function is dominated by a
constant multiple of the indicator of a closed interval.

A real linear functional on `C_c(X, F)` bounded above by `C` on functions of norm at most one
supported in a set `K` satisfies `|L f| ≤ C * c` for every nonnegative `c` and every function `f`
supported in `K` with pointwise norm at most `c`
(`CompactlySupportedContinuousMap.abs_le_mul_of_forall_le`).

A compactly supported continuous function on `X` extends by zero along an open embedding
`e : X → Y` into an `R₁` space to a compactly supported continuous function on `Y`
(`CompactlySupportedContinuousMap.extendZero`). Every compactly supported continuous function on
`Y` whose support lies in the range of `e` arises this way
(`CompactlySupportedContinuousMap.exists_extendZero_eq`), and conversely the support of an
extension by zero is the image of the original support. The extension by zero is injective and
preserves zero, addition and scalar multiplication.
-/

public section

open Set
open scoped ENNReal NNReal CompactlySupported

namespace CompactlySupportedContinuousMap

variable {X : Type*} [TopologicalSpace X]

/-- Forgetting compact support preserves addition. -/
@[simp]
theorem toContinuousMap_add {Y : Type*} [TopologicalSpace Y]
    [AddZeroClass Y] [ContinuousAdd Y] (f g : C_c(X, Y)) :
    (f + g).toContinuousMap = f.toContinuousMap + g.toContinuousMap :=
  rfl

/-- Forgetting compact support preserves scalar multiplication. -/
@[simp]
theorem toContinuousMap_smul {R Y : Type*} [TopologicalSpace Y]
    [Zero Y] [SMulZeroClass R Y] [ContinuousConstSMul R Y]
    (r : R) (f : C_c(X, Y)) :
    (r • f).toContinuousMap = r • f.toContinuousMap :=
  rfl

/-- `toReal` sends the zero function to the zero function. -/
@[simp]
lemma toReal_zero : (0 : C_c(X, ℝ≥0)).toReal = 0 := by
  ext x
  simp

/-- `toReal` is an order embedding. -/
@[simp]
lemma toReal_le_toReal_iff {f g : C_c(X, ℝ≥0)} : f.toReal ≤ g.toReal ↔ f ≤ g := by
  simp [le_def]

/-- On a nonnegative function, `toReal` is a left inverse of `nnrealPart`; compare
`nnrealPart_toReal_eq`. -/
lemma toReal_nnrealPart_of_nonneg {f : C_c(X, ℝ)} (hf : 0 ≤ f) :
    f.nnrealPart.toReal = f := by
  ext x
  simpa using le_def.1 hf x

section RCLike

variable (𝕜 : Type*) [RCLike 𝕜]

/-- A compactly supported real function as a compactly supported `𝕜`-valued function. -/
def realToRCLike (f : C_c(X, ℝ)) : C_c(X, 𝕜) where
  toContinuousMap := ContinuousMap.realToRCLike 𝕜 f.toContinuousMap
  hasCompactSupport' := f.hasCompactSupport.comp_left (g := ((↑) : ℝ → 𝕜)) RCLike.ofReal_zero

@[simp]
theorem realToRCLike_apply (f : C_c(X, ℝ)) (x : X) : realToRCLike 𝕜 f x = f x :=
  (rfl)

end RCLike

section Order

variable [LinearOrder X] [ClosedIicTopology X] [ClosedIciTopology X] [Nonempty X]
  {E : Type*} [SeminormedAddGroup E]

/-- On a linearly ordered domain, a compactly supported continuous function is dominated by a
constant multiple of the indicator of a closed interval. -/
theorem exists_enorm_le_indicator (f : C_c(X, E)) :
    ∃ (C : ℝ≥0) (a b : X), ∀ y, ‖f y‖ₑ ≤ (Icc a b).indicator (fun _ ↦ (C : ℝ≥0∞)) y := by
  have hbdd : ∃ C, ∀ x, ‖f x‖ ≤ C := by
    simpa [bddAbove_def] using
      f.continuous.norm.bddAbove_range_of_hasCompactSupport
        (f.hasCompactSupport.comp_left norm_zero)
  obtain ⟨C, hC⟩ := hbdd
  obtain ⟨a, ha⟩ := f.hasCompactSupport.isCompact.bddBelow
  obtain ⟨b, hb⟩ := f.hasCompactSupport.isCompact.bddAbove
  refine ⟨C.toNNReal, a, b, fun y ↦ ?_⟩
  by_cases hy : y ∈ tsupport f
  · rw [indicator_of_mem (mem_Icc.2 ⟨ha hy, hb hy⟩), ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC y)
  · simp [image_eq_zero_of_notMem_tsupport hy]

end Order

/-- A one-sided bound of a real linear functional `L` by `C` on functions of norm at most one
supported in `K` bounds `|L f|` by `C * c` whenever `0 ≤ c` and `f` is supported in `K` with
pointwise norm at most `c`. -/
theorem abs_le_mul_of_forall_le {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {L : C_c(X, F) →ₗ[ℝ] ℝ} {K : Set X} {C : ℝ}
    (hK : ∀ f : C_c(X, F), tsupport f ⊆ K → (∀ x, ‖f x‖ ≤ 1) → L f ≤ C)
    {f : C_c(X, F)} (hfK : tsupport f ⊆ K) {c : ℝ} (hc : 0 ≤ c) (hfc : ∀ x, ‖f x‖ ≤ c) :
    |L f| ≤ C * c := by
  have hts (s : ℝ) : tsupport (s • f) ⊆ K := by
    rw [coe_smul]
    exact (closure_mono (Function.support_const_smul_subset s _)).trans hfK
  rcases hc.eq_or_lt with rfl | hc0
  · have hLf : L f = 0 := by
      by_contra h0
      have h := hK (((|C| + 1) * (L f)⁻¹) • f) (hts _) fun x ↦ by
        rw [smul_apply]
        exact (norm_smul_le _ _).trans <| by simp [le_antisymm (hfc x) (norm_nonneg _)]
      rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ h0, mul_one] at h
      linarith [le_abs_self C]
    simp [hLf]
  -- Rescale `f` by `± c⁻¹` to a function of norm at most one.
  have hunit (s : ℝ) (hs : |s| = c⁻¹) : s * L f ≤ C := by
    rw [← smul_eq_mul, ← map_smul]
    refine hK (s • f) (hts s) fun x ↦ ?_
    rw [smul_apply]
    exact (norm_smul_le s (f x)).trans <| by
      rw [Real.norm_eq_abs, hs, inv_mul_le_one₀ hc0]
      exact hfc x
  have h₁ := (inv_mul_le_iff₀ hc0).1 (hunit c⁻¹ (abs_of_pos (inv_pos.2 hc0)))
  have h₂ := (inv_mul_le_iff₀ hc0).1
    (by simpa using hunit (-c⁻¹) (by rw [abs_neg, abs_of_pos (inv_pos.2 hc0)]) : c⁻¹ * -L f ≤ C)
  rw [abs_le]
  constructor <;> linarith

section ExtendZero

open Topology

variable {Y β : Type*} [TopologicalSpace Y] [R1Space Y] [TopologicalSpace β] {e : X → Y}

section Zero

variable [Zero β]

/-- The extension by zero of a compactly supported continuous function along an open embedding
`e` into an `R₁` space: it agrees with `f` on the range of `e` and vanishes off it. -/
noncomputable def extendZero (he : IsOpenEmbedding e) (f : C_c(X, β)) : C_c(Y, β) where
  toFun := Function.extend e f 0
  continuous_toFun := continuous_of_tsupport fun y hy ↦ by
    have hsub : tsupport (Function.extend e f 0) ⊆ range e :=
      (closure_mono (Function.support_extend_zero_subset.trans (image_mono subset_closure))).trans
        ((f.hasCompactSupport.image he.continuous).closure_subset_of_isOpen he.isOpen_range
          (image_subset_range _ _))
    obtain ⟨x, rfl⟩ := hsub hy
    rw [← he.continuousAt_iff, Function.extend_comp he.injective]
    exact f.continuous.continuousAt
  hasCompactSupport' := (f.hasCompactSupport.image he.continuous).closure_of_subset
    (Function.support_extend_zero_subset.trans (image_mono subset_closure))

/-- The extension by zero is `Function.extend e f 0`. -/
theorem coe_extendZero (he : IsOpenEmbedding e) (f : C_c(X, β)) :
    ⇑(f.extendZero he) = Function.extend e f 0 :=
  (rfl)

/-- The extension by zero agrees with `f` along the embedding. -/
@[simp]
theorem extendZero_apply (he : IsOpenEmbedding e) (f : C_c(X, β)) (x : X) :
    f.extendZero he (e x) = f x :=
  he.injective.extend_apply _ _ x

/-- The extension by zero vanishes off the range of the embedding. -/
@[simp]
theorem extendZero_apply_of_notMem_range (he : IsOpenEmbedding e) (f : C_c(X, β)) {y : Y}
    (hy : y ∉ range e) : f.extendZero he y = 0 :=
  Function.extend_apply' _ _ _ hy

/-- A compactly supported continuous function whose support lies in the range of an open
embedding `e` is the extension by zero of a compactly supported continuous function on the domain
of `e`. -/
theorem exists_extendZero_eq (he : IsOpenEmbedding e) (g : C_c(Y, β))
    (hg : tsupport g ⊆ range e) : ∃ f : C_c(X, β), f.extendZero he = g := by
  have hc : HasCompactSupport (g ∘ e) :=
    (he.isInducing.isCompact_preimage' g.hasCompactSupport hg).of_isClosed_subset
      (isClosed_tsupport _) (tsupport_comp_subset_preimage g he.continuous)
  refine ⟨⟨⟨g ∘ e, g.continuous.comp he.continuous⟩, hc⟩, ext fun y ↦ ?_⟩
  by_cases hy : y ∈ range e
  · obtain ⟨x, rfl⟩ := hy
    simp
  · rw [extendZero_apply_of_notMem_range he _ hy,
      image_eq_zero_of_notMem_tsupport fun h ↦ hy (hg h)]

/-- The topological support of the extension by zero is the image of the topological support. -/
theorem tsupport_extendZero (he : IsOpenEmbedding e) (f : C_c(X, β)) :
    tsupport (f.extendZero he) = e '' tsupport f := by
  refine subset_antisymm ?_ <| (image_closure_subset_closure_image he.continuous).trans
    (closure_mono (Function.support_extend_zero he.injective).superset)
  intro y hy
  have hycl : y ∈ closure (e '' tsupport f) :=
    closure_mono (Function.support_extend_zero_subset.trans (image_mono subset_closure)) hy
  obtain ⟨x, rfl⟩ := (f.hasCompactSupport.image he.continuous).closure_subset_of_isOpen
    he.isOpen_range (image_subset_range _ _) hycl
  refine ⟨x, ?_, rfl⟩
  rwa [← (isClosed_tsupport f).closure_eq, he.isInducing.closure_eq_preimage_closure_image]

/-- A compactly supported continuous function on `Y` is an extension by zero along `e` if and
only if its topological support lies in the range of `e`. -/
theorem exists_extendZero_eq_iff (he : IsOpenEmbedding e) (g : C_c(Y, β)) :
    (∃ f : C_c(X, β), f.extendZero he = g) ↔ tsupport g ⊆ range e := by
  refine ⟨?_, exists_extendZero_eq he g⟩
  rintro ⟨f, rfl⟩
  rw [tsupport_extendZero]
  exact image_subset_range _ _

/-- The extension by zero along an open embedding is injective. -/
theorem extendZero_injective (he : IsOpenEmbedding e) :
    Function.Injective (extendZero (β := β) he) := fun f g hfg ↦
  ext fun x ↦ by rw [← extendZero_apply he f, hfg, extendZero_apply]

/-- The extension by zero of the zero function is zero. -/
@[simp]
theorem extendZero_zero (he : IsOpenEmbedding e) : (0 : C_c(X, β)).extendZero he = 0 :=
  ext fun y ↦ by simp [coe_extendZero, Function.extend_zero]

/-- The extension by zero commutes with scalar multiplication. -/
@[simp]
theorem extendZero_smul {R : Type*} [SMulZeroClass R β] [ContinuousConstSMul R β]
    (he : IsOpenEmbedding e) (r : R) (f : C_c(X, β)) :
    (r • f).extendZero he = r • f.extendZero he := by
  ext y
  simpa [coe_extendZero] using congrFun (Function.extend_smul r e f (0 : Y → β)) y

end Zero

/-- The extension by zero is additive. -/
@[simp]
theorem extendZero_add [AddZeroClass β] [ContinuousAdd β]
    (he : IsOpenEmbedding e) (f g : C_c(X, β)) :
    (f + g).extendZero he = f.extendZero he + g.extendZero he := by
  ext y
  simpa [coe_extendZero] using congrFun (Function.extend_add e f g (0 : Y → β) 0) y

end ExtendZero

end CompactlySupportedContinuousMap
