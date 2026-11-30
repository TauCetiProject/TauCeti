/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization
public import TauCeti.Topology.Compactification.OnePoint.ComplSingleton
public import TauCeti.Topology.ContinuousMap.Ideals
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Star

import TauCeti.Topology.Compactness.Compact

/-!
# Functions vanishing at infinity on one-point compactifications and punctured compact spaces

Mathlib constructs the zero-extension
`ZeroAtInftyContinuousMap.toOnePoint : C₀(X, R) → C(OnePoint X, R)` for an `R₁` space `X`, and
`TauCeti.onePointComplSingletonHomeomorph` identifies `OnePoint {x : K // x ≠ x₀}` with any compact
Hausdorff space `K` by sending `∞` to `x₀`.

This file supplies the metric, norm, and star-algebraic bridges needed to pass between `C₀` on a
punctured compact space `{x : K // x ≠ x₀}` and the evaluation-kernel subalgebra
`{F ∈ C(K, A) : F x₀ = 0}` of continuous functions vanishing at `x₀` (which is a maximal ideal when
`A` is a field such as `ℂ`):

* `ZeroAtInftyContinuousMap.range_toOnePoint`, `ZeroAtInftyContinuousMap.isometry_toOnePoint`, and
  `ZeroAtInftyContinuousMap.norm_toOnePoint`: the image of `toOnePoint` is the set of continuous
  functions vanishing at `∞`, and `toOnePoint` is an isometry preserving the supremum norm;
* `ContinuousMap.restrictComplSingleton` and `ZeroAtInftyContinuousMap.extendZero`: on any
  compact space `K`, restriction of `F : C(K, β)` with `F x₀ = 0` to `C₀({x : K // x ≠ x₀}, β)`;
  on any Hausdorff (`T2Space`) space `K` (without requiring compactness), extension of
  `g : C₀({x : K // x ≠ x₀}, β)` by zero at `x₀` to `C(K, β)`, with continuity of
  `Function.extend`, algebraic simp lemmas, and injectivity; and when `K` is both compact and
  Hausdorff, the `toOnePoint` formula (`extendZero_eq_toOnePoint_comp`), range characterization, and
  two-sided inverse identities with `restrictComplSingleton`, together with sup-metric isometry
  when `β` is a pointed pseudometric space and supremum-norm preservation when `β` is a seminormed
  additive commutative group;
* `ContinuousMap.restrictComplSingletonStarAlgEquiv`: the star-algebra isomorphism
  `evalKerSubalgebra S A x₀ ≃⋆ₐ[S] C₀({x : K // x ≠ x₀}, A)` for compact Hausdorff `K`, which is
  an isometry (`ContinuousMap.isometry_restrictComplSingletonStarAlgEquiv`) when `A` carries a
  `PseudoMetricSpace` (and preserves the ambient supremum norm `‖F.val‖` via
  `ContinuousMap.norm_restrictComplSingletonStarAlgEquiv` for a `NonUnitalSeminormedRing`).
-/

public section

open Filter Function Set Topology OnePoint
open scoped ZeroAtInfty BoundedContinuousFunction

namespace ZeroAtInftyContinuousMap

section OnePoint

variable {X β E : Type*} [TopologicalSpace X] [R1Space X]

/-- The image of `ZeroAtInftyContinuousMap.toOnePoint` consists precisely of the continuous
functions on `OnePoint X` that vanish at `∞`. -/
theorem range_toOnePoint [TopologicalSpace β] [Zero β] :
    Set.range (toOnePoint : C₀(X, β) → C(OnePoint X, β)) = {g : C(OnePoint X, β) | g ∞ = 0} := by
  ext g
  refine ⟨?_, fun hg ↦ ?_⟩
  · rintro ⟨f, rfl⟩
    exact toOnePoint_infty f
  · refine ⟨⟨g.comp ⟨(↑), OnePoint.continuous_coe⟩, ?_⟩, ?_⟩
    · rw [← coclosedCompact_eq_cocompact, ← hg]
      exact (g.continuous.tendsto ∞).comp OnePoint.tendsto_coe_infty
    · ext p
      induction p using OnePoint.rec with
      | infty => exact hg.symm
      | coe x => rfl

/-- Extension by zero to `OnePoint X` is an isometry. -/
theorem isometry_toOnePoint [PseudoMetricSpace β] [Zero β] :
    Isometry (toOnePoint : C₀(X, β) → C(OnePoint X, β)) :=
  Isometry.of_dist_eq fun f g ↦ by
    refine le_antisymm ((ContinuousMap.dist_le dist_nonneg).2 fun p ↦ ?_) ?_
    · induction p using OnePoint.rec with
      | infty => simp [dist_nonneg]
      | coe x =>
        rw [← dist_toBCF_eq_dist]
        exact BoundedContinuousFunction.dist_coe_le_dist (f := f.toBCF) (g := g.toBCF) x
    · rw [← dist_toBCF_eq_dist]
      exact (BoundedContinuousFunction.dist_le dist_nonneg).2 fun x ↦
        ContinuousMap.dist_apply_le_dist (f := f.toOnePoint) (g := g.toOnePoint) (x : OnePoint X)

/-- Extension by zero to the one-point compactification preserves the supremum norm. -/
@[simp]
theorem norm_toOnePoint [SeminormedAddCommGroup E] (f : C₀(X, E)) :
    ‖f.toOnePoint‖ = ‖f‖ :=
  isometry_toOnePoint.norm_map_of_map_zero toOnePoint_zero f

end OnePoint

end ZeroAtInftyContinuousMap

section PuncturedCompact

namespace ContinuousMap

section Compact

variable {K β : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Restricting any `F : C(K, β)` to `{x : K // x ≠ x₀}` approaches `F x₀` along the cocompact
filter. -/
theorem tendsto_restrict_complSingleton_cocompact [TopologicalSpace β] (F : C(K, β)) (x₀ : K) :
    Tendsto (fun x : {x : K // x ≠ x₀} ↦ F x.val) (cocompact {x : K // x ≠ x₀}) (𝓝 (F x₀)) :=
  (F.continuous.tendsto x₀).comp (TauCeti.tendsto_subtypeVal_cocompact_nhds x₀)

/-- Restricting `F : C(K, β)` with `F x₀ = 0` to the punctured space `{x : K // x ≠ x₀}` produces a
continuous function vanishing at infinity. -/
def restrictComplSingleton [TopologicalSpace β] [Zero β] (F : C(K, β)) {x₀ : K} (hF : F x₀ = 0) :
    C₀({x : K // x ≠ x₀}, β) :=
  ZeroAtInftyContinuousMap.restrictOfZeroOnComplRange Topology.IsEmbedding.subtypeVal
    (ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty F) fun y hy ↦ by
      have hyx : y = x₀ := by_contra fun h ↦ hy ⟨⟨y, h⟩, rfl⟩
      simpa [hyx] using hF

/-- `F.restrictComplSingleton hF` evaluates as `F` on `{x : K // x ≠ x₀}`. -/
@[simp]
theorem restrictComplSingleton_apply [TopologicalSpace β] [Zero β] (F : C(K, β)) {x₀ : K}
    (hF : F x₀ = 0) (x : {x : K // x ≠ x₀}) :
    F.restrictComplSingleton hF x = F x.val := by
  simp [restrictComplSingleton]

/-- When `{x : K // x ≠ x₀}` is compact, `restrictComplSingleton` agrees with ordinary subtype
restriction lifted through `ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty`. -/
theorem restrictComplSingleton_eq_liftZeroAtInfty [TopologicalSpace β] [Zero β]
    {x₀ : K} [CompactSpace {x : K // x ≠ x₀}] (F : C(K, β)) (hF : F x₀ = 0) :
    F.restrictComplSingleton hF =
      ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty
        (F.comp ⟨Subtype.val, continuous_subtypeVal⟩) := by
  ext x
  simp

/-- Restricting `F : C(K, E)` with `F x₀ = 0` to `{x : K // x ≠ x₀}` preserves the supremum
norm. -/
@[simp]
theorem norm_restrictComplSingleton {E : Type*} [SeminormedAddCommGroup E] (F : C(K, E))
    {x₀ : K} (hF : F x₀ = 0) :
    ‖F.restrictComplSingleton hF‖ = ‖F‖ := by
  rw [restrictComplSingleton, ZeroAtInftyContinuousMap.norm_restrictOfZeroOnComplRange,
    norm_liftZeroAtInfty]

end Compact

end ContinuousMap

namespace ZeroAtInftyContinuousMap

variable {K β E : Type*} [TopologicalSpace K] [T2Space K]

/-- Extension by zero of `g : C₀({x : K // x ≠ x₀}, β)` across the puncture `x₀ : K`, yielding a
continuous function on `K` that vanishes at `x₀`. -/
noncomputable def extendZero [TopologicalSpace β] [Zero β] {x₀ : K}
    (g : C₀({x : K // x ≠ x₀}, β)) : C(K, β) :=
  (extendByZero (TauCeti.isOpenEmbedding_complSingleton x₀) g).toContinuousMap

/-- `g.extendZero` vanishes at the puncture `x₀`. -/
@[simp]
theorem extendZero_apply_self [TopologicalSpace β] [Zero β] {x₀ : K}
    (g : C₀({x : K // x ≠ x₀}, β)) :
    g.extendZero x₀ = 0 :=
  extendByZero_apply_of_notMem (TauCeti.isOpenEmbedding_complSingleton x₀) g (by simp)

/-- Away from `x₀`, `g.extendZero` agrees with `g`. -/
theorem extendZero_apply_of_ne [TopologicalSpace β] [Zero β] {x₀ x : K} (hx : x ≠ x₀)
    (g : C₀({x : K // x ≠ x₀}, β)) :
    g.extendZero x = g ⟨x, hx⟩ :=
  extendByZero_apply (TauCeti.isOpenEmbedding_complSingleton x₀) g ⟨x, hx⟩

/-- `g.extendZero` is `g.toOnePoint` composed with `(onePointComplSingletonHomeomorph x₀).symm`. -/
theorem extendZero_eq_toOnePoint_comp [CompactSpace K] [TopologicalSpace β] [Zero β] {x₀ : K}
    (g : C₀({x : K // x ≠ x₀}, β)) :
    g.extendZero = g.toOnePoint.comp (TauCeti.onePointComplSingletonHomeomorph x₀).symm := by
  ext x
  by_cases hx : x = x₀
  · subst hx
    simp [TauCeti.onePointComplSingletonHomeomorph_symm_apply_self]
  · simp [extendZero_apply_of_ne hx,
      TauCeti.onePointComplSingletonHomeomorph_symm_apply_of_ne hx]

/-- On `{x : K // x ≠ x₀}`, `g.extendZero` agrees with `g`. -/
@[simp]
theorem extendZero_apply_coe [TopologicalSpace β] [Zero β] {x₀ : K}
    (g : C₀({x : K // x ≠ x₀}, β)) (x : {x : K // x ≠ x₀}) :
    g.extendZero x.val = g x :=
  extendByZero_apply (TauCeti.isOpenEmbedding_complSingleton x₀) g x

/-- As a bare function `K → β`, `g.extendZero` is `Function.extend Subtype.val g 0`. -/
theorem coe_extendZero_eq_extend [TopologicalSpace β] [Zero β] {x₀ : K}
    (g : C₀({x : K // x ≠ x₀}, β)) :
    ⇑g.extendZero = Function.extend (Subtype.val : {x : K // x ≠ x₀} → K) g 0 :=
  coe_extendByZero (TauCeti.isOpenEmbedding_complSingleton x₀) g

/-- Extending `g : C₀({x : K // x ≠ x₀}, β)` by `0` at `x₀` is continuous on `K`. -/
theorem continuous_extend_zero [TopologicalSpace β] [Zero β] {x₀ : K}
    (g : C₀({x : K // x ≠ x₀}, β)) :
    Continuous (Function.extend (Subtype.val : {x : K // x ≠ x₀} → K) g 0) :=
  g.coe_extendZero_eq_extend ▸ g.extendZero.continuous

/-- Restricting `g.extendZero` back to `{x : K // x ≠ x₀}` recovers `g`. -/
@[simp]
theorem restrictComplSingleton_extendZero [CompactSpace K] [TopologicalSpace β] [Zero β] {x₀ : K}
    (g : C₀({x : K // x ≠ x₀}, β)) :
    g.extendZero.restrictComplSingleton g.extendZero_apply_self = g := by
  have h : ContinuousMap.liftZeroAtInfty g.extendZero =
      extendByZero (TauCeti.isOpenEmbedding_complSingleton x₀) g := ext fun _ ↦ rfl
  simpa only [ContinuousMap.restrictComplSingleton, h] using
    restrictOfZeroOnComplRange_extendByZero (TauCeti.isOpenEmbedding_complSingleton x₀) g

/-- Extending the restriction of `F : C(K, β)` with `F x₀ = 0` by zero recovers `F`. -/
@[simp]
theorem extendZero_restrictComplSingleton [CompactSpace K] [TopologicalSpace β] [Zero β]
    {F : C(K, β)} {x₀ : K} (hF : F x₀ = 0) :
    (F.restrictComplSingleton hF).extendZero = F :=
  congrArg toContinuousMap <|
    extendByZero_restrictOfZeroOnComplRange (TauCeti.isOpenEmbedding_complSingleton x₀)
      (ContinuousMap.liftZeroAtInfty F) _

/-- Extension by zero from `{x : K // x ≠ x₀}` to `K` is injective. -/
theorem extendZero_injective [TopologicalSpace β] [Zero β] (x₀ : K) :
    Function.Injective (extendZero (x₀ := x₀) (β := β)) := fun _ _ h ↦
  extendByZero_injective (TauCeti.isOpenEmbedding_complSingleton x₀)
    (ext fun x ↦ DFunLike.congr_fun h x)

/-- The image of `extendZero` is the set of continuous functions on `K` vanishing at `x₀`. -/
theorem range_extendZero [CompactSpace K] [TopologicalSpace β] [Zero β] (x₀ : K) :
    Set.range (extendZero (x₀ := x₀) (β := β)) = {F : C(K, β) | F x₀ = 0} := by
  ext F
  exact ⟨by rintro ⟨g, rfl⟩; exact g.extendZero_apply_self,
    fun hF ↦ ⟨F.restrictComplSingleton hF, extendZero_restrictComplSingleton hF⟩⟩

/-- Extending the zero map by zero gives `0`. -/
@[simp]
theorem extendZero_zero [TopologicalSpace β] [Zero β] {x₀ : K} :
    (0 : C₀({x : K // x ≠ x₀}, β)).extendZero = 0 :=
  congrArg ZeroAtInftyContinuousMap.toContinuousMap
    (extendByZero_zero (TauCeti.isOpenEmbedding_complSingleton x₀))

/-- `extendZero` distributes over addition. -/
@[simp]
theorem extendZero_add [TopologicalSpace β] [AddZeroClass β] [ContinuousAdd β] {x₀ : K}
    (f g : C₀({x : K // x ≠ x₀}, β)) :
    (f + g).extendZero = f.extendZero + g.extendZero :=
  congrArg ZeroAtInftyContinuousMap.toContinuousMap
    (extendByZero_add (TauCeti.isOpenEmbedding_complSingleton x₀) f g)

/-- `extendZero` commutes with negation. -/
@[simp]
theorem extendZero_neg [TopologicalSpace β] [AddGroup β] [IsTopologicalAddGroup β] {x₀ : K}
    (f : C₀({x : K // x ≠ x₀}, β)) :
    (-f).extendZero = -f.extendZero :=
  congrArg ZeroAtInftyContinuousMap.toContinuousMap
    (extendByZero_neg (TauCeti.isOpenEmbedding_complSingleton x₀) f)

/-- `extendZero` distributes over subtraction. -/
@[simp]
theorem extendZero_sub [TopologicalSpace β] [AddGroup β] [IsTopologicalAddGroup β] {x₀ : K}
    (f g : C₀({x : K // x ≠ x₀}, β)) :
    (f - g).extendZero = f.extendZero - g.extendZero :=
  congrArg ZeroAtInftyContinuousMap.toContinuousMap
    (extendByZero_sub (TauCeti.isOpenEmbedding_complSingleton x₀) f g)

/-- `extendZero` distributes over multiplication. -/
@[simp]
theorem extendZero_mul [TopologicalSpace β] [MulZeroClass β] [ContinuousMul β] {x₀ : K}
    (f g : C₀({x : K // x ≠ x₀}, β)) :
    (f * g).extendZero = f.extendZero * g.extendZero :=
  congrArg ZeroAtInftyContinuousMap.toContinuousMap
    (extendByZero_mul (TauCeti.isOpenEmbedding_complSingleton x₀) f g)

/-- `extendZero` commutes with scalar multiplication. -/
@[simp]
theorem extendZero_smul {S : Type*} [TopologicalSpace β] [Zero β] [SMulZeroClass S β]
    [ContinuousConstSMul S β] {x₀ : K} (c : S) (f : C₀({x : K // x ≠ x₀}, β)) :
    (c • f).extendZero = c • f.extendZero :=
  congrArg ZeroAtInftyContinuousMap.toContinuousMap
    (extendByZero_smul (TauCeti.isOpenEmbedding_complSingleton x₀) c f)

/-- `extendZero` commutes with pointwise `star`. -/
@[simp]
theorem extendZero_star [TopologicalSpace β] [AddMonoid β] [StarAddMonoid β] [ContinuousStar β]
    {x₀ : K} (f : C₀({x : K // x ≠ x₀}, β)) :
    (star f).extendZero = star f.extendZero :=
  congrArg ZeroAtInftyContinuousMap.toContinuousMap
    (extendByZero_star (TauCeti.isOpenEmbedding_complSingleton x₀) f)

/-- Extension by zero from `{x : K // x ≠ x₀}` to `K` is an isometry. -/
theorem isometry_extendZero [CompactSpace K] [PseudoMetricSpace β] [Zero β] (x₀ : K) :
    Isometry (extendZero (x₀ := x₀) (β := β)) :=
  (Isometry.of_dist_eq fun u v ↦
    (ContinuousMap.isometry_liftZeroAtInfty (α := K) (β := β)).dist_eq
      u.toContinuousMap v.toContinuousMap |>.symm).comp
    (isometry_extendByZero (TauCeti.isOpenEmbedding_complSingleton x₀))

/-- Extension by zero from `{x : K // x ≠ x₀}` to `K` preserves the supremum norm. -/
@[simp]
theorem norm_extendZero [CompactSpace K] [SeminormedAddCommGroup E] {x₀ : K}
    (g : C₀({x : K // x ≠ x₀}, E)) :
    ‖g.extendZero‖ = ‖g‖ :=
  (isometry_extendZero x₀).norm_map_of_map_zero extendZero_zero g

end ZeroAtInftyContinuousMap

namespace ContinuousMap

section RestrictComplEquiv

variable {K S E A : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]

variable (S A) in
/-- Restriction to `{x : K // x ≠ x₀}` is a star-algebra isomorphism from
`{F ∈ C(K, A) : F x₀ = 0}` onto `C₀({x : K // x ≠ x₀}, A)`, with inverse given by extension by
zero. -/
noncomputable def restrictComplSingletonStarAlgEquiv [CommSemiring S] [NonUnitalNonAssocSemiring A]
    [TopologicalSpace A] [IsTopologicalSemiring A] [StarAddMonoid A] [ContinuousStar A] [Module S A]
    [ContinuousConstSMul S A] (x₀ : K) :
    evalKerSubalgebra S A x₀ ≃⋆ₐ[S] C₀({x : K // x ≠ x₀}, A) :=
  restrictStarAlgEquivOfRangeComplSingleton S A (TauCeti.isOpenEmbedding_complSingleton x₀)
    (TauCeti.notMem_range_complSingleton_iff x₀)

/-- `restrictComplSingletonStarAlgEquiv S A x₀` applies `ContinuousMap.restrictComplSingleton` to
the underlying continuous map. -/
@[simp]
theorem restrictComplSingletonStarAlgEquiv_apply [CommSemiring S] [NonUnitalNonAssocSemiring A]
    [TopologicalSpace A] [IsTopologicalSemiring A] [StarAddMonoid A] [ContinuousStar A] [Module S A]
    [ContinuousConstSMul S A] (x₀ : K) (F : evalKerSubalgebra S A x₀) :
    restrictComplSingletonStarAlgEquiv S A x₀ F =
      F.val.restrictComplSingleton (mem_evalKerSubalgebra.mp F.property) := by
  ext x
  rw [restrictComplSingletonStarAlgEquiv, restrictStarAlgEquivOfRangeComplSingleton_apply,
    restrictComplSingleton_apply]

/-- The inverse of `restrictComplSingletonStarAlgEquiv S A x₀` coerces to `extendZero`. -/
@[simp]
theorem coe_restrictComplSingletonStarAlgEquiv_symm_apply [CommSemiring S]
    [NonUnitalNonAssocSemiring A] [TopologicalSpace A] [IsTopologicalSemiring A] [StarAddMonoid A]
    [ContinuousStar A] [Module S A] [ContinuousConstSMul S A] (x₀ : K)
    (g : C₀({x : K // x ≠ x₀}, A)) :
    ((restrictComplSingletonStarAlgEquiv S A x₀).symm g : C(K, A)) = g.extendZero := by
  rw [restrictComplSingletonStarAlgEquiv, coe_restrictStarAlgEquivOfRangeComplSingleton_symm_apply,
    ZeroAtInftyContinuousMap.extendZero]

/-- `restrictComplSingletonStarAlgEquiv` preserves the ambient supremum norm `‖F.val‖`. -/
theorem norm_restrictComplSingletonStarAlgEquiv [CommSemiring S]
    [NonUnitalSeminormedRing E] [StarAddMonoid E] [ContinuousStar E] [Module S E]
    [ContinuousConstSMul S E] (x₀ : K) (F : evalKerSubalgebra S E x₀) :
    ‖restrictComplSingletonStarAlgEquiv S E x₀ F‖ = ‖F.val‖ :=
  norm_restrictStarAlgEquivOfRangeComplSingleton
    (TauCeti.isOpenEmbedding_complSingleton x₀)
    (TauCeti.notMem_range_complSingleton_iff x₀) F

/-- `restrictComplSingletonStarAlgEquiv` is an isometry. -/
theorem isometry_restrictComplSingletonStarAlgEquiv [CommSemiring S]
    [NonUnitalNonAssocSemiring A] [PseudoMetricSpace A] [IsTopologicalSemiring A]
    [StarAddMonoid A] [ContinuousStar A] [Module S A] [ContinuousConstSMul S A] (x₀ : K) :
    Isometry (restrictComplSingletonStarAlgEquiv S A x₀) :=
  isometry_restrictStarAlgEquivOfRangeComplSingleton
    (TauCeti.isOpenEmbedding_complSingleton x₀)
    (TauCeti.notMem_range_complSingleton_iff x₀)

end RestrictComplEquiv

end ContinuousMap

end PuncturedCompact
