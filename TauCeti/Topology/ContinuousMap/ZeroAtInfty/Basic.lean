/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Scalar actions, pointwise operators, and reindexing on `C₀(α, β)`

Mathlib equips the space `C₀(α, β)` of continuous functions vanishing at infinity with the sup
distance and, for normed fields, with a normed-space structure. This file supplies the structure
needed for scalar actions beyond normed fields, together with pointwise operators and reindexing
equivalences:

* `ZeroAtInftyContinuousMap.instIsBoundedSMul`: a bounded scalar action on `β` induces one on
  `C₀(α, β)`, so for instance `C₀(α, R)` is a module with contractive action over a seminormed
  ring `R`;
* `ZeroAtInftyContinuousMap.instDistribMulAction`: a distributive monoid action on an
  additive topological monoid `β` where each fixed scalar acts continuously induces a distributive
  monoid action on `C₀(α, β)`;
* `ZeroAtInftyContinuousMap.instContinuousConstSMul`: a distributive scalar action on an
  additive uniform group `β` where each fixed scalar acts continuously induces continuous
  fixed-scalar multiplication on `C₀(α, β)`;
* `ZeroAtInftyContinuousMap.smulConst`: the function `x ↦ f x • b` vanishing at infinity, for a
  scalar function `f : C₀(α, 𝕜)` and a fixed vector `b`;
* `ZeroAtInftyContinuousMap.norm_le` and `ZeroAtInftyContinuousMap.norm_eq_iSup_norm`: the norm
  on `C₀(α, β)` is the supremum of the pointwise norms, so a uniformly `r`-close function stays
  pointwise `r`-close (`ZeroAtInftyContinuousMap.add_apply_mem_ball_add_apply`), and on a nonempty
  space this supremum is attained (`ZeroAtInftyContinuousMap.exists_norm_coe_eq_norm`);
* `ZeroAtInftyContinuousMap.evalCLM`: evaluation at a point as a continuous linear map over an
  arbitrary semiring of scalars;
* `ZeroAtInftyContinuousMap.toBCFₗᵢ`: the inclusion into bounded continuous functions as a linear
  isometry;
* `ZeroAtInftyContinuousMap.compLeftFamily`: a strongly continuous family `u : α → E →L[R] F` of
  continuous linear maps with a uniform bound `‖u x e‖ ≤ C * ‖e‖` acts pointwise as a continuous
  linear map `C₀(α, E) →L[R] C₀(α, F)`, by `f ↦ (x ↦ u x (f x))`;
* `ZeroAtInftyContinuousMap.compLeft`: its constant case, the postcomposition with one continuous
  linear map `u : E →L[R] F` with a uniform bound `‖u e‖ ≤ C * ‖e‖`;
* `ZeroAtInftyContinuousMap.congrLeft` and `ZeroAtInftyContinuousMap.congrLeftStarAlgEquiv`: a
  homeomorphism `α ≃ₜ β` induces a linear isometry equivalence `C₀(α, E) ≃ₗᵢ[R] C₀(β, E)` and a
  norm-preserving star-algebra equivalence `C₀(α, δ) ≃⋆ₐ[R] C₀(β, δ)`;
* `ContinuousMap.isometry_liftZeroAtInfty` and `ContinuousMap.liftZeroAtInftyStarAlgEquiv`: on a
  compact space `α`, lifting `C(α, A)` to `C₀(α, A)` is an isometric star-algebra equivalence;
* `ZeroAtInftyContinuousMap.exists_isCompact_mem_nhds_of_apply_ne_zero`: a function vanishing at
  infinity, with values in a Hausdorff space, is nonzero only at points that have a compact
  neighbourhood. If all compact sets have empty interior, such a function is zero
  (`ZeroAtInftyContinuousMap.eq_zero_of_forall_interior_eq_empty`).

With `α` discrete these are the basic structures of the model space `C₀(I, R)` of
nonarchimedean functional analysis over normed rings; its coordinate structure is developed in
`TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete`.
-/

public section

open Filter
open scoped ZeroAtInfty BoundedContinuousFunction Topology

namespace ZeroAtInftyContinuousMap

variable {α β : Type*} [TopologicalSpace α]

/-- A point at which a function vanishing at infinity, with values in a Hausdorff space, is nonzero
has a compact neighbourhood. -/
theorem exists_isCompact_mem_nhds_of_apply_ne_zero [TopologicalSpace β] [T2Space β] [Zero β]
    {f : C₀(α, β)} {x : α} (hx : f x ≠ 0) : ∃ K, IsCompact K ∧ K ∈ 𝓝 x := by
  obtain ⟨K, hKx, hK⟩ := (disjoint_cocompact_right _).1 <|
    ((map_continuous f).tendsto x).disjoint (disjoint_nhds_nhds.2 hx) (zero_at_infty f)
  exact ⟨K, hK, hKx⟩

/-- If every compact set of `α` has empty interior, as in the rational numbers, then the only
continuous function on `α` that vanishes at infinity, with values in a Hausdorff space, is zero. -/
theorem eq_zero_of_forall_interior_eq_empty [TopologicalSpace β] [T2Space β] [Zero β]
    (f : C₀(α, β)) (h : ∀ K : Set α, IsCompact K → interior K = ∅) : f = 0 := by
  ext x
  by_contra hx
  obtain ⟨K, hK, hxK⟩ := exists_isCompact_mem_nhds_of_apply_ne_zero hx
  simpa [h K hK] using mem_interior_iff_mem_nhds.2 hxK

section PseudoMetric

variable [PseudoMetricSpace β] [Zero β]

/-- A bounded scalar action on `β` induces a bounded scalar action on `C₀(α, β)`. In particular
`C₀(α, R)` has a contractive scalar action of a seminormed ring `R`. -/
instance instIsBoundedSMul {𝕜 : Type*} [PseudoMetricSpace 𝕜] [Zero 𝕜] [SMulZeroClass 𝕜 β]
    [IsBoundedSMul 𝕜 β] : IsBoundedSMul 𝕜 C₀(α, β) where
  dist_smul_pair' c f g := dist_smul_pair c f.toBCF g.toBCF
  dist_pair_smul' c₁ c₂ f := dist_pair_smul c₁ c₂ f.toBCF

end PseudoMetric

/-- A distributive monoid action on an additive topological monoid in which each fixed scalar acts
continuously induces a pointwise distributive monoid action on `C₀(α, β)`. -/
instance instDistribMulAction [TopologicalSpace β] [AddMonoid β] [ContinuousAdd β]
    {R : Type*} [Monoid R] [DistribMulAction R β] [ContinuousConstSMul R β] :
    DistribMulAction R C₀(α, β) :=
  fast_instance% FunLike.distribMulAction

/-- A distributive scalar action on an additive uniform group in which each fixed scalar acts
continuously induces continuous fixed-scalar multiplication on functions vanishing at infinity, with
their sup metric. -/
-- Prefer the existing continuity instances obtained from bounded scalar actions.
instance (priority := 90) instContinuousConstSMul
    [PseudoMetricSpace β] [AddGroup β] [IsUniformAddGroup β]
    {R : Type*} [DistribSMul R β] [ContinuousConstSMul R β] : ContinuousConstSMul R C₀(α, β) where
  continuous_const_smul r := by
    let := uniformContinuousConstSMul_of_continuousConstSMul R β
    exact continuous_iff_continuousAt.2 fun f ↦ tendsto_iff_tendstoUniformly.2 <|
      (uniformContinuous_const_smul r).comp_tendstoUniformly <|
        tendsto_iff_tendstoUniformly.1 Filter.tendsto_id

/-- A scalar acting injectively on `β` acts injectively on `C₀(α, β)`. -/
theorem _root_.IsSMulRegular.zeroAtInftyContinuousMap [TopologicalSpace β] [Zero β] {M : Type*}
    [SMulZeroClass M β] [ContinuousConstSMul M β] {r : M} (hr : IsSMulRegular β r) :
    IsSMulRegular C₀(α, β) r :=
  fun _ _ h ↦ ext fun x ↦ hr (congrArg (· x) h)

section SMulConst

variable [TopologicalSpace β] [Zero β] {𝕜 : Type*} [TopologicalSpace 𝕜] [Zero 𝕜]
  [SMulWithZero 𝕜 β] [ContinuousSMul 𝕜 β]

/-- The function `x ↦ f x • b` in `C₀(α, β)`, for `f : C₀(α, 𝕜)` and `b : β`. -/
def smulConst (f : C₀(α, 𝕜)) (b : β) : C₀(α, β) where
  toFun x := f x • b
  continuous_toFun := f.continuous.smul continuous_const
  zero_at_infty' := by
    simpa using (f.zero_at_infty'.smul_const b :
      Filter.Tendsto (fun x ↦ f x • b) _ (nhds ((0 : 𝕜) • b)))

@[simp]
theorem smulConst_apply (f : C₀(α, 𝕜)) (b : β) (x : α) : f.smulConst b x = f x • b :=
  (rfl)

end SMulConst

section Normed

variable [SeminormedAddCommGroup β]

/-- The norm of a function vanishing at infinity bounds the norm of each of its values. -/
theorem norm_coe_le_norm (f : C₀(α, β)) (x : α) : ‖f x‖ ≤ ‖f‖ :=
  f.toBCF.norm_coe_le_norm x

/-- The norm of a function vanishing at infinity is bounded by `C ≥ 0` exactly when each of its
values is. -/
theorem norm_le {f : C₀(α, β)} {C : ℝ} (hC : 0 ≤ C) : ‖f‖ ≤ C ↔ ∀ x, ‖f x‖ ≤ C :=
  f.toBCF.norm_le hC

/-- The norm of a function vanishing at infinity is the supremum of the norms of its values. -/
theorem norm_eq_iSup_norm (f : C₀(α, β)) : ‖f‖ = ⨆ x, ‖f x‖ :=
  f.toBCF.norm_eq_iSup_norm

/-- **The sup norm is attained**: a function vanishing at infinity on a nonempty space has norm
`‖f‖` at some point. This covers every nonzero `f`, whose domain is necessarily nonempty. -/
theorem exists_norm_coe_eq_norm [Nonempty α] (f : C₀(α, β)) : ∃ x, ‖f x‖ = ‖f‖ := by
  by_cases h : ∃ x₀, 0 < ‖f x₀‖
  · obtain ⟨x₀, hx₀⟩ := h
    have hlim : Tendsto (fun x ↦ ‖f x‖) (cocompact α) (𝓝 0) := by
      simpa using (zero_at_infty f).norm
    obtain ⟨x, hx⟩ := (map_continuous f).norm.exists_forall_ge' x₀
      ((hlim.eventually_lt_const hx₀).mono fun _ ↦ le_of_lt)
    exact ⟨x, (norm_coe_le_norm f x).antisymm ((norm_le (norm_nonneg _)).2 hx)⟩
  · push Not at h
    exact ⟨Classical.arbitrary α, (norm_coe_le_norm f _).antisymm
      ((norm_le (norm_nonneg _)).2 fun x ↦ (h x).trans (norm_nonneg _))⟩

/-- If `a` is uniformly `r`-close to `a₀`, then, for any function `γ`, `γ x + a x` is `r`-close to
`γ x + a₀ x`. -/
theorem add_apply_mem_ball_add_apply {γ : α → β} {a a₀ : C₀(α, β)} {r : ℝ} (h : ‖a - a₀‖ < r)
    (x : α) : γ x + a x ∈ Metric.ball (γ x + a₀ x) r := by
  rw [Metric.mem_ball, dist_eq_norm, add_sub_add_left_eq_sub, ← _root_.sub_apply]
  exact ((a - a₀).norm_coe_le_norm x).trans_lt h

end Normed

section Eval

variable [PseudoMetricSpace β] [AddCommMonoid β] [ContinuousAdd β]
  (𝕜 : Type*) [Semiring 𝕜] [Module 𝕜 β] [ContinuousConstSMul 𝕜 β]

/-- Evaluation at a point, as a continuous linear map `C₀(α, β) →L[𝕜] β`. -/
def evalCLM (x : α) : C₀(α, β) →L[𝕜] β where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_eval_const (F := α →ᵇ β) x).comp isometry_toBCF.continuous

/-- `evalCLM 𝕜 x` evaluates at `x`. -/
@[simp]
theorem evalCLM_apply (x : α) (f : C₀(α, β)) : evalCLM 𝕜 x f = f x := (rfl)

end Eval

section ToBCF

variable [SeminormedAddCommGroup β] (𝕜 : Type*) [PseudoMetricSpace 𝕜] [Semiring 𝕜] [Module 𝕜 β]
  [IsBoundedSMul 𝕜 β]

/-- The inclusion `ZeroAtInftyContinuousMap.toBCF` of functions vanishing at infinity into bounded
continuous functions, as a linear isometry `C₀(α, β) →ₗᵢ[𝕜] (α →ᵇ β)`. -/
def toBCFₗᵢ : C₀(α, β) →ₗᵢ[𝕜] α →ᵇ β where
  toFun := toBCF
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := norm_toBCF_eq_norm

/-- `toBCFₗᵢ 𝕜` is the inclusion `ZeroAtInftyContinuousMap.toBCF`. -/
@[simp]
theorem toBCFₗᵢ_apply (f : C₀(α, β)) : toBCFₗᵢ 𝕜 f = f.toBCF := (rfl)

end ToBCF

section Comparison

variable {β R E F : Type*} [TopologicalSpace β] [SeminormedAddCommGroup E]

/-- Precomposition with a homeomorphism preserves the norm of a function vanishing at infinity. -/
@[simp]
theorem norm_comp_toCocompactMap (f : C₀(β, E)) (e : α ≃ₜ β) :
    ‖f.comp e.toCocompactMap‖ = ‖f‖ :=
  le_antisymm ((norm_le (norm_nonneg f)).2 fun _ ↦ norm_coe_le_norm f _)
    ((norm_le (norm_nonneg _)).2 fun y ↦ by
      simpa using norm_coe_le_norm (f.comp e.toCocompactMap) (e.symm y))

variable [Semiring R] [Module R E] [ContinuousConstSMul R E]
  [SeminormedAddCommGroup F] [Module R F] [ContinuousConstSMul R F]

/-- **Pointwise action of a strongly continuous family.** A family `u : α → E →L[R] F` of
continuous linear maps that is strongly continuous (`x ↦ u x e` is continuous for every `e`) and
uniformly bounded by `‖u x e‖ ≤ C * ‖e‖` acts on `C₀(α, E)` by `f ↦ (x ↦ u x (f x))`, giving a
continuous linear map `C₀(α, E) →L[R] C₀(α, F)`. Its constant case is `compLeft`. -/
def compLeftFamily (u : α → E →L[R] F) (hu : ∀ e, Continuous fun x => u x e)
    (hC : ∃ C, ∀ x e, ‖u x e‖ ≤ C * ‖e‖) : C₀(α, E) →L[R] C₀(α, F) :=
  let L : C₀(α, E) →ₗ[R] C₀(α, F) :=
    { toFun f :=
        { toFun x := u x (f x)
          continuous_toFun := by
            obtain ⟨C, hC⟩ := hC
            exact AddMonoidHomClass.continuous_apply_of_bound hu hC (map_continuous f)
          zero_at_infty' := by
            obtain ⟨C, hC⟩ := hC
            refine squeeze_zero_norm (fun x => hC x (f x)) ?_
            simpa using (zero_at_infty f).norm.const_mul C }
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  { L with
    cont := by
      obtain ⟨C, hC⟩ := hC
      refine AddMonoidHomClass.continuous_of_bound L (max C 0) fun f ↦
        (norm_le (by positivity)).2 fun x ↦ (hC x (f x)).trans ?_
      exact mul_le_mul (le_max_left C 0) (norm_coe_le_norm f x) (norm_nonneg _)
        (le_max_right C 0) }

/-- `compLeftFamily u hu hC` applies `u x` at each point `x`. -/
@[simp]
theorem compLeftFamily_apply (u : α → E →L[R] F) (hu : ∀ e, Continuous fun x => u x e)
    (hC : ∃ C, ∀ x e, ‖u x e‖ ≤ C * ‖e‖) (f : C₀(α, E)) (x : α) :
    compLeftFamily u hu hC f x = u x (f x) := (rfl)

/-- A uniform bound `C` for the family `u` is also a bound for its pointwise action. -/
theorem norm_compLeftFamily_apply_le (u : α → E →L[R] F) (hu : ∀ e, Continuous fun x => u x e)
    (hC : ∃ C, ∀ x e, ‖u x e‖ ≤ C * ‖e‖) {C : ℝ} (hCu : ∀ x e, ‖u x e‖ ≤ C * ‖e‖)
    (f : C₀(α, E)) : ‖compLeftFamily u hu hC f‖ ≤ C * ‖f‖ := by
  rcases le_or_gt 0 C with hC₀ | hC₀
  · exact (norm_le (by positivity)).2 fun x ↦
      (hCu x (f x)).trans (mul_le_mul_of_nonneg_left (norm_coe_le_norm f x) hC₀)
  · have hf : ∀ x, ‖f x‖ = 0 := fun x ↦ by
      have h1 := (norm_nonneg (u x (f x))).trans (hCu x (f x))
      nlinarith [norm_nonneg (f x)]
    have h0 : ‖f‖ = 0 := le_antisymm ((norm_le le_rfl).2 fun x ↦ (hf x).le) (norm_nonneg _)
    rw [h0, mul_zero]
    exact (norm_le le_rfl).2 fun x ↦ by simpa [hf x] using (hCu x (f x))

/-- **Pointwise action of a bounded coefficient map.** A continuous linear map
`u : E →L[R] F` with a uniform bound `‖u x‖ ≤ C * ‖x‖` acts on `C₀(α, E)` by postcomposition,
giving a continuous linear map `C₀(α, E) →L[R] C₀(α, F)`: the constant case of
`compLeftFamily`. -/
def compLeft (u : E →L[R] F) (hu : ∃ C, ∀ x, ‖u x‖ ≤ C * ‖x‖) : C₀(α, E) →L[R] C₀(α, F) :=
  compLeftFamily (fun _ => u) (fun _ => continuous_const) (hu.imp fun _ hC _ => hC)

/-- `compLeft u hu` applies `u` pointwise. -/
@[simp]
theorem compLeft_apply (u : E →L[R] F) (hu : ∃ C, ∀ x, ‖u x‖ ≤ C * ‖x‖) (f : C₀(α, E)) (x : α) :
    compLeft u hu f x = u (f x) := (rfl)

/-- Postcomposing with the zero operator gives the zero operator on `C₀(α, E)`. -/
@[simp]
theorem compLeft_zero (h0 : ∃ C, ∀ x, ‖(0 : E →L[R] F) x‖ ≤ C * ‖x‖) :
    compLeft (α := α) (0 : E →L[R] F) h0 = 0 := by
  ext; simp

/-- `compLeft` is additive in the bounded operator. -/
theorem compLeft_add (u v : E →L[R] F) (hu : ∃ C, ∀ x, ‖u x‖ ≤ C * ‖x‖)
    (hv : ∃ C, ∀ x, ‖v x‖ ≤ C * ‖x‖) (huv : ∃ C, ∀ x, ‖(u + v) x‖ ≤ C * ‖x‖) :
    compLeft (α := α) (u + v) huv = compLeft u hu + compLeft v hv := by
  ext; simp

/-- `compLeft` commutes with scalar multiplication in the bounded operator. -/
theorem compLeft_smul {S : Type*} [Semiring S] [Module S F]
    [SMulCommClass R S F] [ContinuousConstSMul S F] (s : S) (u : E →L[R] F)
    (hu : ∃ C, ∀ x, ‖u x‖ ≤ C * ‖x‖) (hsu : ∃ C, ∀ x, ‖(s • u) x‖ ≤ C * ‖x‖) :
    compLeft (α := α) (s • u) hsu = s • compLeft u hu := by
  ext; simp

/-- The coordinatewise action of a composite is the composite of the coordinatewise actions. -/
theorem compLeft_comp {G : Type*} [SeminormedAddCommGroup G] [Module R G] [ContinuousConstSMul R G]
    (v : F →L[R] G) (u : E →L[R] F) (hv : ∃ C, ∀ y, ‖v y‖ ≤ C * ‖y‖)
    (hu : ∃ C, ∀ x, ‖u x‖ ≤ C * ‖x‖) (hvu : ∃ C, ∀ x, ‖v.comp u x‖ ≤ C * ‖x‖) :
    compLeft (α := α) (v.comp u) hvu = (compLeft v hv).comp (compLeft u hu) := (rfl)

/-- A uniform bound `C` for `u` is also a uniform bound for its coordinatewise action. -/
theorem norm_compLeft_apply_le (u : E →L[R] F) {C : ℝ}
    (hC : ∀ x, ‖u x‖ ≤ C * ‖x‖) (f : C₀(α, E)) : ‖compLeft u ⟨C, hC⟩ f‖ ≤ C * ‖f‖ :=
  norm_compLeftFamily_apply_le _ _ _ (fun _ => hC) f

/-- The coordinatewise action of a bounded coefficient map is itself uniformly bounded. -/
theorem exists_norm_compLeft_apply_le (u : E →L[R] F) (hu : ∃ C, ∀ x, ‖u x‖ ≤ C * ‖x‖) :
    ∃ C, ∀ f : C₀(α, E), ‖compLeft u hu f‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC⟩ := hu
  refine ⟨max C 0, norm_compLeft_apply_le u fun x ↦ ?_⟩
  exact (hC x).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg x))

variable (R E) in
/-- **Reindexing along a homeomorphism.** A homeomorphism `e : α ≃ₜ β` identifies `C₀(α, E)` with
`C₀(β, E)` isometrically, by `f ↦ f ∘ e.symm`. For discrete index types, any equivalence `e` gives
such a homeomorphism `e.toHomeomorphOfDiscrete`. -/
def congrLeft (e : α ≃ₜ β) : C₀(α, E) ≃ₗᵢ[R] C₀(β, E) where
  toFun f := f.comp e.symm.toCocompactMap
  invFun f := f.comp e.toCocompactMap
  left_inv f := by ext; simp
  right_inv f := by ext; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := norm_comp_toCocompactMap f e.symm

/-- `congrLeft R E e f` is `f ∘ e.symm`. -/
@[simp]
theorem congrLeft_apply (e : α ≃ₜ β) (f : C₀(α, E)) (y : β) :
    congrLeft R E e f y = f (e.symm y) := (rfl)

/-- The inverse of reindexing along `e` is reindexing along `e.symm`. -/
@[simp]
theorem congrLeft_symm (e : α ≃ₜ β) : (congrLeft R E e).symm = congrLeft R E e.symm := (rfl)

/-- Reindexing along the identity is the identity. -/
@[simp]
theorem congrLeft_refl : congrLeft R E (Homeomorph.refl α) = LinearIsometryEquiv.refl R _ := (rfl)

/-- Reindexing along a composite is the composite of the reindexings. -/
theorem congrLeft_trans {γ : Type*} [TopologicalSpace γ] (e : α ≃ₜ β) (e' : β ≃ₜ γ) :
    congrLeft R E (e.trans e') = (congrLeft R E e).trans (congrLeft R E e') := (rfl)

/-- Reindexing commutes with the coordinatewise action of a bounded coefficient map. -/
theorem congrLeft_compLeft (e : α ≃ₜ β) (u : E →L[R] F) (hu : ∃ C, ∀ x, ‖u x‖ ≤ C * ‖x‖)
    (f : C₀(α, E)) : congrLeft R F e (compLeft u hu f) = compLeft u hu (congrLeft R E e f) := (rfl)

end Comparison

section StarFunctoriality

variable {R β γ δ : Type*} [TopologicalSpace β] [TopologicalSpace γ] [TopologicalSpace δ]

variable (R δ) in
/-- Reindexing `C₀(α, δ)` along a homeomorphism `e : α ≃ₜ β` as a star-algebra equivalence
`f ↦ f ∘ e.symm`, matching `ZeroAtInftyContinuousMap.congrLeft`. -/
def congrLeftStarAlgEquiv [NonUnitalNonAssocSemiring δ] [IsTopologicalSemiring δ]
    [StarAddMonoid δ] [ContinuousStar δ] [SMulZeroClass R δ] [ContinuousConstSMul R δ]
    (e : α ≃ₜ β) : C₀(α, δ) ≃⋆ₐ[R] C₀(β, δ) where
  toFun f := f.comp e.symm.toCocompactMap
  invFun f := f.comp e.toCocompactMap
  left_inv f := by ext; simp
  right_inv f := by ext; simp
  map_smul' _ _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

/-- `congrLeftStarAlgEquiv R δ e f` evaluates as `f (e.symm y)`. -/
@[simp]
theorem congrLeftStarAlgEquiv_apply [NonUnitalNonAssocSemiring δ] [IsTopologicalSemiring δ]
    [StarAddMonoid δ] [ContinuousStar δ] [SMulZeroClass R δ] [ContinuousConstSMul R δ]
    (e : α ≃ₜ β) (f : C₀(α, δ)) (y : β) :
    congrLeftStarAlgEquiv R δ e f y = f (e.symm y) := (rfl)

/-- The inverse of `congrLeftStarAlgEquiv R δ e` is `congrLeftStarAlgEquiv R δ e.symm`. -/
@[simp]
theorem congrLeftStarAlgEquiv_symm [NonUnitalNonAssocSemiring δ] [IsTopologicalSemiring δ]
    [StarAddMonoid δ] [ContinuousStar δ] [SMulZeroClass R δ] [ContinuousConstSMul R δ]
    (e : α ≃ₜ β) :
    (congrLeftStarAlgEquiv R δ e).symm = congrLeftStarAlgEquiv R δ e.symm := (rfl)

/-- Reindexing along `Homeomorph.refl α` is the identity star-algebra equivalence. -/
@[simp]
theorem congrLeftStarAlgEquiv_refl [NonUnitalNonAssocSemiring δ] [IsTopologicalSemiring δ]
    [StarAddMonoid δ] [ContinuousStar δ] [SMulZeroClass R δ] [ContinuousConstSMul R δ] :
    congrLeftStarAlgEquiv R δ (Homeomorph.refl α) = StarAlgEquiv.refl R C₀(α, δ) := (rfl)

/-- Reindexing along a composite homeomorphism is the composite of the star-algebra equivalences. -/
theorem congrLeftStarAlgEquiv_trans [NonUnitalNonAssocSemiring δ] [IsTopologicalSemiring δ]
    [StarAddMonoid δ] [ContinuousStar δ] [SMulZeroClass R δ] [ContinuousConstSMul R δ]
    (e : α ≃ₜ β) (e' : β ≃ₜ γ) :
    congrLeftStarAlgEquiv R δ (e.trans e') =
      (congrLeftStarAlgEquiv R δ e).trans (congrLeftStarAlgEquiv R δ e') := (rfl)

/-- Reindexing `C₀` along a homeomorphism preserves the supremum norm. -/
@[simp]
theorem norm_congrLeftStarAlgEquiv {E : Type*} [NonUnitalSeminormedRing E] [StarAddMonoid E]
    [ContinuousStar E] [SMulZeroClass R E] [ContinuousConstSMul R E]
    (e : α ≃ₜ β) (f : C₀(α, E)) :
    ‖congrLeftStarAlgEquiv R E e f‖ = ‖f‖ :=
  norm_comp_toCocompactMap f e.symm

end StarFunctoriality

end ZeroAtInftyContinuousMap

namespace ContinuousMap

section CompactLift

variable {R α β E A : Type*} [TopologicalSpace α] [CompactSpace α]

/-- On a compact space, `ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty` is an isometry. -/
theorem isometry_liftZeroAtInfty [PseudoMetricSpace β] [Zero β] :
    Isometry (ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty : C(α, β) → C₀(α, β)) :=
  Isometry.of_dist_eq fun f g ↦ by
    have h (h : C(α, β)) :
        (ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty h).toBCF =
          BoundedContinuousFunction.mkOfCompact h := by
      ext x
      simp
    rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist, h, h,
      BoundedContinuousFunction.dist_mkOfCompact]

/-- On a compact space, `ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty` preserves the
supremum norm. -/
@[simp]
theorem norm_liftZeroAtInfty [SeminormedAddCommGroup E] (f : C(α, E)) :
    ‖ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty f‖ = ‖f‖ :=
  isometry_liftZeroAtInfty.norm_map_of_map_zero (by ext; simp) f

variable (R α A) in
/-- On a compact space `α`, `C(α, A)` and `C₀(α, A)` are canonically isomorphic as star
algebras via `ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty`. -/
def liftZeroAtInftyStarAlgEquiv [NonUnitalNonAssocSemiring A] [TopologicalSpace A]
    [IsTopologicalSemiring A] [StarAddMonoid A] [ContinuousStar A] [SMulZeroClass R A]
    [ContinuousConstSMul R A] : C(α, A) ≃⋆ₐ[R] C₀(α, A) where
  toEquiv := ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty
  map_smul' _ _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

/-- As a map, `liftZeroAtInftyStarAlgEquiv R α A` is
`ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty`. -/
@[simp]
theorem coe_liftZeroAtInftyStarAlgEquiv [NonUnitalNonAssocSemiring A] [TopologicalSpace A]
    [IsTopologicalSemiring A] [StarAddMonoid A] [ContinuousStar A] [SMulZeroClass R A]
    [ContinuousConstSMul R A] :
    ⇑(liftZeroAtInftyStarAlgEquiv R α A) =
      ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty := (rfl)

/-- The inverse of `liftZeroAtInftyStarAlgEquiv R α A` forgets the zero-at-infinity witness. -/
@[simp]
theorem liftZeroAtInftyStarAlgEquiv_symm_apply [NonUnitalNonAssocSemiring A]
    [TopologicalSpace A] [IsTopologicalSemiring A] [StarAddMonoid A] [ContinuousStar A]
    [SMulZeroClass R A] [ContinuousConstSMul R A] (f : C₀(α, A)) :
    (liftZeroAtInftyStarAlgEquiv R α A).symm f = f.toContinuousMap := (rfl)

end CompactLift

end ContinuousMap
