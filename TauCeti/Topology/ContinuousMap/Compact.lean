/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.ContinuousMap.Ordered

/-!
# Uniform positivity of continuous functions

Let `𝕜` be a linearly ordered semiring (`IsOrderedRing 𝕜`) with a topology in which addition and
multiplication by a constant are continuous, so that `C(X, 𝕜)` is a `𝕜`-module. The continuous
functions into `𝕜` that are bounded below by a positive constant (the uniformly positive functions)
form a convex set. On a compact domain this set is open for the compact-open topology (the uniform
topology when `𝕜 = ℝ`). Openness needs only a linear order with a zero on `𝕜` whose lower rays
`Set.Iic a` are closed: the pointwise positive functions form an open set, and on a nonempty
compact domain each of them attains a positive minimum.
These facts apply, for example, to separating positive continuous functions in the proof of
Pietsch domination.

Now let `𝕜` be a linearly ordered semifield (`IsOrderedRing 𝕜`, so addition need not be strictly
monotone) in which `a ≤ b` gives `b = a + c` for some `c` (`ExistsAddOfLE 𝕜`), such as `ℝ≥0`, any
linearly ordered field, or `ℝ≥0` with `max` as addition, again with continuous addition and
continuous multiplication by a constant. A linear functional `L` on `C(X, 𝕜)` with `L g < u` for
every uniformly positive `g` is nonpositive on them, since they form a cone. It is then nonpositive
on every nonnegative function `h`: if `0 < L h`, then a suitable nonnegative multiple of `h` plus
the constant function `1` is uniformly positive and has positive value under `L`. In the
real-valued proof of Pietsch domination this gives the sign of the functional produced by
separating the uniformly positive functions from a cone: it is nonpositive on the nonnegative
functions, so its negation is a positive functional.

Precomposition with a homeomorphism of compact spaces is a linear isometry equivalence for the
supremum norms.

The union of the ranges of two continuous maps out of compact spaces is a compact space. A
continuous map from a compact space into a metric space (or normed additive group) stays at
a uniform positive distance from every point outside its range, and attains its supremum norm
when the domain is nonempty. A real-valued one is bounded in absolute value by its supremum
norm. Consequently a cost `f x + f y - 2 m`, whose level `m` moves by at most the supremum norm
of the change of `f`, moves by at most four times that norm.

Between pseudometric spaces, with compact domain, the continuous maps which have two points at
distance at most `δ` with images at distance at least `η` form a closed set.

Two convergence criteria compare a family of continuous maps pointwise with other convergent
families: one in the supremum norm on compact spaces, and one in the compact-open topology on an
arbitrary space, for values obtained from a single function at times which tend to its limit filter
uniformly.

## Main results

* `ContinuousMap.tendsto_zero_of_forall_apply_eq_or` and
  `ContinuousMap.tendsto_const_of_forall_apply_eq_comp`: convergence of a family whose values are
  values of families with known limits.

* `ContinuousMap.convex_uniformlyPositive`: the uniformly positive functions form a convex set.
* `ContinuousMap.isOpen_uniformlyPositive`: for a linear order `𝕜` with a zero whose lower rays
  `Set.Iic a` are closed, the uniformly positive functions on a compact space form an open set for
  the compact-open topology.
* `ContinuousMap.compactSpace_range_union`: the union of the ranges of two continuous maps out of
  compact spaces is compact.
* `ContinuousMap.exists_pos_le_dist_of_notMem_range`: a continuous map from a compact space into a
  metric space has `dist (f x) y` bounded below by a positive constant when `y ∉ Set.range f`.
* `ContinuousMap.exists_pos_le_norm_sub_of_notMem_range`: the normed-group form `δ ≤ ‖f x - y‖`.
* `ContinuousMap.abs_apply_le_norm`: a real-valued continuous map on a compact space has
  `|f x| ≤ ‖f‖`.
* `ContinuousMap.norm_mul_apply_sub_mul_apply_le`: on a compact space, the difference of the values
  of a product `f * g` at two points is at most `‖f‖ ‖g x - g y‖ + ‖f x - f y‖ ‖g‖`.
* `ContinuousMap.norm_eq_iSup_of_nonneg`: the norm of a nonnegative real-valued continuous map on a
  compact space is the supremum of its values.
* `ContinuousMap.abs_add_sub_two_mul_sub_le`: `f x + f y - 2 m` is `4`-Lipschitz in `f` for the
  supremum norm when the level `m` is `1`-Lipschitz.
* `ContinuousMap.exists_norm_coe_eq_norm`: a continuous map on a nonempty compact space attains
  its supremum norm.
* `ContinuousMap.isClosed_setOf_exists_dist_le_and_le_dist`: the maps with two points at distance
  at most `δ` whose images are at distance at least `η` form a closed set.
* `Homeomorph.compLinearIsometryEquiv`: precomposition with a homeomorphism `X ≃ₜ Y` of compact
  spaces, as a linear isometry equivalence `C(Y, E) ≃ₗᵢ[𝕜] C(X, E)`.
* `TauCeti.instIsBoundedSMulContinuousMap`: on a compact domain, pointwise scalar multiplication
  satisfies `‖g • f‖ ≤ ‖g‖ * ‖f‖` for the sup norms.
* `ContinuousMap.norm_evalCLM_le_one`, `ContinuousMap.norm_evalCLM`: point evaluation on `C(K, E)`
  for compact `K` has operator norm at most `1`, and exactly `1` when `E` has nontrivial topology.
* `LinearMap.apply_nonpos_of_forall_uniformlyPositive_lt`: a linear functional on `C(X, 𝕜)` that
  stays strictly below some `u` on the uniformly positive functions is nonpositive on the
  nonnegative functions.
-/

public section

open Filter Topology

open Metric

namespace ContinuousMap

variable {ι α X Y Z E : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A family in `C(X, E)` whose value at each point is a value of one of two families tending to
`0`, tends to `0`. -/
theorem tendsto_zero_of_forall_apply_eq_or [CompactSpace X] [CompactSpace Y] [CompactSpace Z]
    [SeminormedAddCommGroup E] {l : Filter ι}
    {F : ι → C(X, E)} {G : ι → C(Y, E)} {H : ι → C(Z, E)}
    (h : ∀ x, (∃ y, ∀ i, F i x = G i y) ∨ ∃ z, ∀ i, F i x = H i z)
    (hG : Tendsto G l (𝓝 0)) (hH : Tendsto H l (𝓝 0)) : Tendsto F l (𝓝 0) := by
  refine squeeze_zero_norm (a := fun i ↦ ‖G i‖ + ‖H i‖) (fun i ↦ ?_)
    (by simpa using hG.norm.add hH.norm)
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ ?_
  rcases h x with ⟨y, hy⟩ | ⟨z, hz⟩
  · rw [hy]
    exact ((G i).norm_coe_le_norm y).trans (le_add_of_nonneg_right (norm_nonneg _))
  · rw [hz]
    exact ((H i).norm_coe_le_norm z).trans (le_add_of_nonneg_left (norm_nonneg _))

/-- A family in `C(X, E)` obtained from a function `d` with limit `c` by evaluating at points
`τ i x` which tend to the limit filter uniformly in `x`, tends to the constant `c`. -/
theorem tendsto_const_of_forall_apply_eq_comp [UniformSpace E] {m : Filter ι} {l : Filter α}
    {d : α → E} {c : E} {τ : ι → X → α} (hτ : Tendsto (Function.uncurry τ) (m ×ˢ ⊤) l)
    {F : ι → C(X, E)} (hF : ∀ i x, F i x = d (τ i x)) (hd : Tendsto d l (𝓝 c)) :
    Tendsto F m (𝓝 (const X c)) :=
  tendsto_of_tendstoLocallyUniformly
    (tendsto_prod_top_iff.1 ((hd.comp hτ).congr fun p ↦ (hF p.1 p.2).symm)).tendstoLocallyUniformly

end ContinuousMap

variable {X : Type*} [TopologicalSpace X]

namespace ContinuousMap

/-- For a compact pseudometric space `α`, the continuous maps `f` from `α` to a pseudometric space
with two points at distance at most `δ` whose images are at distance at least `η` form a closed
set. -/
theorem isClosed_setOf_exists_dist_le_and_le_dist {α β : Type*} [PseudoMetricSpace α]
    [CompactSpace α] [PseudoMetricSpace β] (δ η : ℝ) :
    IsClosed {f : C(α, β) | ∃ x y, dist x y ≤ δ ∧ η ≤ dist (f x) (f y)} := by
  have himage : {f : C(α, β) | ∃ x y, dist x y ≤ δ ∧ η ≤ dist (f x) (f y)} =
      Prod.fst '' {p : C(α, β) × α × α | dist p.2.1 p.2.2 ≤ δ ∧
        η ≤ dist (p.1 p.2.1) (p.1 p.2.2)} := by
    ext f
    simp
  rw [himage]
  exact isClosedMap_fst_of_compactSpace _ <|
    .and (isClosed_le (by fun_prop) continuous_const) (isClosed_le continuous_const (by fun_prop))

/-- Let `𝕜` be a linearly ordered semiring (`IsOrderedRing 𝕜`) with a topology in which addition
and multiplication by a constant are continuous. The continuous functions into `𝕜` that are
uniformly bounded below by a positive constant form a convex set. -/
theorem convex_uniformlyPositive {𝕜 : Type*} [Semiring 𝕜] [LinearOrder 𝕜] [IsOrderedRing 𝕜]
    [TopologicalSpace 𝕜] [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜] :
    Convex 𝕜 {h : C(X, 𝕜) | ∃ δ > 0, ∀ x, δ ≤ h x} := by
  rintro h₁ ⟨δ₁, hδ₁, h₁δ⟩ h₂ ⟨δ₂, hδ₂, h₂δ⟩ a b ha hb hab
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun f ↦ ?_⟩
  have e₁ := (min_le_left δ₁ δ₂).trans (h₁δ f)
  have e₂ := (min_le_right δ₁ δ₂).trans (h₂δ f)
  simp only [add_apply, smul_apply, smul_eq_mul]
  calc
    min δ₁ δ₂ = a * min δ₁ δ₂ + b * min δ₁ δ₂ := by rw [← add_mul, hab, one_mul]
    _ ≤ a * h₁ f + b * h₂ f := by gcongr

/-- Let `𝕜` be a linear order with zero whose topology makes every lower ray `Set.Iic a` closed
(`ClosedIicTopology 𝕜`). On a compact space, the continuous functions into `𝕜` that are uniformly
bounded below by a positive constant form an open set for the compact-open topology. For
real-valued functions this is the uniform topology. -/
theorem isOpen_uniformlyPositive {𝕜 : Type*} [Zero 𝕜] [LinearOrder 𝕜] [TopologicalSpace 𝕜]
    [ClosedIicTopology 𝕜] [CompactSpace X] :
    IsOpen {h : C(X, 𝕜) | ∃ δ > 0, ∀ x, δ ≤ h x} := by
  refine isOpen_iff_mem_nhds.2 fun h ⟨δ, hδ, hhδ⟩ ↦ Filter.mem_of_superset
    ((isOpen_setOfPred_mapsTo isCompact_univ isOpen_Ioi).mem_nhds
      fun x _ ↦ hδ.trans_le (hhδ x)) fun g hg ↦ ?_
  -- On an empty `X` any `δ > 0` is a lower bound. On a nonempty compact `X`, the pointwise
  -- positive `g` attains a positive minimum.
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨δ, hδ, isEmptyElim⟩
  · obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty g.continuous.continuousOn
    exact ⟨g x₀, hg (Set.mem_univ x₀), fun x ↦ hx₀ (Set.mem_univ x)⟩

/-- The union of the ranges of two continuous maps out of compact spaces is a compact space. -/
theorem compactSpace_range_union {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace X] [CompactSpace Y] (f : C(X, Z)) (g : C(Y, Z)) :
    CompactSpace ↥(Set.range f ∪ Set.range g) :=
  isCompact_iff_compactSpace.1 ((isCompact_range f.continuous).union (isCompact_range g.continuous))

/-- A continuous map from a compact space into a metric space stays at a uniform positive distance
from every point outside its range. -/
theorem exists_pos_le_dist_of_notMem_range {Y : Type*} [CompactSpace X] [MetricSpace Y]
    (f : C(X, Y)) {y : Y} (hy : y ∉ Set.range f) :
    ∃ δ > 0, ∀ x, δ ≤ dist (f x) y := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨1, zero_lt_one, isEmptyElim⟩
  · obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (f.continuous.dist continuous_const).continuousOn
    exact ⟨dist (f x₀) y, dist_pos.2 fun h ↦ hy ⟨x₀, h⟩, fun x ↦ hx₀ trivial⟩

/-- A continuous map from a compact space into a normed additive group has `‖f x - y‖` uniformly
bounded below by a positive constant whenever `y ∉ Set.range f`. -/
theorem exists_pos_le_norm_sub_of_notMem_range {E : Type*} [CompactSpace X] [NormedAddCommGroup E]
    (f : C(X, E)) {y : E} (hy : y ∉ Set.range f) :
    ∃ δ > 0, ∀ x, δ ≤ ‖f x - y‖ := by
  simpa only [dist_eq_norm] using f.exists_pos_le_dist_of_notMem_range hy

/-- A real-valued continuous map on a compact space is bounded in absolute value by its supremum
norm. -/
theorem abs_apply_le_norm [CompactSpace X] (f : C(X, ℝ)) (x : X) : |f x| ≤ ‖f‖ :=
  Real.norm_eq_abs (f x) ▸ f.norm_coe_le_norm x

/-- The oscillation of a product of continuous functions on a compact space, in terms of the
oscillations and the supremum norms of the factors. -/
theorem norm_mul_apply_sub_mul_apply_le {R : Type*} [CompactSpace X] [NonUnitalSeminormedRing R]
    (f g : C(X, R)) (x y : X) :
    ‖(f * g) x - (f * g) y‖ ≤ ‖f‖ * ‖g x - g y‖ + ‖f x - f y‖ * ‖g‖ := by
  rw [mul_apply, mul_apply, ← sub_add_sub_cancel (f x * g x) (f x * g y), ← mul_sub, ← sub_mul]
  refine norm_add_le_of_le (norm_mul_le_of_le ?_ le_rfl) (norm_mul_le_of_le le_rfl ?_)
  exacts [f.norm_coe_le_norm x, g.norm_coe_le_norm y]

/-- The norm of a nonnegative continuous function on a compact space is the supremum of its values.
On the empty space both sides are `0`. -/
theorem norm_eq_iSup_of_nonneg [CompactSpace X] {f : C(X, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    ‖f‖ = ⨆ x, f x := by
  simp only [f.norm_eq_iSup_norm, Real.norm_of_nonneg (hf _)]

/-- For `f, g : C(X, ℝ)` on a compact space, a cost `f x + f y - 2 m` paying the values at two
points minus twice a level `m` is `4`-Lipschitz for the supremum norm when the level is
`1`-Lipschitz: if `|m - m'| ≤ ‖f - g‖`, then
`|(f x + f y - 2 m) - (g x + g y - 2 m')| ≤ 4 ‖f - g‖`. -/
theorem abs_add_sub_two_mul_sub_le [CompactSpace X] (f g : C(X, ℝ)) (x y : X) {m m' : ℝ}
    (hm : |m - m'| ≤ ‖f - g‖) :
    |(f x + f y - 2 * m) - (g x + g y - 2 * m')| ≤ 4 * ‖f - g‖ := by
  have hx := (f - g).abs_apply_le_norm x
  have hy := (f - g).abs_apply_le_norm y
  rw [sub_apply, abs_le] at hx hy
  rw [abs_le] at hm ⊢
  constructor <;> linarith [hm.1, hm.2, hx.1, hx.2, hy.1, hy.2]

/-- A continuous map on a nonempty compact space attains its supremum norm. -/
theorem exists_norm_coe_eq_norm {E : Type*} [CompactSpace X] [Nonempty X]
    [SeminormedAddCommGroup E] (f : C(X, E)) : ∃ x, ‖f x‖ = ‖f‖ := by
  obtain ⟨x, -, hx⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty f.continuous.norm.continuousOn
  exact ⟨x, le_antisymm (f.norm_coe_le_norm x)
    (f.norm_le_of_nonempty.mpr fun y ↦ hx (Set.mem_univ y))⟩

/-- Point evaluation on `C(K, E)` has operator norm at most `1`. -/
theorem norm_evalCLM_le_one {K 𝕜 E : Type*} [TopologicalSpace K] [CompactSpace K]
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (x : K) :
    ‖evalCLM 𝕜 (M := E) x‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [evalCLM_apply, one_mul] using f.norm_coe_le_norm x

/-- Point evaluation on `C(K, E)` has operator norm `1` when `E` has nontrivial topology. -/
@[simp]
theorem norm_evalCLM {K 𝕜 E : Type*} [TopologicalSpace K] [CompactSpace K]
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NontrivialTopology E] (x : K) :
    ‖evalCLM 𝕜 (M := E) x‖ = 1 := by
  refine le_antisymm (norm_evalCLM_le_one x) ?_
  obtain ⟨v, hv⟩ := exists_norm_ne_zero E
  -- The constant function `v` has the same norm as `v`, and evaluates to `v` at `x`.
  have hc : ‖const K v‖ = ‖v‖ :=
    ((norm_le _ (norm_nonneg v)).2 fun _ ↦ le_rfl).antisymm ((const K v).norm_coe_le_norm x)
  simpa only [evalCLM_apply, const_apply, hc, div_self hv] using
    (evalCLM 𝕜 (M := E) x).ratio_le_opNorm (const K v)

/-- A continuous function on a compact space in the closure of the span of a set `S` of continuous
functions is a uniform limit of linear combinations of any set of functions containing those of
`S`. -/
theorem ofFun_mem_closure_span_of_mem_topologicalClosure {X R M : Type*}
    [TopologicalSpace X] [CompactSpace X] [Semiring R] [UniformSpace M] [AddCommGroup M]
    [IsTopologicalAddGroup M] [Module R M] [ContinuousConstSMul R M] {S : Set C(X, M)}
    {S' : Set (X → M)} (hS : ∀ ψ ∈ S, ⇑ψ ∈ S') {φ : X → M} (hφc : Continuous φ)
    (hφ : ⟨φ, hφc⟩ ∈ (Submodule.span R S).topologicalClosure) :
    UniformFun.ofFun φ ∈
      _root_.closure (UniformFun.ofFun '' (Submodule.span R S' : Set (X → M))) := by
  have hc : Continuous fun f : C(X, M) ↦ UniformFun.ofFun ⇑f :=
    ContinuousMap.isUniformEmbedding_uniformFunOfFun.uniformContinuous.continuous
  have hle : Submodule.span R S ≤
      (Submodule.span R S').comap (FunLike.coeLinearMap R C(X, M)) :=
    Submodule.span_le.2 fun ψ hψ ↦ Submodule.subset_span (hS ψ hψ)
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hφ
  exact map_mem_closure (f := fun f : C(X, M) ↦ UniformFun.ofFun ⇑f) hc hφ
    fun f hf ↦ ⟨⇑f, hle hf, rfl⟩

end ContinuousMap

namespace Homeomorph

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace X] [CompactSpace Y]
  (𝕜 E : Type*) [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E] [ContinuousConstSMul 𝕜 E]

/-- Precomposition with a homeomorphism `X ≃ₜ Y` of compact spaces, as a linear isometry
equivalence `C(Y, E) ≃ₗᵢ[𝕜] C(X, E)` for the supremum norms. -/
def compLinearIsometryEquiv (e : X ≃ₜ Y) : C(Y, E) ≃ₗᵢ[𝕜] C(X, E) where
  __ := e.symm.continuousMapCongr (Homeomorph.refl E)
  map_add' f g := ContinuousMap.add_comp f g e.toContinuousMap
  map_smul' c f := ContinuousMap.smul_comp c f e.toContinuousMap
  norm_map' f := by
    rw [ContinuousMap.norm_eq_iSup_norm, ContinuousMap.norm_eq_iSup_norm]
    exact e.surjective.iSup_comp fun y ↦ ‖f y‖

/-- `e.compLinearIsometryEquiv 𝕜 E` sends `f` to `f ∘ e`. -/
@[simp]
theorem compLinearIsometryEquiv_apply (e : X ≃ₜ Y) (f : C(Y, E)) :
    e.compLinearIsometryEquiv 𝕜 E f = f.comp e.toContinuousMap :=
  (rfl)

/-- The inverse of precomposition with `e` is precomposition with `e.symm`. -/
@[simp]
theorem compLinearIsometryEquiv_symm (e : X ≃ₜ Y) :
    (e.compLinearIsometryEquiv 𝕜 E).symm = e.symm.compLinearIsometryEquiv 𝕜 E :=
  (rfl)

/-- Precomposition with the identity is the identity. -/
@[simp]
theorem compLinearIsometryEquiv_refl :
    (Homeomorph.refl X).compLinearIsometryEquiv 𝕜 E = LinearIsometryEquiv.refl 𝕜 C(X, E) := by
  ext f x
  simp

/-- Precomposition with a composite is the composite of the precompositions, in the opposite
order. -/
theorem compLinearIsometryEquiv_trans {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (e : X ≃ₜ Y) (e' : Y ≃ₜ Z) :
    (e.trans e').compLinearIsometryEquiv 𝕜 E =
      (e'.compLinearIsometryEquiv 𝕜 E).trans (e.compLinearIsometryEquiv 𝕜 E) := by
  ext f x
  simp

end Homeomorph

namespace TauCeti

/-- On a compact domain, pointwise scalar multiplication of continuous functions is bounded by
the product of their sup norms: `‖g • f‖ ≤ ‖g‖ * ‖f‖`. -/
instance instIsBoundedSMulContinuousMap {R E : Type*} [CompactSpace X] [SeminormedRing R]
    [SeminormedAddCommGroup E] [Module R E] [IsBoundedSMul R E] :
    IsBoundedSMul C(X, R) C(X, E) :=
  .of_norm_smul_le fun g f ↦ (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ by
    rw [ContinuousMap.smul_apply']
    exact (norm_smul_le (g x) (f x)).trans
      (mul_le_mul (g.norm_coe_le_norm x) (f.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _))

end TauCeti

namespace LinearMap

/-- A linear functional `L` on `C(X, 𝕜)` with `L g < u` for every function `g` bounded below by a
positive constant is nonpositive on the nonnegative functions. Here `𝕜` is a linearly ordered
semifield (`IsOrderedRing 𝕜`, so addition need not be strictly monotone) in which `a ≤ b` gives
`b = a + c` for some `c` (`ExistsAddOfLE 𝕜`), such as `ℝ≥0`, any linearly ordered field, or `ℝ≥0`
with `max` as addition, with a topology in which addition and multiplication by a constant are
continuous. -/
theorem apply_nonpos_of_forall_uniformlyPositive_lt {𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜]
    [IsOrderedRing 𝕜] [ExistsAddOfLE 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
    [ContinuousConstSMul 𝕜 𝕜] (L : C(X, 𝕜) →ₗ[𝕜] 𝕜) {u : 𝕜}
    (hL : ∀ h ∈ {h : C(X, 𝕜) | ∃ δ > 0, ∀ x, δ ≤ h x}, L h < u) {h : C(X, 𝕜)} (hh : 0 ≤ h) :
    L h ≤ 0 := by
  -- Multiplication by a positive element is strictly monotone in a linearly ordered semifield,
  -- even when addition is not.
  have := PosMulMono.toPosMulReflectLT (α := 𝕜)
  have := PosMulReflectLT.toPosMulStrictMono 𝕜
  -- The uniformly positive functions form a cone, so `L` is nonpositive on them: if `L g > 0`,
  -- then `0 < L g < u`, so `t • g` with `t = u / L g` is uniformly positive and `L (t • g) = u`.
  have hL' (g : C(X, 𝕜)) (hg : g ∈ {h : C(X, 𝕜) | ∃ δ > 0, ∀ x, δ ≤ h x}) : L g ≤ 0 := by
    by_contra! hpos
    obtain ⟨δ, hδ, hgδ⟩ := hg
    have ht : 0 < u / L g := div_pos (hpos.trans (hL g ⟨δ, hδ, hgδ⟩)) hpos
    have hlt := hL ((u / L g) • g) ⟨_, mul_pos ht hδ, fun x ↦ by
      simpa using mul_le_mul_of_nonneg_left (hgδ x) ht.le⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hlt
    exact lt_irrefl u hlt
  -- As `L 1 ≤ 0 < 1`, write `1 = L 1 + s`. Then `0 ≤ s`, since `s < 0` would give `L 1 + s ≤ 0`.
  -- If `0 < L h`, then `t • h + 1` with `t = s / L h` is uniformly positive and
  -- `L (t • h + 1) = s + L 1 = 1` is positive.
  have h1 := hL' 1 ⟨1, one_pos, fun _ ↦ le_rfl⟩
  obtain ⟨s, hs⟩ := exists_add_of_le (h1.trans zero_le_one)
  have hs0 : 0 ≤ s := le_of_not_gt fun hs0 ↦
    (add_nonpos h1 hs0.le).not_gt (hs ▸ zero_lt_one)
  by_contra! hpos
  have hle := hL' ((s / L h) • h + 1) ⟨1, one_pos, fun x ↦
    le_add_of_nonneg_left (mul_nonneg (div_nonneg hs0 hpos.le) (hh x))⟩
  rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne', add_comm, ← hs] at hle
  exact hle.not_gt one_pos

end LinearMap
