/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Curry
public import TauCeti.Analysis.Normed.Group.NullFamily
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Analysis.Normed.Group.Indicator
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import TauCeti.Algebra.Module.LinearMap.FiniteRank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import TauCeti.Topology.ContinuousMap.Bounded.FiniteSupport
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.ExtendByZero

/-!
# The model space `C₀(I, E)` on a discrete index

For a discrete space `I`, the cocompact filter on `I` is the cofinite filter, so `C₀(I, E)` is
the space of families `I → E` tending to zero along the cofinite filter, with the sup norm. Over
a complete ultrametric normed ring `R`, the spaces `C₀(I, R)` are the model spaces of
nonarchimedean functional analysis: orthonormalisable Banach modules are those linearly isometric
to some `C₀(I, R)`.

This file develops the coordinate structure of `C₀(I, E)`:

* `ZeroAtInftyContinuousMap.mkOfDiscrete`: a family tending to zero along the cofinite filter as
  an element of `C₀(I, E)`;
* `ZeroAtInftyContinuousMap.exists_continuousLinearMap_apply_eq`: a bounded family of operators
  tending to zero pointwise defines a bounded operator into `C₀(ι, F)`.
* `ZeroAtInftyContinuousMap.single i x`: the coordinate vector supported at `i` with value `x`,
  of norm `‖x‖` (`ZeroAtInftyContinuousMap.norm_single`), so that on an infinite index the
  coordinate vectors with a fixed nonzero value are not norm null
  (`ZeroAtInftyContinuousMap.not_tendsto_single_cofinite`); a finite sum of coordinate vectors at
  distinct coordinates has the maximum of their norms
  (`ZeroAtInftyContinuousMap.nnnorm_sum_single`), so any family supported on a finite set has norm
  equal to its maximum on that set (`ZeroAtInftyContinuousMap.norm_eq_sup_of_forall_eq_zero`);
  `single i` is multiplicative (`ZeroAtInftyContinuousMap.single_mul`), and multiplying by
  `single i b` keeps only the coordinate `i` (`ZeroAtInftyContinuousMap.single_mul_left`,
  `ZeroAtInftyContinuousMap.single_mul_right`);
* `ZeroAtInftyContinuousMap.not_exists_identity`: on an infinite index, `C₀(I, β)` has no
  multiplicative identity;
* `ZeroAtInftyContinuousMap.singleCLM R i`: the isometry `x ↦ single i x` as a continuous linear
  map;
* `ZeroAtInftyContinuousMap.tendsto_toWeakDual_evalCLM_cofinite` and
  `ZeroAtInftyContinuousMap.opNorm_evalCLM`: the coordinate functionals `evalCLM R i` of
  `C₀(I, R)` are weak-star null along the cofinite filter, and over a nontrivially normed field and
  nontrivial normed space have operator norm `1`;
* `ZeroAtInftyContinuousMap.cons`: prepend one entry to a null sequence, with norm
  `max ‖b‖ ‖f‖` (`ZeroAtInftyContinuousMap.norm_cons`);
* `ZeroAtInftyContinuousMap.exists_norm_coe_eq_norm`: the sup norm is attained at some
  coordinate when `I` is nonempty;
* `ZeroAtInftyContinuousMap.hasSum_single`: every `f` is the unconditional sum of its coordinate
  vectors `single i (f i)`, every continuous linear map out of `C₀(I, E)` is given by its
  coordinate-map series (`ZeroAtInftyContinuousMap.hasSum_comp_singleCLM`), and for scalar families
  `f = ∑ i, f i • single i 1` (`ZeroAtInftyContinuousMap.hasSum_smul_single_one`);
* `ZeroAtInftyContinuousMap.dense_setOf_finite_support` and
  `ZeroAtInftyContinuousMap.dense_span_single_one`: finitely supported families are dense, and
  the coordinate vectors `single i 1` span a dense submodule of `C₀(I, R)`; the span of those
  with `i` in a finite set `S` consists of the families vanishing off `S`
  (`ZeroAtInftyContinuousMap.mem_span_image_single_one_iff`);
* `ZeroAtInftyContinuousMap.closure_setOf_hasFiniteSupport_eq_range_toBCF`:
  the uniform closure of finitely supported bounded continuous functions is the image of
  `C₀(I, E)` under `ZeroAtInftyContinuousMap.toBCF`; for sequences this identifies
  `c₀` inside `ℓ∞`;
* `ZeroAtInftyContinuousMap.linearIndependent_single_one`: the coordinate vectors `single i 1`
  are linearly independent, so over a ring with the strong rank condition a finitely generated
  submodule contains only finitely many of them
  (`ZeroAtInftyContinuousMap.finite_setOf_single_one_mem`);
* `ZeroAtInftyContinuousMap.continuousLinearMap_ext`: continuous linear maps out of `C₀(I, E)`
  are determined by their values on coordinate vectors;
* `ZeroAtInftyContinuousMap.indicatorCLM R S`: the coordinate projection `f ↦ S.indicator f`
  onto a set `S` of indices, of norm at most one; it has finite rank when `S` is finite and the
  coefficients form a finitely generated module, as on `C₀(I, R)`
  (`ZeroAtInftyContinuousMap.isFiniteRank_indicatorCLM`); these projections converge
  to the original family when every coordinate is retained eventually
  (`ZeroAtInftyContinuousMap.tendsto_indicatorCLM`).

It also compares the model spaces over different discrete index types. These isometries send
coordinate vectors to coordinate vectors and commute with the coordinatewise action
`ZeroAtInftyContinuousMap.compLeft` of a bounded coefficient map:

* `ZeroAtInftyContinuousMap.sumEquiv`: `C₀(I ⊕ J, E) ≃ₗᵢ[R] C₀(I, E) × C₀(J, E)`;
* `ZeroAtInftyContinuousMap.equivFunOnFintype`: `C₀(I, E) ≃ₗᵢ[R] (I → E)` for finite `I`;
* `ZeroAtInftyContinuousMap.curryEquiv`: `C₀(I × J, E) ≃ₗᵢ[R] C₀(I, C₀(J, E))`, constructed for
  arbitrary topological spaces in `TauCeti.Topology.ContinuousMap.ZeroAtInfty.Curry`.

Reindexing along an equivalence `e : I ≃ J` is the case `e.toHomeomorphOfDiscrete` of
`ZeroAtInftyContinuousMap.congrLeft`.

None of these statements needs completeness or the ultrametric inequality. The extension of
bounded families to continuous linear maps out of `C₀(I, R)` is developed in
`TauCeti.Topology.ContinuousMap.ZeroAtInfty.LinearCombination`.

## References

* P. Schneider, *Nonarchimedean Functional Analysis*, Springer, 2002, §10.
* J.-P. Serre, *Endomorphismes complètement continus des espaces de Banach p-adiques*,
  Publ. Math. IHÉS 12 (1962), 69–85.
-/

public section

open Filter Topology
open scoped ZeroAtInfty

namespace ZeroAtInftyContinuousMap

variable {I β : Type*} [TopologicalSpace I] [DiscreteTopology I]

section Zero

variable [TopologicalSpace β] [Zero β]

/-- A function vanishing at infinity on a discrete space tends to zero along the cofinite
filter. -/
theorem tendsto_cofinite (f : C₀(I, β)) : Tendsto f cofinite (𝓝 0) := by
  simpa [cocompact_eq_cofinite] using zero_at_infty f

/-- A family on a discrete space tending to zero along the cofinite filter, as a continuous
function vanishing at infinity. -/
def mkOfDiscrete (f : I → β) (hf : Tendsto f cofinite (𝓝 0)) : C₀(I, β) where
  toFun := f
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by rwa [cocompact_eq_cofinite]

/-- `mkOfDiscrete f hf` has underlying family `f`. -/
@[simp]
theorem coe_mkOfDiscrete (f : I → β) (hf : Tendsto f cofinite (𝓝 0)) :
    ⇑(mkOfDiscrete f hf) = f := (rfl)

/-- `mkOfDiscrete` recovers every function vanishing at infinity on a discrete space. -/
@[simp]
theorem mkOfDiscrete_coe (f : C₀(I, β)) : mkOfDiscrete f f.tendsto_cofinite = f := (rfl)

/-- Replacing the coordinates outside a set `S` by zero preserves vanishing at infinity. -/
theorem tendsto_indicator_cofinite (S : Set I) (f : C₀(I, β)) :
    Tendsto (S.indicator f) cofinite (𝓝 0) := by
  classical
  exact (f.tendsto_cofinite.if' tendsto_const_nhds (p := fun i ↦ i ∈ S)).congr
    fun i ↦ (Set.indicator_apply S f i).symm

variable [DecidableEq I]

/-- The coordinate vector `single i b` of `C₀(I, β)`: the family with value `b` at `i` and zero
elsewhere. -/
def single (i : I) (b : β) : C₀(I, β) :=
  mkOfDiscrete (Pi.single i b) <| tendsto_const_nhds.congr' <|
    (eventually_cofinite_ne i).mono fun _ hj ↦ by simp [hj]

/-- `single i b` has underlying family `Pi.single i b`. -/
@[simp]
theorem coe_single (i : I) (b : β) : ⇑(single i b) = Pi.single i b := (rfl)

/-- The coordinates of `single i b`. -/
theorem single_apply (i j : I) (b : β) : single i b j = if j = i then b else 0 :=
  Pi.single_apply i b j

/-- `single i b` takes the value `b` at `i`. -/
theorem single_eq_same (i : I) (b : β) : single i b i = b := by simp

/-- `single i b` vanishes away from `i`. -/
theorem single_eq_of_ne {i j : I} (h : j ≠ i) (b : β) : single i b j = 0 := by simp [h]

/-- The coordinate vector with value zero is zero. -/
@[simp]
theorem single_zero (i : I) : single i (0 : β) = 0 := by ext; simp

/-- The coordinate vector at a fixed index is injective in its entry. -/
theorem single_injective (i : I) : Function.Injective (single i : β → C₀(I, β)) :=
  fun x y h ↦ by simpa using congr($h i)

/-- A coordinate vector vanishes exactly when its entry does. -/
@[simp]
theorem single_eq_zero_iff {i : I} {b : β} : single i b = 0 ↔ b = 0 :=
  (single_injective i).eq_iff' (single_zero i)

end Zero

open Set in
/-- A bounded family `f` of continuous linear maps that tends to zero pointwise along the
cofinite filter defines a bounded operator into `C₀(ι, F)`, sending `y` to the family of values
`f i y`. -/
theorem exists_continuousLinearMap_apply_eq {𝕜 E F ι : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    [TopologicalSpace ι] [DiscreteTopology ι] {f : ι → E →L[𝕜] F}
    (hf : BddAbove (range fun i ↦ ‖f i‖)) (hf₀ : ∀ y, Tendsto (fun i ↦ f i y) cofinite (𝓝 0)) :
    ∃ T : E →L[𝕜] C₀(ι, F), ∀ y i, T y i = f i y := by
  obtain ⟨C, hC⟩ := hf
  let L : E →ₗ[𝕜] C₀(ι, F) :=
    { toFun y := mkOfDiscrete (fun i ↦ f i y) (hf₀ y)
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  have hL (y : E) (i : ι) : L y i = f i y := by simp [L]
  refine ⟨L.mkContinuous (max C 0) fun y ↦ (norm_le (by positivity)).2 fun i ↦ ?_, hL⟩
  rw [hL]
  exact (f i).le_of_opNorm_le ((hC (mem_range_self i)).trans (le_max_left C 0)) y

/-! ### Prepending a coordinate to a null sequence -/

section Cons

variable [TopologicalSpace β] [Zero β]

/-- Prepend one entry to a sequence vanishing at infinity. -/
def cons (b : β) (f : C₀(ℕ, β)) : C₀(ℕ, β) :=
  mkOfDiscrete (Nat.rec b (fun n _ ↦ f n)) <| by
    rw [Nat.cofinite_eq_atTop]
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa using (cocompact_eq_atTop (α := ℕ) ▸ zero_at_infty f)

@[simp]
theorem cons_apply_zero (b : β) (f : C₀(ℕ, β)) : cons b f 0 = b := (rfl)

@[simp]
theorem cons_apply_succ (b : β) (f : C₀(ℕ, β)) (n : ℕ) : cons b f (n + 1) = f n := (rfl)

end Cons

variable [TopologicalSpace β] in
/-- Prepending entries commutes with addition. -/
theorem cons_add [AddZeroClass β] [ContinuousAdd β] (b c : β) (f g : C₀(ℕ, β)) :
    cons (b + c) (f + g) = cons b f + cons c g := by
  ext n
  cases n <;> simp

variable [TopologicalSpace β] [Zero β] in
/-- Prepending entries commutes with scalar multiplication. -/
theorem cons_smul {R : Type*} [SMulZeroClass R β] [ContinuousConstSMul R β]
    (r : R) (b : β) (f : C₀(ℕ, β)) : cons (r • b) (r • f) = r • cons b f := by
  ext n
  cases n <;> simp

/-- The norm of a sequence with a prepended entry is the maximum of the two norms. -/
@[simp]
theorem norm_cons [SeminormedAddCommGroup β] (b : β) (f : C₀(ℕ, β)) :
    ‖cons b f‖ = max ‖b‖ ‖f‖ := by
  apply le_antisymm
  · apply (norm_le (le_max_of_le_left (norm_nonneg b))).mpr
    intro n
    cases n with
    | zero => simp
    | succ n => simpa only [cons_apply_succ] using
        (norm_coe_le_norm f n).trans (le_max_right ‖b‖ _)
  · apply max_le
    · simpa using norm_coe_le_norm (cons b f) 0
    · exact (norm_le (norm_nonneg _)).mpr fun n ↦ by
        simpa using norm_coe_le_norm (cons b f) (n + 1)

section Algebra

variable [DecidableEq I] [TopologicalSpace β]

/-- `single i` is additive. -/
theorem single_add [AddZeroClass β] [ContinuousAdd β] (i : I) (b c : β) :
    single i (b + c) = single i b + single i c := by
  ext; simp [Pi.single_add]

/-- The coordinate vector of a negation is the negated coordinate vector. -/
theorem single_neg [AddGroup β] [IsTopologicalAddGroup β] (i : I) (b : β) :
    single i (-b) = -single i b := by
  ext; simp [Pi.single_neg]

/-- The coordinate vector of a difference is the difference of coordinate vectors. -/
theorem single_sub [AddGroup β] [IsTopologicalAddGroup β] (i : I) (b c : β) :
    single i (b - c) = single i b - single i c := by
  ext; simp [Pi.single_sub]

/-- `single i` commutes with scalar multiplication. -/
theorem single_smul {R : Type*} [Zero β] [SMulZeroClass R β] [ContinuousConstSMul R β] (i : I)
    (r : R) (b : β) : single i (r • b) = r • single i b := by
  ext j; by_cases h : j = i <;> simp [h]

/-- In `C₀(I, R)`, the coordinate vector `single i r` is `r` times the unit vector
`single i 1`. -/
theorem smul_single_one {R : Type*} [TopologicalSpace R] [MulZeroOneClass R]
    [ContinuousConstSMul R R] (i : I) (r : R) :
    r • single i (1 : R) = single i r := by
  rw [← single_smul, smul_eq_mul, mul_one]

/-- `single i` is multiplicative: `single i (b * c) = single i b * single i c`. -/
theorem single_mul [MulZeroClass β] [ContinuousMul β] (i : I) (b c : β) :
    single i (b * c) = single i b * single i c := by
  ext; simp [Pi.single_mul]

/-- Multiplying `f` on the left by the coordinate vector `single i b` keeps only the coordinate
`i`: `single i b * f = single i (b * f i)`. -/
theorem single_mul_left [MulZeroClass β] [ContinuousMul β] (i : I) (b : β) (f : C₀(I, β)) :
    single i (b * f i) = single i b * f := by
  ext; simp [Pi.single_mul_left]

/-- Multiplying `f` on the right by the coordinate vector `single i b` keeps only the coordinate
`i`: `f * single i b = single i (f i * b)`. -/
theorem single_mul_right [MulZeroClass β] [ContinuousMul β] (i : I) (b : β) (f : C₀(I, β)) :
    single i (f i * b) = f * single i b := by
  ext; simp [Pi.single_mul_right]

/-- A finite sum of coordinate vectors agrees with the given family on the summation set and
vanishes outside it. -/
theorem sum_single_apply [AddCommMonoid β] [ContinuousAdd β] (b : I → β) (s : Finset I) (j : I) :
    (∑ i ∈ s, single i (b i)) j = if j ∈ s then b j else 0 := by
  simp [Pi.single_apply]

end Algebra

/-- On an infinite discrete index, `C₀(I, β)` has no unit: no element is a two-sided
multiplicative identity. -/
theorem not_exists_identity [Infinite I] [TopologicalSpace β] [T2Space β] [MulZeroOneClass β]
    [Nontrivial β] [ContinuousMul β] :
    ¬∃ e : C₀(I, β), ∀ a : C₀(I, β), e * a = a ∧ a * e = a := by
  classical
  rintro ⟨e, he⟩
  have h1 (i : I) : e i = 1 := by
    simpa using congrArg (· i) (he (single i 1)).1
  exact one_ne_zero <|
    tendsto_nhds_unique (tendsto_const_nhds.congr fun i ↦ (h1 i).symm) e.tendsto_cofinite

section Single

variable [SeminormedAddCommGroup β]

/-- A coordinate vector has the norm of its nonzero entry. -/
@[simp]
theorem norm_single [DecidableEq I] (i : I) (b : β) : ‖single i b‖ = ‖b‖ := by
  refine le_antisymm ((norm_le (norm_nonneg b)).2 fun j ↦ ?_) ?_
  · by_cases h : j = i <;> simp [h]
  · simpa using norm_coe_le_norm (single i b) i

variable (R : Type*) [Semiring R] [Module R β] [ContinuousConstSMul R β] [DecidableEq I]

/-- The **coordinate vector** map `b ↦ single i b`, as a continuous linear map
`β →L[R] C₀(I, β)`. It is an isometry by `norm_single`. -/
noncomputable def singleCLM (i : I) : β →L[R] C₀(I, β) :=
  -- LinearMap.mkContinuous requires ring scalars, so attach continuity directly for semirings.
  let L : β →ₗ[R] C₀(I, β) :=
    { toFun := single i
      map_add' := single_add i
      map_smul' := single_smul i }
  { L with
    cont := AddMonoidHomClass.continuous_of_bound L 1 fun b ↦ by simp [L] }

variable {R}

@[simp]
theorem singleCLM_apply (i : I) (b : β) : singleCLM R i b = single i b :=
  (rfl)

end Single

section Indicator

/-! ### Coordinate projections -/

variable [SeminormedAddCommGroup β]

private theorem norm_mkOfDiscrete_indicator_le (S : Set I) (f : C₀(I, β)) :
    ‖mkOfDiscrete (S.indicator f) (tendsto_indicator_cofinite S f)‖ ≤ ‖f‖ := by
  refine (norm_le (norm_nonneg f)).2 fun i ↦ ?_
  rw [coe_mkOfDiscrete]
  exact norm_indicator_le_norm_self f i |>.trans (norm_coe_le_norm f i)

variable (R : Type*) [Semiring R] [Module R β] [ContinuousConstSMul R β]

/-- The **coordinate projection** onto a set `S` of indices: the continuous linear map sending
`f` to the family `S.indicator f`, which keeps the coordinates in `S` and replaces the others by
zero. It has norm at most one (`norm_indicatorCLM_apply_le`), and for finite `S` it is the
partial sum of the coordinate expansion over `S` (`indicatorCLM_finset_apply`). -/
noncomputable def indicatorCLM (S : Set I) : C₀(I, β) →L[R] C₀(I, β) :=
  -- LinearMap.mkContinuous requires ring scalars, so attach continuity directly for semirings.
  let L : C₀(I, β) →ₗ[R] C₀(I, β) :=
    { toFun f := mkOfDiscrete (S.indicator f) (tendsto_indicator_cofinite S f)
      map_add' f g := by ext i; by_cases hi : i ∈ S <;> simp [hi]
      map_smul' c f := by ext i; by_cases hi : i ∈ S <;> simp [hi] }
  { L with
    cont := AddMonoidHomClass.continuous_of_bound L 1 fun f ↦ by
      simpa only [L, LinearMap.coe_mk, AddHom.coe_mk, one_mul] using
        norm_mkOfDiscrete_indicator_le S f }

variable {R}

@[simp]
theorem coe_indicatorCLM (S : Set I) (f : C₀(I, β)) : ⇑(indicatorCLM R S f) = S.indicator f :=
  (rfl)

variable (R) in
/-- Coordinate projections converge to a family vanishing at infinity if every coordinate is
retained eventually. The sets need not be finite or increasing. -/
theorem tendsto_indicatorCLM {ι : Type*} {s : ι → Set I} {l : Filter ι}
    (hs : ∀ i, ∀ᶠ k in l, i ∈ s k) (f : C₀(I, β)) :
    Tendsto (fun k ↦ indicatorCLM R (s k) f) l (𝓝 f) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hfin : {i | ¬‖f i‖ < ε / 2}.Finite :=
    eventually_cofinite.1 (NormedAddGroup.tendsto_nhds_zero.1 f.tendsto_cofinite _ (half_pos hε))
  filter_upwards [hfin.eventually_all.2 (fun i _ ↦ hs i)] with k hk
  rw [dist_eq_norm]
  refine ((norm_le (half_pos hε).le).2 fun i ↦ ?_).trans_lt (half_lt_self hε)
  by_cases hi : i ∈ s k
  · simpa [coe_indicatorCLM, hi] using (half_pos hε).le
  · have hsmall : ‖f i‖ < ε / 2 := not_not.1 fun hbad ↦ hi (hk i hbad)
    simpa [coe_indicatorCLM, hi] using hsmall.le

/-- The coordinate projections have norm at most one. -/
theorem norm_indicatorCLM_apply_le (S : Set I) (f : C₀(I, β)) : ‖indicatorCLM R S f‖ ≤ ‖f‖ :=
  norm_mkOfDiscrete_indicator_le S f

@[simp]
theorem indicatorCLM_univ :
    (indicatorCLM R Set.univ : C₀(I, β) →L[R] C₀(I, β)) = ContinuousLinearMap.id R _ := by
  ext; simp

@[simp]
theorem indicatorCLM_empty : (indicatorCLM R ∅ : C₀(I, β) →L[R] C₀(I, β)) = 0 := by
  ext; simp

/-- The projections onto a set of indices and onto its complement add up to the identity. -/
theorem indicatorCLM_add_indicatorCLM_compl (S : Set I) :
    (indicatorCLM R S + indicatorCLM R Sᶜ : C₀(I, β) →L[R] C₀(I, β)) =
      ContinuousLinearMap.id R _ := by
  ext f i
  by_cases hi : i ∈ S <;> simp [hi]

variable (R) in
/-- Coordinate projections tend to zero if every coordinate is eventually discarded. -/
theorem tendsto_indicatorCLM_zero {ι : Type*} {s : ι → Set I} {l : Filter ι}
    (hs : ∀ i, ∀ᶠ k in l, i ∉ s k) (f : C₀(I, β)) :
    Tendsto (fun k ↦ indicatorCLM R (s k) f) l (𝓝 0) := by
  have h := tendsto_indicatorCLM R (s := fun k ↦ (s k)ᶜ) (l := l) hs f
  have heq (k : ι) : f - indicatorCLM R (s k)ᶜ f = indicatorCLM R (s k) f :=
    (eq_sub_of_add_eq (DFunLike.congr_fun
      (indicatorCLM_add_indicatorCLM_compl (R := R) (s k)) f)).symm
  simpa only [heq, sub_self] using (tendsto_const_nhds (x := f)).sub h

/-- A coordinate projection fixes any family vanishing outside its index set. -/
theorem indicatorCLM_eq_self {S : Set I} {f : C₀(I, β)} (hf : ∀ i ∉ S, f i = 0) :
    indicatorCLM R S f = f := by
  ext i
  by_cases hi : i ∈ S <;> simp [hi, hf i]

/-- For a finite set `s`, the coordinate projection onto `s` is the partial sum of the coordinate
expansion over `s`. -/
theorem indicatorCLM_finset_apply [DecidableEq I] (s : Finset I) (f : C₀(I, β)) :
    indicatorCLM R (s : Set I) f = ∑ i ∈ s, single i (f i) := by
  ext j
  simp [Set.indicator_apply]

/-- The coordinate projection of `C₀(I, β)` onto a finite set of indices has finite rank when `β`
is a finitely generated module, for instance on `C₀(I, R)`: its range lies in the span of the
coordinate vectors at these indices with values in a finite generating set of `β`. -/
theorem isFiniteRank_indicatorCLM [Module.Finite R β] (s : Finset I) :
    ((indicatorCLM R (s : Set I) : C₀(I, β) →L[R] C₀(I, β)) :
      C₀(I, β) →ₗ[R] C₀(I, β)).IsFiniteRank := by
  classical
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := R) (M := β)
  refine LinearMap.isFiniteRank_iff_forall_mem.2
    ⟨Submodule.span R ((fun x : I × β ↦ single x.1 x.2) '' (s ×ˢ t : Finset (I × β))),
      Submodule.fg_span ((s ×ˢ t).finite_toSet.image _), fun f ↦ ?_⟩
  rw [ContinuousLinearMap.coe_coe, indicatorCLM_finset_apply]
  refine Submodule.sum_mem _ fun i hi ↦ ?_
  rw [← singleCLM_apply (R := R), ← ContinuousLinearMap.coe_coe]
  refine (Submodule.map_span_le _ (t : Set β) _).2 (fun b hb ↦ ?_)
    (Submodule.mem_map_of_mem (ht ▸ Submodule.mem_top))
  exact Submodule.subset_span ⟨(i, b), Finset.mem_product.2 ⟨hi, hb⟩, rfl⟩

end Indicator

section Normed

variable [SeminormedAddCommGroup β]

/-- A finite sum of coordinate vectors at distinct coordinates has the maximum of their norms as
its norm; the empty sum has norm zero. -/
theorem nnnorm_sum_single [DecidableEq I] (s : Finset I) (b : I → β) :
    ‖∑ i ∈ s, single i (b i)‖₊ = s.sup fun i ↦ ‖b i‖₊ := by
  refine le_antisymm ?_ (Finset.sup_le fun i hi ↦ ?_)
  · rw [← NNReal.coe_le_coe, coe_nnNorm, norm_le (NNReal.coe_nonneg _)]
    intro j
    rw [sum_single_apply]
    split_ifs with hj
    · exact NNReal.coe_le_coe.2 (Finset.le_sup (f := fun i ↦ ‖b i‖₊) hj)
    · simp
  · rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
    simpa [sum_single_apply, hi] using norm_coe_le_norm (∑ i ∈ s, single i (b i)) i

/-- Signed sums of distinct coordinate vectors of `C₀(I, R)` have norm at most one. -/
theorem norm_sum_units_smul_single_le_one {R : Type*} [SeminormedRing R] [NormOneClass R]
    [DecidableEq I] (s : Finset I) (ε : s → ℤˣ) :
    ‖∑ i : s, ε i • (single (i : I) (1 : R) : C₀(I, R))‖ ≤ 1 := by
  obtain ⟨δ, rfl⟩ := Subtype.val_injective.surjective_comp_right ε
  simp_rw [Function.comp_apply, ← single_smul]
  rw [Finset.sum_coe_sort s (fun j ↦ single j (δ j • (1 : R))),
    ← coe_nnNorm, nnnorm_sum_single, NNReal.coe_le_one]
  exact Finset.sup_le fun j _ ↦ by simp only [nnNorm_units_zsmul, nnNorm_one, le_refl]

/-- A family vanishing outside a finite set `s` has `nnNorm` equal to the maximum over `s`. -/
theorem nnnorm_eq_sup_of_forall_eq_zero {s : Finset I} {f : C₀(I, β)}
    (hf : ∀ i ∉ s, f i = 0) :
    ‖f‖₊ = s.sup fun i ↦ ‖f i‖₊ := by
  classical
  have h : indicatorCLM ℕ (s : Set I) f = f :=
    indicatorCLM_eq_self fun i hi ↦ hf i (Finset.mem_coe.not.1 hi)
  conv_lhs => rw [← h, indicatorCLM_finset_apply, nnnorm_sum_single]

/-- A family vanishing outside a finite set `s` has norm equal to the maximum of its norms on `s`.
-/
theorem norm_eq_sup_of_forall_eq_zero {s : Finset I} {f : C₀(I, β)}
    (hf : ∀ i ∉ s, f i = 0) :
    ‖f‖ = ((s.sup fun i ↦ ‖f i‖₊ : NNReal) : ℝ) :=
  congrArg NNReal.toReal (nnnorm_eq_sup_of_forall_eq_zero hf)

/-- **The sup norm is attained**: on a nonempty discrete index, some coordinate of `f ∈ C₀(I, β)`
has norm `‖f‖`. This covers every nonzero `f`, whose index type is necessarily nonempty. -/
theorem exists_norm_coe_eq_norm [Nonempty I] (f : C₀(I, β)) : ∃ i, ‖f i‖ = ‖f‖ := by
  obtain ⟨i, hi⟩ := f.tendsto_cofinite.exists_forall_norm_le
  exact ⟨i, le_antisymm (norm_coe_le_norm f i) ((norm_le (norm_nonneg _)).2 hi)⟩

section

variable [DecidableEq I]

/-- **Coordinate expansion**: every `f ∈ C₀(I, β)` is the unconditional sum of its coordinate
vectors `single i (f i)`. -/
theorem hasSum_single (f : C₀(I, β)) : HasSum (fun i ↦ single i (f i)) f := by
  simpa only [HasSum, SummationFilter.unconditional_filter, indicatorCLM_finset_apply] using
    tendsto_indicatorCLM ℕ (s := fun s : Finset I ↦ (s : Set I))
      eventually_finset_mem_atTop f

/-- A family with Cauchy coordinate truncations along any cofinal sequence tends to zero.
The value space can be incomplete or merely seminormed. -/
theorem _root_.Filter.Tendsto.tendsto_zero_of_cauchySeq_sum_single
    {E : Type*} [SeminormedAddCommGroup E]
    {u : ℕ → E} {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    (h : CauchySeq (fun n ↦ ∑ i ∈ Finset.range (ns n), single i (u i))) :
    Tendsto u atTop (𝓝 0) := by
  apply NormedAddGroup.tendsto_nhds_zero.2
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 h ε hε
  filter_upwards [eventually_ge_atTop (ns N)] with j hj
  obtain ⟨k, hk, hjk⟩ := ((eventually_ge_atTop N).and
    (hns.eventually (eventually_gt_atTop j))).exists
  have heval : ((∑ i ∈ Finset.range (ns k), single i (u i)) -
      ∑ i ∈ Finset.range (ns N), single i (u i)) j = u j := by
    simp [hjk, not_lt_of_ge hj]
  have hb := norm_coe_le_norm ((∑ i ∈ Finset.range (ns k), single i (u i)) -
    ∑ i ∈ Finset.range (ns N), single i (u i)) j
  rw [heval] at hb
  exact hb.trans_lt (by simpa only [dist_eq_norm] using hN k hk N le_rfl)


/-- Every continuous linear map out of `C₀(I, β)` is given by the series of its coordinate maps
`φ ∘ singleCLM R i`. -/
theorem hasSum_comp_singleCLM {R M : Type*} [Semiring R] [Module R β] [ContinuousConstSMul R β]
    [AddCommMonoid M] [TopologicalSpace M] [Module R M]
    (φ : C₀(I, β) →L[R] M) (f : C₀(I, β)) :
    HasSum (fun i ↦ φ.comp (singleCLM R i) (f i)) (φ f) := by
  simpa using (hasSum_single f).mapL φ

/-- Continuous linear maps out of `C₀(I, β)` agreeing on all coordinate vectors are equal. -/
theorem continuousLinearMap_ext {R M : Type*} [Semiring R] [Module R β] [ContinuousConstSMul R β]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M] [T2Space M]
    {φ ψ : C₀(I, β) →L[R] M} (h : ∀ i b, φ (single i b) = ψ (single i b)) : φ = ψ := by
  ext f
  exact ((hasSum_single f).mapL φ).unique (by simpa only [h] using (hasSum_single f).mapL ψ)

end

/-- **Finite-support density**: the finitely supported families are dense in `C₀(I, β)`. -/
theorem dense_setOf_finite_support : Dense {f : C₀(I, β) | (Function.support f).Finite} := by
  classical
  exact fun f ↦ mem_closure_of_tendsto (hasSum_single f) <| Eventually.of_forall fun s ↦
    s.finite_toSet.subset fun j hj ↦ by
      by_contra h
      exact hj (by simp only [sum_single_apply]; simp [Finset.mem_coe.not.1 h])

end Normed

open scoped BoundedContinuousFunction

open Set in
/-- On a discrete source, the uniform closure of the finitely supported bounded continuous
functions is the image of the functions vanishing at infinity under `toBCF`. -/
theorem closure_setOf_hasFiniteSupport_eq_range_toBCF [PseudoMetricSpace β] [Zero β] :
    closure {g : I →ᵇ β | Function.HasFiniteSupport g} =
      range (toBCF : C₀(I, β) → I →ᵇ β) := by
  ext f
  rw [f.mem_closure_setOf_hasFiniteSupport_iff_tendsto_cofinite]
  refine ⟨fun hf ↦ ⟨mkOfDiscrete f hf, BoundedContinuousFunction.ext fun _ ↦ by
    simp only [toBCF_apply, coe_mkOfDiscrete]⟩, ?_⟩
  rintro ⟨g, rfl⟩
  exact g.tendsto_cofinite

/-- On an infinite index type, the coordinate vectors `single i b` with a fixed nonzero value `b`
do not tend to zero in norm along the cofinite filter. In particular the unit coordinate vectors
of `c₀` are not norm null. -/
theorem not_tendsto_single_cofinite [NormedAddCommGroup β] [DecidableEq I] [Infinite I] {b : β}
    (hb : b ≠ 0) : ¬ Tendsto (fun i : I ↦ single i b) cofinite (𝓝 0) := fun h ↦ by
  have h1 := h.norm
  simp only [norm_single, norm_zero] at h1
  exact hb (norm_eq_zero.1 (tendsto_const_nhds_iff.1 h1))

variable (R : Type*) [SeminormedCommRing R] in
/-- The coordinate functionals of `C₀(I, R)` tend to zero in the weak-star topology along the
cofinite filter. -/
theorem tendsto_toWeakDual_evalCLM_cofinite :
    Tendsto (fun i : I ↦ StrongDual.toWeakDual (evalCLM R i : StrongDual R C₀(I, R))) cofinite
      (𝓝 0) :=
  WeakDual.tendsto_iff_forall_eval_tendsto.2 fun f ↦ by
    have : Tendsto (fun i ↦ evalCLM R i f) cofinite (𝓝 0) := by simpa using f.tendsto_cofinite
    -- `topDualPairing R _ (StrongDual.toWeakDual g) f` is `g f` by definition of the pairing.
    exact this

/-- Over a nontrivially normed field and a nontrivial normed space, evaluation at a point of a
discrete index has operator norm `1`. -/
@[simp]
theorem opNorm_evalCLM {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [Nontrivial E] (i : I) :
    ‖(evalCLM 𝕜 i : C₀(I, E) →L[𝕜] E)‖ = 1 := by
  classical
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [evalCLM_apply, one_mul] using f.norm_coe_le_norm i) ?_
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  have hle := (evalCLM 𝕜 i : C₀(I, E) →L[𝕜] E).le_opNorm (single i e)
  rw [evalCLM_apply, single_eq_same, norm_single] at hle
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using hle) (norm_pos_iff.mpr he)

section Ring

variable {R : Type*} [SeminormedRing R] [DecidableEq I]

/-- **Coordinate expansion in the unit vectors**: every `f ∈ C₀(I, R)` is the unconditional sum
`∑ i, f i • single i 1`. -/
theorem hasSum_smul_single_one (f : C₀(I, R)) : HasSum (fun i ↦ f i • single i (1 : R)) f := by
  simpa only [smul_single_one] using hasSum_single f

/-- The unit vectors `single i 1` span a dense submodule of `C₀(I, R)`. -/
theorem dense_span_single_one :
    Dense (Submodule.span R (Set.range fun i : I ↦ single i (1 : R)) : Set C₀(I, R)) :=
  fun f ↦ mem_closure_of_tendsto (hasSum_smul_single_one f) <| Eventually.of_forall fun _ ↦
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- For a finite set `S` of indices, the span of the unit vectors `single i 1` with `i ∈ S`
consists of the elements of `C₀(I, R)` vanishing off `S`. -/
theorem mem_span_image_single_one_iff {S : Set I} (hS : S.Finite) {f : C₀(I, R)} :
    f ∈ Submodule.span R ((fun i ↦ single i (1 : R)) '' S) ↔ ∀ i ∉ S, f i = 0 := by
  refine ⟨fun hf i hi ↦ ?_, fun hf ↦ ?_⟩
  · induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      exact single_eq_of_ne (ne_of_mem_of_not_mem hj hi).symm 1
    | zero => rfl
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  · have hsum : f = ∑ i ∈ hS.toFinset, f i • single i (1 : R) := by
      ext j
      simp only [smul_single_one, sum_single_apply, Set.Finite.mem_toFinset]
      split_ifs with hj
      · rfl
      · exact hf j (by simpa using hj)
    rw [hsum]
    exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, hS.mem_toFinset.1 hi, rfl⟩)

/-- The unit vectors `single i 1` of `C₀(I, R)` are linearly independent. -/
theorem linearIndependent_single_one : LinearIndependent R fun i : I ↦ single i (1 : R) := by
  let f : C₀(I, R) →ₗ[R] I → R := {
    toFun := (⇑)
    map_add' := FunLike.coe_add
    map_smul' := FunLike.coe_smul }
  exact .of_comp f (by simpa [f, Function.comp_def] using Pi.linearIndependent_single_one I R)

/-- Over a ring with the strong rank condition, a finitely generated submodule of `C₀(I, R)`
contains only finitely many of the unit vectors `single i 1`. -/
theorem finite_setOf_single_one_mem [StrongRankCondition R] {Q : Submodule R C₀(I, R)}
    (hQ : Q.FG) : {i | single i (1 : R) ∈ Q}.Finite := by
  obtain ⟨s, rfl⟩ := hQ
  have := (linearIndependent_single_one.comp _ Subtype.val_injective).finite_of_le_span_finite _
    (s : Set C₀(I, R)) <| Set.range_subset_iff.2
      fun i : {i | single i (1 : R) ∈ Submodule.span R s} ↦ i.property
  exact Set.toFinite _

/-- Continuous linear maps out of `C₀(I, R)` agreeing on the unit vectors `single i 1` are
equal. -/
theorem continuousLinearMap_ext_single_one {M : Type*} [AddCommMonoid M] [Module R M]
    [TopologicalSpace M] [T2Space M] {φ ψ : C₀(I, R) →L[R] M}
    (h : ∀ i, φ (single i 1) = ψ (single i 1)) : φ = ψ :=
  continuousLinearMap_ext fun i r ↦ by rw [← smul_single_one, map_smul, map_smul, h]

end Ring

/-! ### Changes of index -/

section Comparison

variable {J R E F : Type*} [TopologicalSpace J] [DiscreteTopology J]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

section Semiring

variable [Semiring R] [Module R E] [ContinuousConstSMul R E] [Module R F]
  [ContinuousConstSMul R F]

/-- Reindexing sends coordinate vectors to coordinate vectors. -/
@[simp]
theorem congrLeft_single [DecidableEq I] [DecidableEq J] (e : I ≃ₜ J) (i : I) (b : E) :
    congrLeft R E e (single i b) = single (e i) b := by
  ext j
  simp [Pi.single_apply, e.symm_apply_eq]

/-- A bounded coefficient map sends coordinate vectors to coordinate vectors. -/
@[simp]
theorem compLeft_single [DecidableEq I] (u : E →L[R] F) (hu : ∃ C, ∀ x, ‖u x‖ ≤ C * ‖x‖)
    (i : I) (b : E) : compLeft u hu (single i b) = single i (u b) := by
  ext j
  by_cases h : j = i <;> simp [h]

variable (R E) in
/-- **Disjoint sums of index types.** Restriction to the two summands identifies
`C₀(I ⊕ J, E)` isometrically with the product `C₀(I, E) × C₀(J, E)`, which carries the max
norm. -/
def sumEquiv : C₀(I ⊕ J, E) ≃ₗᵢ[R] C₀(I, E) × C₀(J, E) where
  toFun f :=
    (mkOfDiscrete (f ∘ Sum.inl) (f.tendsto_cofinite.comp Sum.inl_injective.tendsto_cofinite),
      mkOfDiscrete (f ∘ Sum.inr) (f.tendsto_cofinite.comp Sum.inr_injective.tendsto_cofinite))
  invFun g := mkOfDiscrete (Sum.elim g.1 g.2) fun _ hs ↦
    Set.finite_preimage_inl_and_inr.1 ⟨g.1.tendsto_cofinite hs, g.2.tendsto_cofinite hs⟩
  left_inv f := by ext (_ | _) <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    have hl := f.tendsto_cofinite.comp Sum.inl_injective.tendsto_cofinite
    have hr := f.tendsto_cofinite.comp Sum.inr_injective.tendsto_cofinite
    rw [Prod.norm_def]
    refine le_antisymm (max_le ?_ ?_) ((norm_le (by positivity)).2 ?_)
    · exact (norm_le (norm_nonneg f)).2 fun i ↦ norm_coe_le_norm f (Sum.inl i)
    · exact (norm_le (norm_nonneg f)).2 fun j ↦ norm_coe_le_norm f (Sum.inr j)
    · rintro (i | j)
      · exact le_max_of_le_left (norm_coe_le_norm (mkOfDiscrete (f ∘ Sum.inl) hl) i)
      · exact le_max_of_le_right (norm_coe_le_norm (mkOfDiscrete (f ∘ Sum.inr) hr) j)

/-- The first component of `sumEquiv R E f` is the restriction of `f` to the left summand. -/
@[simp]
theorem coe_sumEquiv_fst (f : C₀(I ⊕ J, E)) : ⇑(sumEquiv R E f).1 = f ∘ Sum.inl := (rfl)

/-- The second component of `sumEquiv R E f` is the restriction of `f` to the right summand. -/
@[simp]
theorem coe_sumEquiv_snd (f : C₀(I ⊕ J, E)) : ⇑(sumEquiv R E f).2 = f ∘ Sum.inr := (rfl)

/-- The inverse of `sumEquiv` glues the two components. -/
@[simp]
theorem coe_sumEquiv_symm (g : C₀(I, E) × C₀(J, E)) :
    ⇑((sumEquiv R E).symm g) = Sum.elim g.1 g.2 := (rfl)

/-- A coordinate vector on the left summand has zero right component. -/
@[simp]
theorem sumEquiv_single_inl [DecidableEq I] [DecidableEq J] (i : I) (b : E) :
    sumEquiv R E (single (Sum.inl i : I ⊕ J) b) = (single i b, 0) := by
  ext j
  · simp [Pi.single_apply]
  · simp

/-- A coordinate vector on the right summand has zero left component. -/
@[simp]
theorem sumEquiv_single_inr [DecidableEq I] [DecidableEq J] (j : J) (b : E) :
    sumEquiv R E (single (Sum.inr j : I ⊕ J) b) = (0, single j b) := by
  ext i
  · simp
  · simp [Pi.single_apply]

/-- Splitting a disjoint sum commutes with the coordinatewise action of a bounded coefficient
map. -/
theorem sumEquiv_compLeft (u : E →L[R] F) (hu : ∃ C, ∀ x, ‖u x‖ ≤ C * ‖x‖)
    (f : C₀(I ⊕ J, E)) :
    sumEquiv R F (compLeft u hu f) = Prod.map (compLeft u hu) (compLeft u hu) (sumEquiv R E f) := by
  ext <;> simp

variable (R E) in
/-- **Finite blocks.** For a finite index type `I`, every family `I → E` vanishes at infinity,
and `C₀(I, E)` is isometric to the finite product `I → E` with its sup norm. -/
def equivFunOnFintype [Fintype I] : C₀(I, E) ≃ₗᵢ[R] (I → E) where
  toFun f := f
  invFun g := mkOfDiscrete g (by rw [cofinite_eq_bot]; exact tendsto_bot)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg f)).2 (norm_coe_le_norm f))
    ((norm_le (norm_nonneg _)).2 fun i ↦ norm_le_pi_norm (⇑f) i)

/-- `equivFunOnFintype R E f` is the underlying family of `f`. -/
@[simp]
theorem equivFunOnFintype_apply [Fintype I] (f : C₀(I, E)) : equivFunOnFintype R E f = ⇑f := (rfl)

/-- The inverse of `equivFunOnFintype` has underlying family `g`. -/
@[simp]
theorem coe_equivFunOnFintype_symm [Fintype I] (g : I → E) :
    ⇑((equivFunOnFintype R E).symm g) = g := (rfl)

/-- The identification of `C₀(I, E)` with `I → E` for finite `I` commutes with the coordinatewise
action of a bounded coefficient map. -/
theorem equivFunOnFintype_compLeft [Fintype I] (u : E →L[R] F)
    (hu : ∃ C, ∀ x, ‖u x‖ ≤ C * ‖x‖) (f : C₀(I, E)) :
    equivFunOnFintype R F (compLeft u hu f) = u ∘ equivFunOnFintype R E f := by
  ext; simp

/-- Every finite supremum-norm product embeds linearly isometrically into `C₀(I, E)`
on an infinite discrete index, by extending its coordinates by zero. -/
theorem nonempty_linearIsometry_pi [Infinite I] {α : Type*} [Fintype α] :
    Nonempty ((α → E) →ₗᵢ[R] C₀(I, E)) := by
  let : TopologicalSpace α := ⊥
  have : DiscreteTopology α := ⟨rfl⟩
  obtain ⟨f⟩ := nonempty_embedding_nat α
  let e := f.trans (Infinite.natEmbedding I)
  have he : IsOpenEmbedding e :=
    .of_continuous_injective_isOpenMap continuous_of_discreteTopology e.injective
      (fun _ _ ↦ isOpen_discrete _)
  exact ⟨(extendZeroₗᵢ R he).comp (equivFunOnFintype R E).symm.toLinearIsometry⟩

section Curry

/-- Currying a coordinate vector gives a coordinate vector of coordinate vectors. -/
@[simp]
theorem curryEquiv_single [DecidableEq I] [DecidableEq J] (i : I) (j : J) (b : E) :
    curryEquiv R E (single (i, j) b) = single i (single j b) := by
  ext i' j'
  by_cases hi : i' = i <;> by_cases hj : j' = j <;> simp [hi, hj]

end Curry

end Semiring

end Comparison

end ZeroAtInftyContinuousMap
