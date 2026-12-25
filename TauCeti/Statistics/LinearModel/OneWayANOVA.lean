/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Statistics.LinearModel.OneWay
public import TauCeti.Statistics.LinearModel.VarianceRatio
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.InnerProductSpace.Projection.Basic

/-!
# One-way analysis of variance: subspace geometry and the `F`-test

In a one-way layout, a map `g : ι → G` assigns a group to each observation of a finite type `ι`,
with empty groups allowed. Let `k = (Finset.univ.image g).card` be the number of nonempty groups
and `n = Fintype.card ι` the number of observations.

The vectors in `EuclideanSpace 𝕜 ι` that are constant on each group form a subspace
`TauCeti.oneWaySubspace 𝕜 g` of dimension `k`. For `𝕜` an `RCLike` scalar field, the orthogonal
projection onto `oneWaySubspace 𝕜 g` replaces each observation by its group mean
`TauCeti.groupMean g y (g i)`, and the orthogonal projection onto the line of constant vectors
replaces each observation by the grand mean. Over `ℝ`, the within-group sum of squares
`TauCeti.withinSS g y` is the squared distance `‖y - P_L y‖²` to `L = oneWaySubspace ℝ g`, and
the between-group sum of squares `TauCeti.betweenSS g y` is
`‖P_L y - P_{L₀} y‖² = ‖P_{L₀ᗮ ⊓ L} y‖²`, where `L₀` is the line of constant vectors.

For Gaussian observations `Y i = m (g i) + σ * Z i` with `Z` standard Gaussian on
`EuclideanSpace ℝ ι` and `σ ≠ 0`:

* `betweenSS g Y` and `withinSS g Y` are independent (this holds for every `σ`, including `σ = 0`);
* `withinSS g Y / σ²` has the central chi-squared law with `n - k` degrees of freedom;
* `betweenSS g Y / σ²` has the noncentral chi-squared law with `k - 1` degrees of freedom and
  noncentrality `betweenSS g (m ∘ g) / σ²`;
* when `2 ≤ k` and `k < n`, the one-way `F`-statistic
  `(betweenSS g Y / (k - 1)) / (withinSS g Y / (n - k))` has the noncentral `F` law with degrees
  `k - 1` and `n - k` and noncentrality `betweenSS g (m ∘ g) / σ²`;
* the law of the one-way `F`-statistic is the central Fisher–Snedecor law with degrees `k - 1`
  and `n - k` if and only if `m` is constant on the nonempty groups (`∀ i j, m (g i) = m (g j)`).

The same noncentral and central `F` laws are also stated directly for independent real Gaussian
observations `Y i ~ N(m (g i), v)` with `v ≠ 0`.

## Main definitions

* `TauCeti.oneWaySubspace`: the subspace of vectors in `EuclideanSpace 𝕜 ι` constant on the fibres
  of `g : ι → G`.

## Main statements

* `TauCeti.finrank_oneWaySubspace`: `oneWaySubspace 𝕜 g` has dimension `(Finset.univ.image g).card`.
* `TauCeti.starProjection_oneWaySubspace`: orthogonal projection onto `oneWaySubspace 𝕜 g` sends
  each coordinate to its group mean.
* `TauCeti.withinSS_eq_norm_sub_starProjection_sq`,
  `TauCeti.betweenSS_eq_norm_starProjection_sub_sq`,
  `TauCeti.betweenSS_eq_norm_starProjection_inf_sq`: identification of `withinSS` and `betweenSS`
  with squared projection norms.
* `TauCeti.indepFun_betweenSS_withinSS_oneWay`,
  `TauCeti.hasLaw_chiSquared_withinSS_oneWay`,
  `TauCeti.hasLaw_noncentralChiSquared_betweenSS_oneWay`: independence and chi-squared laws of the
  one-way sums of squares.
* `TauCeti.hasLaw_noncentralF_oneWay`: the noncentral `F` law of the one-way ANOVA statistic.
* `TauCeti.hasLaw_fisherSnedecor_oneWay`, `TauCeti.hasLaw_fisherSnedecor_oneWay_iff`: the central
  Fisher–Snedecor null law and its exact characterization.
* `TauCeti.hasLaw_noncentralF_oneWay_of_iIndepFun`,
  `TauCeti.hasLaw_fisherSnedecor_oneWay_of_iIndepFun`: the one-way `F` laws for independent normal
  observations.

## References

* D. Chua, *Part IB Statistics*, notes on the Cambridge lectures of D. Spiegelhalter, Lent 2015,
  Section 3.8.3, pp. 53–54.
-/

public section

noncomputable section

open Finset MeasureTheory Module ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal

namespace TauCeti

/-! ### The subspace of group-constant vectors -/

section Subspace

variable {𝕜 ι G : Type*} [RCLike 𝕜]

/-- The subspace of vectors in `EuclideanSpace 𝕜 ι` that are constant on each group (each fibre)
of the assignment `g : ι → G`. -/
def oneWaySubspace (𝕜 : Type*) [RCLike 𝕜] {ι G : Type*} (g : ι → G) :
    Submodule 𝕜 (EuclideanSpace 𝕜 ι) where
  carrier := {x | ∀ i j, g i = g j → x i = x j}
  add_mem' hx hy i j hij := by simp [hx i j hij, hy i j hij]
  zero_mem' _ _ _ := rfl
  smul_mem' c _ hx i j hij := by simp [hx i j hij]

/-- A vector lies in `oneWaySubspace 𝕜 g` exactly when it is constant on each fibre of `g`. -/
@[simp]
theorem mem_oneWaySubspace {g : ι → G} {x : EuclideanSpace 𝕜 ι} :
    x ∈ oneWaySubspace 𝕜 g ↔ ∀ i j, g i = g j → x i = x j :=
  Iff.rfl

/-- Any function of the group label defines a vector in `oneWaySubspace 𝕜 g`. -/
theorem toLp_comp_mem_oneWaySubspace (𝕜 : Type*) [RCLike 𝕜] (g : ι → G) (m : G → 𝕜) :
    (WithLp.toLp 2 fun i ↦ m (g i) : EuclideanSpace 𝕜 ι) ∈ oneWaySubspace 𝕜 g :=
  fun _ _ h ↦ congrArg m h

/-- Refining a grouping enlarges the one-way subspace: if `g` is finer than `h`, then
`oneWaySubspace 𝕜 h ≤ oneWaySubspace 𝕜 g`. -/
theorem oneWaySubspace_le_of_eq_imp (𝕜 : Type*) [RCLike 𝕜] {H : Type*} {g : ι → G} {h : ι → H}
    (hgh : ∀ i j, g i = g j → h i = h j) :
    oneWaySubspace 𝕜 h ≤ oneWaySubspace 𝕜 g :=
  fun _ hx i j hij ↦ hx i j (hgh i j hij)

/-- The line of constant vectors is the one-way subspace of the trivial single-group layout. -/
theorem span_const_one_eq_oneWaySubspace (𝕜 : Type*) [RCLike 𝕜] (ι : Type*) :
    (𝕜 ∙ (WithLp.toLp 2 fun _ : ι ↦ (1 : 𝕜) : EuclideanSpace 𝕜 ι)) =
      oneWaySubspace 𝕜 (fun _ : ι ↦ ()) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_singleton_le_iff_mem]
    intro _ _ _
    rfl
  · intro x hx
    rw [Submodule.mem_span_singleton]
    rcases isEmpty_or_nonempty ι with hι | hι
    · refine ⟨0, ?_⟩
      ext i
      exact isEmptyElim i
    · obtain ⟨i₀⟩ := hι
      refine ⟨x i₀, ?_⟩
      ext i
      simpa using hx i₀ i rfl

/-- The line of constant vectors is contained in every one-way subspace. -/
theorem span_const_one_le_oneWaySubspace (𝕜 : Type*) [RCLike 𝕜] (g : ι → G) :
    (𝕜 ∙ (WithLp.toLp 2 fun _ : ι ↦ (1 : 𝕜) : EuclideanSpace 𝕜 ι)) ≤ oneWaySubspace 𝕜 g := by
  rw [span_const_one_eq_oneWaySubspace]
  exact oneWaySubspace_le_of_eq_imp 𝕜 fun _ _ _ ↦ rfl

/-- Linear isomorphism between functions on the nonempty groups and `oneWaySubspace 𝕜 g`. -/
private def oneWaySubspaceEquiv (𝕜 : Type*) [RCLike 𝕜] [Fintype ι] [DecidableEq G] (g : ι → G) :
    ((Finset.univ.image g) → 𝕜) ≃ₗ[𝕜] oneWaySubspace 𝕜 g where
  toFun c := ⟨WithLp.toLp 2 fun i ↦ c ⟨g i, mem_image_of_mem g (mem_univ i)⟩,
    fun _ _ h ↦ by simp [h]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x j := x.val (mem_image.mp j.property).choose
  left_inv c := by
    funext ⟨j, hj⟩
    have hchoose : g (mem_image.mp hj).choose = j := (mem_image.mp hj).choose_spec.right
    dsimp only
    congr 1
    exact Subtype.ext hchoose
  right_inv x := by
    refine Subtype.ext ?_
    ext i
    have hi : g i ∈ Finset.univ.image g := mem_image_of_mem g (mem_univ i)
    exact x.property _ i (mem_image.mp hi).choose_spec.right

/-- The dimension of `oneWaySubspace 𝕜 g` is the number of nonempty groups,
`(Finset.univ.image g).card`. Empty groups do not contribute. -/
theorem finrank_oneWaySubspace (𝕜 : Type*) [RCLike 𝕜] [Fintype ι] [DecidableEq G] (g : ι → G) :
    finrank 𝕜 (oneWaySubspace 𝕜 g) = (Finset.univ.image g).card := by
  rw [← (oneWaySubspaceEquiv 𝕜 g).finrank_eq, finrank_pi, Fintype.card_coe]

/-- On a nonempty observation type, the line of constant vectors has dimension `1`. -/
theorem finrank_span_const_one (𝕜 : Type*) [RCLike 𝕜] (ι : Type*) [Nonempty ι] :
    finrank 𝕜 (𝕜 ∙ (WithLp.toLp 2 fun _ : ι ↦ (1 : 𝕜) : EuclideanSpace 𝕜 ι)) = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine finrank_span_singleton fun h0 ↦ ?_
  have := congrArg (fun x : EuclideanSpace 𝕜 ι ↦ x i₀) h0
  simp at this

end Subspace

/-! ### Orthogonal projections and residual dimensions -/

section Projections

variable {𝕜 ι G : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq G]

/-- Over a fibre of `g`, the deviations from the group mean sum to zero. -/
private theorem sum_filter_sub_groupMean (g : ι → G) (y : ι → 𝕜) (j : G) :
    ∑ i with g i = j, (y i - groupMean g y j) = 0 := by
  rcases (univ.filter fun i ↦ g i = j).eq_empty_or_nonempty with hempty | hne
  · simp [hempty]
  · have hcard : (#{i | g i = j} : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (card_ne_zero.mpr hne)
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, groupMean_def, mul_div_cancel₀ _ hcard, sub_self]

/-- Subtracting the group means yields a vector orthogonal to `oneWaySubspace 𝕜 g`. -/
private theorem sub_groupMean_mem_orthogonal_oneWaySubspace (g : ι → G) (y : EuclideanSpace 𝕜 ι) :
    y - WithLp.toLp 2 (fun i ↦ groupMean g y.ofLp (g i)) ∈ (oneWaySubspace 𝕜 g)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  rw [PiLp.inner_apply]
  have hmap : ∀ i ∈ (univ : Finset ι), g i ∈ univ.image g :=
    fun i _ ↦ mem_image_of_mem g (mem_univ i)
  rw [← sum_fiberwise_of_maps_to hmap]
  refine sum_eq_zero fun j hj ↦ ?_
  obtain ⟨i₀, -, hi₀⟩ := mem_image.mp hj
  have hcongr : ∑ i with g i = j,
      ⟪u i, (y - WithLp.toLp 2 fun r ↦ groupMean g y.ofLp (g r)) i⟫_𝕜 =
      ∑ i with g i = j, ⟪u i₀, y i - groupMean g y.ofLp j⟫_𝕜 := by
    refine sum_congr rfl fun i hi ↦ ?_
    have hgi : g i = j := (mem_filter.mp hi).right
    rw [hu i i₀ (hgi.trans hi₀.symm)]
    simp [hgi]
  rw [hcongr, ← inner_sum, sum_filter_sub_groupMean, inner_zero_right]

/-- Orthogonal projection onto `oneWaySubspace 𝕜 g` replaces each observation by its group mean. -/
theorem starProjection_oneWaySubspace (g : ι → G) (y : EuclideanSpace 𝕜 ι) :
    (oneWaySubspace 𝕜 g).starProjection y = WithLp.toLp 2 fun i ↦ groupMean g y.ofLp (g i) :=
  Submodule.eq_starProjection_of_mem_orthogonal
    (toLp_comp_mem_oneWaySubspace 𝕜 g (groupMean g y.ofLp))
    (sub_groupMean_mem_orthogonal_oneWaySubspace g y)

/-- Coordinate form of `TauCeti.starProjection_oneWaySubspace`. -/
theorem starProjection_oneWaySubspace_apply (g : ι → G) (y : EuclideanSpace 𝕜 ι) (i : ι) :
    (oneWaySubspace 𝕜 g).starProjection y i = groupMean g y.ofLp (g i) := by
  rw [starProjection_oneWaySubspace]

/-- Orthogonal projection onto the constant vectors replaces each coordinate by the grand mean. -/
theorem starProjection_span_const_one (y : EuclideanSpace 𝕜 ι) :
    (𝕜 ∙ (WithLp.toLp 2 fun _ : ι ↦ (1 : 𝕜) : EuclideanSpace 𝕜 ι)).starProjection y =
      WithLp.toLp 2 fun _ ↦ (∑ l, y l) / Fintype.card ι := by
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · rw [Submodule.mem_span_singleton]
    exact ⟨(∑ l, y l) / Fintype.card ι, by ext i; simp⟩
  · rw [span_const_one_eq_oneWaySubspace]
    simpa [groupMean_def] using
      sub_groupMean_mem_orthogonal_oneWaySubspace (fun _ : ι ↦ ()) y

/-- The orthogonal complement of `oneWaySubspace 𝕜 g` has dimension `n - k`, where `n = card ι`
and `k` is the number of nonempty groups. -/
theorem finrank_orthogonal_oneWaySubspace (g : ι → G) :
    finrank 𝕜 (oneWaySubspace 𝕜 g)ᗮ = Fintype.card ι - (Finset.univ.image g).card := by
  have h := (oneWaySubspace 𝕜 g).finrank_add_finrank_orthogonal
  rw [finrank_oneWaySubspace, finrank_euclideanSpace] at h
  omega

/-- The between-groups subspace `(𝕜 ∙ 1)ᗮ ⊓ oneWaySubspace 𝕜 g` has dimension `k - 1` (with
truncated subtraction giving `0` when `ι` is empty). -/
theorem finrank_orthogonal_span_const_one_inf_oneWaySubspace (g : ι → G) :
    finrank 𝕜 (((𝕜 ∙ (WithLp.toLp 2 fun _ : ι ↦ (1 : 𝕜) : EuclideanSpace 𝕜 ι))ᗮ ⊓
        oneWaySubspace 𝕜 g : Submodule 𝕜 (EuclideanSpace 𝕜 ι))) =
      (Finset.univ.image g).card - 1 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [finrank_zero_of_subsingleton]
  · rw [← finrank_oneWaySubspace 𝕜 g,
      ← Submodule.finrank_add_inf_finrank_orthogonal (span_const_one_le_oneWaySubspace 𝕜 g),
      finrank_span_const_one, add_tsub_cancel_left]

end Projections

/-! ### Identification of the sums of squares and group-constant means -/

section SumsOfSquares

variable {ι G K : Type*} [Fintype ι] [DecidableEq G]

/-- On any group whose cardinality is nonzero in `K`, the group mean of `m ∘ g` equals `m j`. -/
private theorem groupMean_comp_of_card_ne_zero [DivisionRing K] (g : ι → G) (m : G → K) {j : G}
    (hc : (#{r | g r = j} : K) ≠ 0) :
    groupMean g (fun r ↦ m (g r)) j = m j := by
  rw [groupMean_def, sum_congr rfl fun r hr ↦ by rw [(mem_filter.mp hr).right], sum_const,
    nsmul_eq_mul, div_eq_mul_inv, Nat.cast_comm, mul_assoc, mul_inv_cancel₀ hc, mul_one]

/-- For a vector constant on each group, the mean of every nonempty group is its common value. -/
theorem groupMean_comp [DivisionRing K] [CharZero K] (g : ι → G) (m : G → K) (i : ι) :
    groupMean g (fun r ↦ m (g r)) (g i) = m (g i) :=
  groupMean_comp_of_card_ne_zero g m <|
    Nat.cast_ne_zero.mpr (card_ne_zero.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, rfl⟩⟩)

/-- The within-group sum of squares of a group-constant vector is zero, over any division ring. -/
@[simp]
theorem withinSS_comp [DivisionRing K] (g : ι → G) (m : G → K) :
    withinSS g (fun i ↦ m (g i)) = 0 := by
  rw [withinSS_eq_sum_image]
  refine sum_eq_zero fun j _ ↦ ?_
  rw [sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).right], sum_const, nsmul_eq_mul]
  by_cases hc : (#{i | g i = j} : K) = 0
  · rw [hc, zero_mul]
  · rw [groupMean_comp_of_card_ne_zero g m hc, sub_self, zero_pow two_ne_zero, mul_zero]

/-- For a group-constant vector `i ↦ m (g i)`, `betweenSS` is the sum of squared deviations of
`m (g i)` from the observation-weighted grand mean `(∑ l, m (g l)) / card ι`, over any division
ring. -/
theorem betweenSS_comp [DivisionRing K] (g : ι → G) (m : G → K) :
    betweenSS g (fun i ↦ m (g i)) =
      ∑ i, (m (g i) - (∑ l, m (g l)) / Fintype.card ι) ^ 2 := by
  rw [betweenSS_eq_sum_image,
    sum_comp (fun j ↦ (m j - (∑ l, m (g l)) / Fintype.card ι) ^ 2) g]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [nsmul_eq_mul]
  by_cases hc : (#{i | g i = j} : K) = 0
  · rw [hc, zero_mul, zero_mul]
  · rw [groupMean_comp_of_card_ne_zero g m hc]

/-- The within-group sum of squares is nonnegative. -/
theorem withinSS_nonneg [DivisionRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (g : ι → G) (y : ι → K) :
    0 ≤ withinSS g y := by
  rw [withinSS_def]
  exact sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The between-group sum of squares is nonnegative. -/
theorem betweenSS_nonneg [DivisionRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (g : ι → G) (y : ι → K) :
    0 ≤ betweenSS g y := by
  rw [betweenSS_def]
  exact sum_nonneg fun _ _ ↦ sq_nonneg _

/-- For a group-constant vector `i ↦ m (g i)`, `betweenSS` vanishes if and only if `m` is constant
on all nonempty groups (`∀ i j, m (g i) = m (g j)`). -/
theorem betweenSS_comp_eq_zero_iff [DivisionRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (g : ι → G) (m : G → K) :
    betweenSS g (fun i ↦ m (g i)) = 0 ↔ ∀ i j, m (g i) = m (g j) := by
  rw [betweenSS_comp, sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h i j
    have hi : m (g i) = (∑ l, m (g l)) / Fintype.card ι :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (h i (mem_univ i)))
    have hj : m (g j) = (∑ l, m (g l)) / Fintype.card ι :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (h j (mem_univ j)))
    exact hi.trans hj.symm
  · intro h i _
    have : Nonempty ι := ⟨i⟩
    have hcard : (Fintype.card ι : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hmean : (∑ l, m (g l)) / Fintype.card ι = m (g i) := by
      rw [sum_congr rfl fun l _ ↦ h l i, sum_const, card_univ, nsmul_eq_mul, div_eq_mul_inv,
        Nat.cast_comm, mul_assoc, mul_inv_cancel₀ hcard, mul_one]
    rw [hmean, sub_self, zero_pow two_ne_zero]

/-- Over `ℝ`, the within-group sum of squares is the squared residual norm
`‖y - P_L y‖²` for the one-way subspace `L = oneWaySubspace ℝ g`. -/
theorem withinSS_eq_norm_sub_starProjection_sq (g : ι → G) (y : EuclideanSpace ℝ ι) :
    withinSS g y.ofLp = ‖y - (oneWaySubspace ℝ g).starProjection y‖ ^ 2 := by
  rw [withinSS_def, EuclideanSpace.real_norm_sq_eq, starProjection_oneWaySubspace g y]
  simp

/-- Over `ℝ`, the between-group sum of squares is `‖P_L y - P_{L₀} y‖²`, where `L` is the one-way
subspace and `L₀` is the line of constant vectors. -/
theorem betweenSS_eq_norm_starProjection_sub_sq (g : ι → G) (y : EuclideanSpace ℝ ι) :
    betweenSS g y.ofLp =
      ‖(oneWaySubspace ℝ g).starProjection y -
        (ℝ ∙ (WithLp.toLp 2 fun _ : ι ↦ (1 : ℝ) : EuclideanSpace ℝ ι)).starProjection y‖ ^ 2 := by
  rw [betweenSS_def, EuclideanSpace.real_norm_sq_eq, starProjection_oneWaySubspace g y,
    starProjection_span_const_one y]
  simp

/-- Over `ℝ`, the between-group sum of squares is the squared length of the projection onto
`L₀ᗮ ⊓ L`. -/
theorem betweenSS_eq_norm_starProjection_inf_sq (g : ι → G) (y : EuclideanSpace ℝ ι) :
    betweenSS g y.ofLp =
      ‖((ℝ ∙ (WithLp.toLp 2 fun _ : ι ↦ (1 : ℝ) : EuclideanSpace ℝ ι))ᗮ ⊓
        oneWaySubspace ℝ g).starProjection y‖ ^ 2 := by
  rw [betweenSS_eq_norm_starProjection_sub_sq,
    ← Submodule.starProjection_sub_starProjection_of_le (span_const_one_le_oneWaySubspace ℝ g)]
  rfl

/-- Over `ℝ`, the total sum of squares about the grand mean is the squared distance to the line
of constant vectors. -/
theorem sum_sq_sub_mean_eq_norm_sub_starProjection_sq (y : EuclideanSpace ℝ ι) :
    ∑ i, (y i - (∑ l, y l) / Fintype.card ι) ^ 2 =
      ‖y - (ℝ ∙ (WithLp.toLp 2 fun _ : ι ↦ (1 : ℝ) : EuclideanSpace ℝ ι)).starProjection y‖ ^
        2 := by
  rw [EuclideanSpace.real_norm_sq_eq, starProjection_span_const_one]
  simp

end SumsOfSquares

/-! ### Gaussian one-way analysis of variance -/

section GaussianOneWay

open TauCeti.Probability

variable {ι G Ω : Type*} [Fintype ι] [DecidableEq G] [MeasurableSpace Ω] {P : Measure Ω}

/-- The noncentrality parameter in `noncentralChiSquaredMeasure` / `noncentralFMeasure` equals
`Real.toNNReal (betweenSS g (m ∘ g) / σ ^ 2)`. -/
private theorem nnNorm_div_sq_eq_toNNReal_betweenSS_div_sq (g : ι → G) (m : G → ℝ) (σ : ℝ) :
    (‖((ℝ ∙ (WithLp.toLp 2 fun _ : ι ↦ (1 : ℝ) : EuclideanSpace ℝ ι))ᗮ ⊓
        oneWaySubspace ℝ g).starProjection (WithLp.toLp 2 fun i ↦ m (g i))‖₊ / ‖σ‖₊) ^ 2 =
      Real.toNNReal (betweenSS g (fun i ↦ m (g i)) / σ ^ 2) := by
  ext
  have hnonneg : 0 ≤ betweenSS g (fun i ↦ m (g i)) / σ ^ 2 :=
    div_nonneg (betweenSS_nonneg g _) (sq_nonneg σ)
  rw [Real.coe_toNNReal _ hnonneg]
  push_cast
  rw [div_pow, ← betweenSS_eq_norm_starProjection_inf_sq g (WithLp.toLp 2 fun i ↦ m (g i)),
    Real.norm_eq_abs, sq_abs]

/-- In a Gaussian one-way layout, `betweenSS` and `withinSS` are independent random variables.
This holds for every scale `σ` (including `σ = 0`) and every grouping (even degenerate ones). -/
theorem indepFun_betweenSS_withinSS_oneWay {Z : Ω → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (g : ι → G) (m : G → ℝ) (σ : ℝ) :
    IndepFun (fun ω ↦ betweenSS g (fun i ↦ m (g i) + σ * Z ω i))
      (fun ω ↦ withinSS g (fun i ↦ m (g i) + σ * Z ω i)) P := by
  set L₀ : Submodule ℝ (EuclideanSpace ℝ ι) := ℝ ∙ WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  set L : Submodule ℝ (EuclideanSpace ℝ ι) := oneWaySubspace ℝ g
  set K : Submodule ℝ (EuclideanSpace ℝ ι) := L₀ᗮ ⊓ L
  set μ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ m (g i)
  have hKM : K ⟂ Lᗮ := (Submodule.isOrtho_orthogonal_right L).mono_left inf_le_right
  have hind := (hZ.indepFun_orthogonalProjectionOnto_stdGaussian hKM).comp
    (φ := fun y : K ↦ ‖K.orthogonalProjectionOnto μ + σ • y‖ ^ 2)
    (ψ := fun y : Lᗮ ↦ ‖Lᗮ.orthogonalProjectionOnto μ + σ • y‖ ^ 2)
    (by fun_prop) (by fun_prop)
  refine hind.congr (.of_forall fun ω ↦ ?_) (.of_forall fun ω ↦ ?_)
  · simp only [Function.comp_apply, ← map_smul, ← map_add, ← Submodule.norm_coe,
      ← Submodule.starProjection_apply]
    exact (betweenSS_eq_norm_starProjection_inf_sq g (μ + σ • Z ω)).symm
  · simp only [Function.comp_apply, ← map_smul, ← map_add, ← Submodule.norm_coe,
      ← Submodule.starProjection_apply, Submodule.starProjection_orthogonal_val]
    exact (withinSS_eq_norm_sub_starProjection_sq g (μ + σ • Z ω)).symm

/-- In a Gaussian one-way layout with `σ ≠ 0`, `withinSS / σ²` has the central chi-squared law
with `n - k` degrees of freedom, where `n = card ι` and `k` is the number of nonempty groups. -/
theorem hasLaw_chiSquared_withinSS_oneWay {Z : Ω → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (g : ι → G) (m : G → ℝ) {σ : ℝ}
    (hσ : σ ≠ 0) :
    HasLaw (fun ω ↦ withinSS g (fun i ↦ m (g i) + σ * Z ω i) / σ ^ 2)
      (chiSquaredMeasure (Fintype.card ι - (Finset.univ.image g).card : ℝ)) P := by
  set L : Submodule ℝ (EuclideanSpace ℝ ι) := oneWaySubspace ℝ g
  set μ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ m (g i)
  have hle : (Finset.univ.image g).card ≤ Fintype.card ι := card_image_le
  have h := hZ.norm_sq_starProjection_add_smul_stdGaussian_div_sq Lᗮ μ hσ
  have hμ0 : Lᗮ.starProjection μ = 0 :=
    Lᗮ.starProjection_apply_eq_zero_iff.mpr (L.le_orthogonal_orthogonal
      (toLp_comp_mem_oneWaySubspace ℝ g m))
  rw [hμ0, nnNorm_zero, zero_div, zero_pow two_ne_zero,
    noncentralChiSquaredMeasure_zero_noncentrality, finrank_orthogonal_oneWaySubspace,
    Nat.cast_sub hle] at h
  refine h.congr (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Submodule.starProjection_orthogonal_val,
    ← withinSS_eq_norm_sub_starProjection_sq g (μ + σ • Z ω)]
  rfl

/-- In a Gaussian one-way layout with `σ ≠ 0`, `betweenSS / σ²` has the noncentral chi-squared law
with `k - 1` degrees of freedom (truncated at `0` if `ι` is empty) and noncentrality
`betweenSS g (m ∘ g) / σ²`. -/
theorem hasLaw_noncentralChiSquared_betweenSS_oneWay {Z : Ω → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (g : ι → G) (m : G → ℝ) {σ : ℝ}
    (hσ : σ ≠ 0) :
    HasLaw (fun ω ↦ betweenSS g (fun i ↦ m (g i) + σ * Z ω i) / σ ^ 2)
      (noncentralChiSquaredMeasure ((Finset.univ.image g).card - 1 : ℕ)
        (Real.toNNReal (betweenSS g (fun i ↦ m (g i)) / σ ^ 2))) P := by
  set L₀ : Submodule ℝ (EuclideanSpace ℝ ι) := ℝ ∙ WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  set K : Submodule ℝ (EuclideanSpace ℝ ι) := L₀ᗮ ⊓ oneWaySubspace ℝ g
  set μ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ m (g i)
  have h := hZ.norm_sq_starProjection_add_smul_stdGaussian_div_sq K μ hσ
  rw [finrank_orthogonal_span_const_one_inf_oneWaySubspace g,
    nnNorm_div_sq_eq_toNNReal_betweenSS_div_sq] at h
  refine h.congr (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [← betweenSS_eq_norm_starProjection_inf_sq g (μ + σ • Z ω)]
  rfl

/-- **One-way analysis of variance (`F`-test).** For observations `Y i = m (g i) + σ * Z i` with
`Z` standard Gaussian on `EuclideanSpace ℝ ι`, `σ ≠ 0`, at least two nonempty groups
(`2 ≤ k`), and more observations than nonempty groups (`k < n`), the ratio
`(betweenSS g Y / (k - 1)) / (withinSS g Y / (n - k))` has the noncentral `F` law with degrees
`k - 1` and `n - k` and noncentrality `betweenSS g (m ∘ g) / σ²`. Group sizes are arbitrary and
empty groups are allowed. -/
theorem hasLaw_noncentralF_oneWay {Z : Ω → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (g : ι → G) (m : G → ℝ) {σ : ℝ}
    (hσ : σ ≠ 0) (hk : 2 ≤ (Finset.univ.image g).card)
    (hn : (Finset.univ.image g).card < Fintype.card ι) :
    HasLaw
      (fun ω ↦
        betweenSS g (fun i ↦ m (g i) + σ * Z ω i) / ((Finset.univ.image g).card - 1 : ℝ) /
          (withinSS g (fun i ↦ m (g i) + σ * Z ω i) /
            (Fintype.card ι - (Finset.univ.image g).card : ℝ)))
      (noncentralFMeasure ((Finset.univ.image g).card - 1 : ℝ)
        (Fintype.card ι - (Finset.univ.image g).card : ℝ)
        (Real.toNNReal (betweenSS g (fun i ↦ m (g i)) / σ ^ 2))) P := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  set L₀ : Submodule ℝ (EuclideanSpace ℝ ι) := ℝ ∙ WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  set L : Submodule ℝ (EuclideanSpace ℝ ι) := oneWaySubspace ℝ g
  set μ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ m (g i)
  have hL₀L : L₀ ≤ L := span_const_one_le_oneWaySubspace ℝ g
  have hp₀ : finrank ℝ L₀ < finrank ℝ L := by
    rw [finrank_span_const_one, finrank_oneWaySubspace]; omega
  have hp : finrank ℝ L < finrank ℝ (EuclideanSpace ℝ ι) := by
    rw [finrank_oneWaySubspace, finrank_euclideanSpace]; exact hn
  have h := hZ.noncentralF_nested hL₀L hp₀ hp (toLp_comp_mem_oneWaySubspace ℝ g m) L.zero_mem hσ
  have hnc : (‖μ - 0 - L₀.starProjection (μ - 0)‖₊ / ‖σ‖₊) ^ 2 =
      Real.toNNReal (betweenSS g (fun i ↦ m (g i)) / σ ^ 2) := by
    have hproj : (L₀ᗮ ⊓ L).starProjection μ = μ - L₀.starProjection μ := by
      rw [← Submodule.starProjection_sub_starProjection_of_le hL₀L]
      simp only [sub_apply, sub_left_inj]
      exact L.starProjection_eq_self_iff.mpr (toLp_comp_mem_oneWaySubspace ℝ g m)
    rw [sub_zero, ← hproj]
    exact nnNorm_div_sq_eq_toNNReal_betweenSS_div_sq g m σ
  rw [finrank_span_const_one, finrank_oneWaySubspace, finrank_euclideanSpace, Nat.cast_one,
    hnc] at h
  refine h.congr (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [sub_zero, Submodule.norm_sub_starProjection_sq_of_le hL₀L, add_sub_cancel_left,
    ← betweenSS_eq_norm_starProjection_sub_sq g (μ + σ • Z ω),
    ← withinSS_eq_norm_sub_starProjection_sq g (μ + σ • Z ω)]
  rfl

/-- **One-way analysis of variance, null law.** Under the hypotheses of
`TauCeti.hasLaw_noncentralF_oneWay`, if the group means `m` are equal across all nonempty groups,
the one-way `F`-statistic has the central Fisher–Snedecor law with degrees `k - 1` and `n - k`. -/
theorem hasLaw_fisherSnedecor_oneWay {Z : Ω → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (g : ι → G) (m : G → ℝ) {σ : ℝ}
    (hσ : σ ≠ 0) (hk : 2 ≤ (Finset.univ.image g).card)
    (hn : (Finset.univ.image g).card < Fintype.card ι) (hm : ∀ i j, m (g i) = m (g j)) :
    HasLaw
      (fun ω ↦
        betweenSS g (fun i ↦ m (g i) + σ * Z ω i) / ((Finset.univ.image g).card - 1 : ℝ) /
          (withinSS g (fun i ↦ m (g i) + σ * Z ω i) /
            (Fintype.card ι - (Finset.univ.image g).card : ℝ)))
      (fisherSnedecorMeasure ((Finset.univ.image g).card - 1 : ℝ)
        (Fintype.card ι - (Finset.univ.image g).card : ℝ)) P := by
  have h0 : betweenSS g (fun i ↦ m (g i)) = 0 := (betweenSS_comp_eq_zero_iff g m).mpr hm
  simpa [h0, noncentralFMeasure_zero_noncentrality] using
    hasLaw_noncentralF_oneWay hZ g m hσ hk hn

/-- Evaluating `lintegral` of the beta-inverse map on a scaled central `F` component of the
noncentral `F` mixture recovers the beta mean `(m + 2 * j) / (m + 2 * j + n)`. -/
private theorem lintegral_fisherSnedecorMapInv_scaled {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (j : ℕ) :
    ∫⁻ x, ENNReal.ofReal (fisherSnedecorMapInv m n ((m + 2 * j) / m * x))
        ∂fisherSnedecorMeasure (m + 2 * j) n =
      ENNReal.ofReal ((m + 2 * j) / (m + 2 * j + n)) := by
  have hm' : 0 < m + 2 * j := by positivity
  rw [fisherSnedecorMeasure_eq_map hm' hn, lintegral_map (by fun_prop) (by fun_prop)]
  have hae : (fun u ↦ ENNReal.ofReal (fisherSnedecorMapInv m n
        ((m + 2 * j) / m * fisherSnedecorMap (m + 2 * j) n u))) =ᵐ[betaMeasure ((m + 2 * j) / 2)
        (n / 2)] fun u ↦ ENNReal.ofReal u := by
    filter_upwards [ae_mem_Ioo_betaMeasure ((m + 2 * j) / 2) (n / 2)] with u hu
    have hscale : (m + 2 * j) / m * fisherSnedecorMap (m + 2 * j) n u =
        fisherSnedecorMap m n u := by
      rw [fisherSnedecorMap_def, fisherSnedecorMap_def]
      field_simp [hm.ne', hm'.ne']
    rw [hscale, fisherSnedecorMapInv_map hm.ne' hn.ne' hu.right.ne]
  rw [lintegral_congr_ae hae]
  have hint : Integrable (fun u : ℝ ↦ u) (betaMeasure ((m + 2 * j) / 2) (n / 2)) := by
    simpa only [pow_one] using integrable_pow_betaMeasure (α := (m + 2 * j) / 2) (β := n / 2)
      (by positivity) (by positivity) 1
  have hnn : 0 ≤ᵐ[betaMeasure ((m + 2 * j) / 2) (n / 2)] fun u : ℝ ↦ u :=
    (ae_mem_Ioo_betaMeasure ((m + 2 * j) / 2) (n / 2)).mono fun _ hu ↦ hu.left.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    integral_id_betaMeasure (by positivity) (by positivity)]
  congr 1
  field_simp

/-- A weighted series over `ℕ` with weights summing to `1` strictly exceeds a finite lower bound
`c₀` whenever all terms are at least `c₀` and the index-`1` term has positive finite weight and
value strictly above `c₀`. -/
private theorem lt_tsum_mul_of_lt_at_one {w c : ℕ → ℝ≥0∞} {c₀ : ℝ≥0∞} (hc₀ : c₀ ≠ ∞)
    (hsum : ∑' j : ℕ, w j = 1) (hge : ∀ j, c₀ ≤ c j) (hlt : c₀ < c 1)
    (hw1 : w 1 ≠ 0) (hw1_top : w 1 ≠ ∞) :
    c₀ < ∑' j : ℕ, w j * c j := by
  have htail : (∑' j : ℕ, if j = 1 then 0 else w j * c₀) ≠ ∞ := by
    refine ne_top_of_le_ne_top hc₀ ?_
    calc (∑' j : ℕ, if j = 1 then 0 else w j * c₀)
        ≤ ∑' j : ℕ, w j * c₀ := tsum_le_tsum fun j ↦ by split_ifs <;> simp
      _ = c₀ := by rw [ENNReal.tsum_mul_right, hsum, one_mul]
  calc c₀ = ∑' j : ℕ, w j * c₀ := by rw [ENNReal.tsum_mul_right, hsum, one_mul]
    _ = w 1 * c₀ + ∑' j : ℕ, if j = 1 then 0 else w j * c₀ := by
        convert tsum_eq_add_tsum_ite (f := fun j ↦ w j * c₀) 1
    _ < w 1 * c 1 + ∑' j : ℕ, if j = 1 then 0 else w j * c₀ := by
        refine ENNReal.add_lt_add_right htail ?_
        simpa only [mul_comm (w 1)] using ENNReal.mul_lt_mul_left hw1 hw1_top hlt
    _ ≤ w 1 * c 1 + ∑' j : ℕ, if j = 1 then 0 else w j * c j := by
        refine add_le_add_right (tsum_le_tsum fun j ↦ ?_) _
        split_ifs
        · exact le_rfl
        · exact mul_le_mul_right (hge j) _
    _ = ∑' j : ℕ, w j * c j := by
        convert (tsum_eq_add_tsum_ite (f := fun j ↦ w j * c j) 1).symm

/-- The noncentral `F` law equals the central Fisher–Snedecor law with the same positive degrees
of freedom only at zero noncentrality. -/
private theorem eq_zero_of_noncentralFMeasure_eq_fisherSnedecorMeasure {m n : ℝ} {l : ℝ≥0}
    (hm : 0 < m) (hn : 0 < n) (heq : noncentralFMeasure m n l = fisherSnedecorMeasure m n) :
    l = 0 := by
  by_contra hl
  set f : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (fisherSnedecorMapInv m n x)
  have hlhs : ∫⁻ x, f x ∂noncentralFMeasure m n l =
      ∑' j : ℕ, poissonMeasure (l / 2) {j} * ENNReal.ofReal ((m + 2 * j) / (m + 2 * j + n)) := by
    rw [lintegral_noncentralFMeasure hm]
    exact tsum_congr fun j ↦ by rw [lintegral_fisherSnedecorMapInv_scaled hm hn j]
  have hrhs : ∫⁻ x, f x ∂fisherSnedecorMeasure m n = ENNReal.ofReal (m / (m + n)) := by
    simpa [f, div_self hm.ne'] using lintegral_fisherSnedecorMapInv_scaled hm hn 0
  have hsum : ∑' j : ℕ, poissonMeasure (l / 2) {j} = 1 := by
    rw [← measure_iUnion (fun i j hij ↦ Set.disjoint_singleton.mpr hij)
      (fun _ ↦ measurableSet_singleton _), Set.iUnion_of_singleton, measure_univ]
  have hge (j : ℕ) : ENNReal.ofReal (m / (m + n)) ≤
      ENNReal.ofReal ((m + 2 * j) / (m + 2 * j + n)) :=
    ENNReal.ofReal_le_ofReal <| (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)
  have hlt1 : ENNReal.ofReal (m / (m + n)) <
      ENNReal.ofReal ((m + 2 * ((1 : ℕ) : ℝ)) / (m + 2 * ((1 : ℕ) : ℝ) + n)) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr <|
      (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by push_cast; nlinarith)
  have hw1 : poissonMeasure (l / 2) {1} ≠ 0 :=
    (poissonMeasure_singleton_ne_zero_iff (l / 2) 1).mpr (Or.inl (div_ne_zero hl two_ne_zero))
  have hstrict := lt_tsum_mul_of_lt_at_one (ENNReal.ofReal_ne_top (r := m / (m + n)))
    hsum hge hlt1 hw1 (measure_ne_top _ _)
  have hlin : ∫⁻ x, f x ∂noncentralFMeasure m n l = ∫⁻ x, f x ∂fisherSnedecorMeasure m n := by
    rw [heq]
  rw [hlhs, hrhs] at hlin
  exact hstrict.ne' hlin

/-- **Exact null characterization of the one-way `F`-test.** Under the hypotheses of
`TauCeti.hasLaw_noncentralF_oneWay`, the one-way `F`-statistic has the central Fisher–Snedecor law
with degrees `k - 1` and `n - k` if and only if the group means `m` are equal on all nonempty
groups. -/
theorem hasLaw_fisherSnedecor_oneWay_iff {Z : Ω → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (g : ι → G) (m : G → ℝ) {σ : ℝ}
    (hσ : σ ≠ 0) (hk : 2 ≤ (Finset.univ.image g).card)
    (hn : (Finset.univ.image g).card < Fintype.card ι) :
    HasLaw
      (fun ω ↦
        betweenSS g (fun i ↦ m (g i) + σ * Z ω i) / ((Finset.univ.image g).card - 1 : ℝ) /
          (withinSS g (fun i ↦ m (g i) + σ * Z ω i) /
            (Fintype.card ι - (Finset.univ.image g).card : ℝ)))
      (fisherSnedecorMeasure ((Finset.univ.image g).card - 1 : ℝ)
        (Fintype.card ι - (Finset.univ.image g).card : ℝ)) P ↔
      ∀ i j, m (g i) = m (g j) := by
  refine ⟨fun hF ↦ ?_, hasLaw_fisherSnedecor_oneWay hZ g m hσ hk hn⟩
  have hnc := hasLaw_noncentralF_oneWay hZ g m hσ hk hn
  have hmeas := hnc.map_eq.symm.trans hF.map_eq
  have hm : (0 : ℝ) < (Finset.univ.image g).card - 1 := by
    have : (2 : ℝ) ≤ (Finset.univ.image g).card := by exact_mod_cast hk
    linarith
  have hd : (0 : ℝ) < Fintype.card ι - (Finset.univ.image g).card := by
    have : ((Finset.univ.image g).card : ℝ) < Fintype.card ι := by exact_mod_cast hn
    linarith
  have hl0 := eq_zero_of_noncentralFMeasure_eq_fisherSnedecorMeasure hm hd hmeas
  have hdiv0 : betweenSS g (fun i ↦ m (g i)) / σ ^ 2 = 0 := by
    have hcoe := congrArg NNReal.toReal hl0
    rw [Real.coe_toNNReal _ (div_nonneg (betweenSS_nonneg g _) (sq_nonneg σ))] at hcoe
    exact hcoe
  have hss0 : betweenSS g (fun i ↦ m (g i)) = 0 :=
    (div_eq_zero_iff.mp hdiv0).resolve_right (pow_ne_zero 2 hσ)
  exact (betweenSS_comp_eq_zero_iff g m).mp hss0

/-- Standardizing independent real Gaussian variables with common positive variance yields a
standard Gaussian vector on `EuclideanSpace ℝ ι`. -/
private theorem hasLaw_stdGaussian_of_iIndepFun_gaussianReal {Y : ι → Ω → ℝ} {μ : ι → ℝ}
    {v : ℝ≥0} (hv : v ≠ 0) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ i, HasLaw (Y i) (gaussianReal (μ i) v) P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ (Y i ω - μ i) / √(v : ℝ))
      (stdGaussian (EuclideanSpace ℝ ι)) P := by
  have hvpos : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.mpr hv
  have hstd (i : ι) : HasLaw (fun ω ↦ (Y i ω - μ i) / √(v : ℝ)) (gaussianReal 0 1) P := by
    have hmap : (gaussianReal (μ i) v).map (fun x : ℝ ↦ (x - μ i) / √(v : ℝ)) =
        gaussianReal 0 1 := by
      have hcomp : (fun x : ℝ ↦ (x - μ i) / √(v : ℝ)) =
          (fun y : ℝ ↦ (√(v : ℝ))⁻¹ * y) ∘ (fun x : ℝ ↦ x + (-μ i)) := by
        funext x
        simp [sub_eq_add_neg, div_eq_inv_mul]
      rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_add_const,
        add_neg_cancel, gaussianReal_map_const_mul, mul_zero]
      congr 1
      ext
      simp [Real.sq_sqrt hvpos.le, hvpos.ne']
    exact (HasLaw.mk (by fun_prop) hmap).fun_comp (hY_law i)
  have hind : iIndepFun (fun i ω ↦ (Y i ω - μ i) / √(v : ℝ)) P :=
    hY_indep.comp (fun i x ↦ (x - μ i) / √(v : ℝ)) (fun _ ↦ by fun_prop)
  exact (HasLaw.mk (by fun_prop) map_pi_eq_stdGaussian).fun_comp (hind.hasLaw_pi hstd)

/-- **One-way analysis of variance for independent normal observations.** If `Y i ~ N(m (g i), v)`
are independent with common variance `v ≠ 0`, `2 ≤ k`, and `k < n`, then the one-way `F`-statistic
has the noncentral `F` law with degrees `k - 1` and `n - k` and noncentrality
`betweenSS g (m ∘ g) / v`. -/
theorem hasLaw_noncentralF_oneWay_of_iIndepFun {Y : ι → Ω → ℝ} (g : ι → G) (m : G → ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ i, HasLaw (Y i) (gaussianReal (m (g i)) v) P)
    (hk : 2 ≤ (Finset.univ.image g).card) (hn : (Finset.univ.image g).card < Fintype.card ι) :
    HasLaw
      (fun ω ↦
        betweenSS g (fun i ↦ Y i ω) / ((Finset.univ.image g).card - 1 : ℝ) /
          (withinSS g (fun i ↦ Y i ω) / (Fintype.card ι - (Finset.univ.image g).card : ℝ)))
      (noncentralFMeasure ((Finset.univ.image g).card - 1 : ℝ)
        (Fintype.card ι - (Finset.univ.image g).card : ℝ)
        (Real.toNNReal (betweenSS g (fun i ↦ m (g i)) / (v : ℝ)))) P := by
  have hvpos : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.mpr hv
  have hσ : √(v : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hvpos).ne'
  have hZ := hasLaw_stdGaussian_of_iIndepFun_gaussianReal hv hY_indep hY_law
  have h := hasLaw_noncentralF_oneWay hZ g m hσ hk hn
  rw [Real.sq_sqrt hvpos.le] at h
  refine h.congr (.of_forall fun ω ↦ ?_)
  have hYeq : (fun i ↦ m (g i) + √(v : ℝ) * ((Y i ω - m (g i)) / √(v : ℝ))) =
      fun i ↦ Y i ω := by
    funext i
    rw [mul_div_cancel₀ _ hσ, add_sub_cancel]
  simp only [hYeq]

/-- **One-way analysis of variance for independent normal observations, null law.** Under the
hypotheses of `TauCeti.hasLaw_noncentralF_oneWay_of_iIndepFun`, if the group means `m` are equal
across all nonempty groups, the one-way `F`-statistic has the central Fisher–Snedecor law with
degrees `k - 1` and `n - k`. -/
theorem hasLaw_fisherSnedecor_oneWay_of_iIndepFun {Y : ι → Ω → ℝ} (g : ι → G) (m : G → ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ i, HasLaw (Y i) (gaussianReal (m (g i)) v) P)
    (hk : 2 ≤ (Finset.univ.image g).card) (hn : (Finset.univ.image g).card < Fintype.card ι)
    (hm : ∀ i j, m (g i) = m (g j)) :
    HasLaw
      (fun ω ↦
        betweenSS g (fun i ↦ Y i ω) / ((Finset.univ.image g).card - 1 : ℝ) /
          (withinSS g (fun i ↦ Y i ω) / (Fintype.card ι - (Finset.univ.image g).card : ℝ)))
      (fisherSnedecorMeasure ((Finset.univ.image g).card - 1 : ℝ)
        (Fintype.card ι - (Finset.univ.image g).card : ℝ)) P := by
  have h0 : betweenSS g (fun i ↦ m (g i)) = 0 := (betweenSS_comp_eq_zero_iff g m).mpr hm
  simpa [h0, noncentralFMeasure_zero_noncentrality] using
    hasLaw_noncentralF_oneWay_of_iIndepFun g m hv hY_indep hY_law hk hn

end GaussianOneWay

/-! ### Concrete checks and sharpness examples -/

section Sharpness

open TauCeti.Probability

/-- Groups `{1, 3}` and `{5}` inside a label type with a third, empty group: the one-way subspace
has dimension `2` (the number of nonempty groups, not `card (Fin 3) = 3`), and the `F`-statistic
is `(6 / 1) / (2 / 1) = 3`. -/
example :
    let g : Fin 3 → Fin 3 := ![0, 0, 1]
    let y : Fin 3 → ℝ := ![1, 3, 5]
    finrank ℝ (oneWaySubspace ℝ g) = 2 ∧
      betweenSS g y / ((Finset.univ.image g).card - 1 : ℝ) /
        (withinSS g y / (Fintype.card (Fin 3) - (Finset.univ.image g).card : ℝ)) = 3 := by
  intro g y
  have hcard : (Finset.univ.image g).card = 2 := by decide
  have hc0 : #{i : Fin 3 | g i = 0} = 2 := by decide
  have hc1 : #{i : Fin 3 | g i = 1} = 1 := by decide
  have hm0 : groupMean g y 0 = 2 := by
    rw [groupMean_def, hc0, sum_filter]
    norm_num [Fin.sum_univ_three, g, y]
  have hm1 : groupMean g y 1 = 5 := by
    rw [groupMean_def, hc1, sum_filter]
    norm_num [Fin.sum_univ_three, g, y]
  refine ⟨by rw [finrank_oneWaySubspace, hcard], ?_⟩
  rw [betweenSS_def, withinSS_def, hcard]
  norm_num [Fin.sum_univ_three, g, y, hm0, hm1]

/-- Unbalanced noncentrality uses the observation-weighted grand mean: for group sizes `3` and `1`
with means `0` and `4`, the observation-weighted mean is `1` and `betweenSS = 3 * 1 + 9 = 12`
(not `16`, which the unweighted mean `2` of group means would give). -/
example :
    let g : Fin 4 → Fin 2 := ![0, 0, 0, 1]
    let m : Fin 2 → ℝ := ![0, 4]
    betweenSS g (fun i ↦ m (g i)) = 12 := by
  intro g m
  rw [betweenSS_comp]
  norm_num [Fin.sum_univ_four, g, m]

/-- A constant zero random variable on a probability space cannot have a noncentral `F` law,
since every noncentral `F` measure is atomless. -/
private theorem not_hasLaw_const_zero_noncentralF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (m n : ℝ) (l : ℝ≥0) :
    ¬ HasLaw (fun _ : Ω ↦ (0 : ℝ)) (noncentralFMeasure m n l) P := by
  intro h
  have hmeas : noncentralFMeasure m n l {0} = 1 := by
    rw [← h.map_eq, Measure.map_const, measure_univ, one_smul, Measure.dirac_apply_of_mem rfl]
  rw [measure_singleton] at hmeas
  exact zero_ne_one hmeas

/-- No random variable on a probability space can have a noncentral `F` law with a nonpositive
degree of freedom, since the measure is then zero rather than a probability measure. -/
private theorem not_hasLaw_noncentralF_of_not_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {m n : ℝ} {l : ℝ≥0} (hmn : ¬ (0 < m ∧ 0 < n)) :
    ¬ HasLaw X (noncentralFMeasure m n l) P := by
  intro h
  have hprob : IsProbabilityMeasure (noncentralFMeasure m n l) :=
    h.map_eq ▸ (Measure.isProbabilityMeasure_map_iff h.aemeasurable).mpr inferInstance
  exact hmn (isProbabilityMeasure_noncentralFMeasure_iff.mp hprob)

/-- Sharpness of `hσ : σ ≠ 0` in `TauCeti.hasLaw_noncentralF_oneWay`: when `σ = 0`, the `F`-ratio
is identically `0` (a point mass at `0`), whereas the noncentral `F` law is atomless. -/
example :
    let g : Fin 3 → Fin 2 := ![0, 0, 1]
    let m : Fin 2 → ℝ := ![0, 0]
    ¬ HasLaw
        (fun ω : EuclideanSpace ℝ (Fin 3) ↦
          betweenSS g (fun i ↦ m (g i) + 0 * ω i) / ((Finset.univ.image g).card - 1 : ℝ) /
            (withinSS g (fun i ↦ m (g i) + 0 * ω i) /
              (Fintype.card (Fin 3) - (Finset.univ.image g).card : ℝ)))
        (noncentralFMeasure ((Finset.univ.image g).card - 1 : ℝ)
          (Fintype.card (Fin 3) - (Finset.univ.image g).card : ℝ)
          (Real.toNNReal (betweenSS g (fun i ↦ m (g i)) / 0 ^ 2)))
        (stdGaussian (EuclideanSpace ℝ (Fin 3))) := by
  intro g m h
  refine not_hasLaw_const_zero_noncentralF _ _ _ (h.congr (.of_forall fun ω ↦ ?_))
  simp [withinSS_comp]

/-- Sharpness of `hk : 2 ≤ (Finset.univ.image g).card` in `TauCeti.hasLaw_noncentralF_oneWay`:
with only one nonempty group (`k = 1`), the numerator degree is `0`, so the target noncentral `F`
measure is the zero measure rather than a probability measure. -/
example :
    let g : Fin 2 → Unit := fun _ ↦ ()
    let m : Unit → ℝ := fun _ ↦ 0
    ¬ HasLaw
        (fun ω : EuclideanSpace ℝ (Fin 2) ↦
          betweenSS g (fun i ↦ m (g i) + 1 * ω i) / ((Finset.univ.image g).card - 1 : ℝ) /
            (withinSS g (fun i ↦ m (g i) + 1 * ω i) /
              (Fintype.card (Fin 2) - (Finset.univ.image g).card : ℝ)))
        (noncentralFMeasure ((Finset.univ.image g).card - 1 : ℝ)
          (Fintype.card (Fin 2) - (Finset.univ.image g).card : ℝ)
          (Real.toNNReal (betweenSS g (fun i ↦ m (g i)) / 1 ^ 2)))
        (stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
  intro g m
  have hcard : (Finset.univ.image g).card = 1 := by decide
  exact not_hasLaw_noncentralF_of_not_pos (by rw [hcard]; norm_num)

/-- Sharpness of `hn : (Finset.univ.image g).card < Fintype.card ι` in
`TauCeti.hasLaw_noncentralF_oneWay`: when every group is a singleton (`k = n`), the denominator
degree is `0` and the target noncentral `F` measure is the zero measure. -/
example :
    let g : Fin 2 → Fin 2 := id
    let m : Fin 2 → ℝ := ![0, 0]
    ¬ HasLaw
        (fun ω : EuclideanSpace ℝ (Fin 2) ↦
          betweenSS g (fun i ↦ m (g i) + 1 * ω i) / ((Finset.univ.image g).card - 1 : ℝ) /
            (withinSS g (fun i ↦ m (g i) + 1 * ω i) /
              (Fintype.card (Fin 2) - (Finset.univ.image g).card : ℝ)))
        (noncentralFMeasure ((Finset.univ.image g).card - 1 : ℝ)
          (Fintype.card (Fin 2) - (Finset.univ.image g).card : ℝ)
          (Real.toNNReal (betweenSS g (fun i ↦ m (g i)) / 1 ^ 2)))
        (stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
  intro g m
  have hcard : (Finset.univ.image g).card = 2 := by decide
  exact not_hasLaw_noncentralF_of_not_pos (by rw [hcard]; norm_num)

/-- Sharpness of `hm : ∀ i j, m (g i) = m (g j)` in `TauCeti.hasLaw_fisherSnedecor_oneWay`: when
two nonempty groups have distinct means (`0` and `3`), the one-way `F`-statistic does not have the
central Fisher–Snedecor law. -/
example :
    let g : Fin 3 → Fin 2 := ![0, 0, 1]
    let m : Fin 2 → ℝ := ![0, 3]
    ¬ HasLaw
        (fun ω : EuclideanSpace ℝ (Fin 3) ↦
          betweenSS g (fun i ↦ m (g i) + 1 * ω i) / ((Finset.univ.image g).card - 1 : ℝ) /
            (withinSS g (fun i ↦ m (g i) + 1 * ω i) /
              (Fintype.card (Fin 3) - (Finset.univ.image g).card : ℝ)))
        (fisherSnedecorMeasure ((Finset.univ.image g).card - 1 : ℝ)
          (Fintype.card (Fin 3) - (Finset.univ.image g).card : ℝ))
        (stdGaussian (EuclideanSpace ℝ (Fin 3))) := by
  intro g m h
  have hZ : HasLaw (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (stdGaussian (EuclideanSpace ℝ (Fin 3))) (stdGaussian (EuclideanSpace ℝ (Fin 3))) :=
    ⟨by fun_prop, Measure.map_id⟩
  have hcard : (Finset.univ.image g).card = 2 := by decide
  have hconst := (hasLaw_fisherSnedecor_oneWay_iff hZ g m one_ne_zero
    (by rw [hcard]) (by rw [hcard]; norm_num)).mp h
  have h02 := hconst 0 2
  norm_num [g, m] at h02

/-- Sharpness of independence in `TauCeti.hasLaw_noncentralF_oneWay_of_iIndepFun`: identical
standard normal copies satisfy every marginal law and rank condition, yet their `F`-statistic is
identically `0` and cannot have an atomless noncentral `F` law. -/
example :
    let g : Fin 3 → Fin 2 := ![0, 0, 1]
    let m : Fin 2 → ℝ := ![0, 0]
    let Y : Fin 3 → ℝ → ℝ := fun _ x ↦ x
    (∀ i, HasLaw (Y i) (gaussianReal (m (g i)) 1) (gaussianReal 0 1)) ∧
      ¬ HasLaw
        (fun ω ↦
          betweenSS g (fun i ↦ Y i ω) / ((Finset.univ.image g).card - 1 : ℝ) /
            (withinSS g (fun i ↦ Y i ω) / (Fintype.card (Fin 3) - (Finset.univ.image g).card : ℝ)))
        (noncentralFMeasure ((Finset.univ.image g).card - 1 : ℝ)
          (Fintype.card (Fin 3) - (Finset.univ.image g).card : ℝ)
          (Real.toNNReal (betweenSS g (fun i ↦ m (g i)) / (1 : ℝ≥0))))
        (gaussianReal 0 1) := by
  intro g m Y
  refine ⟨fun i ↦ ?_, fun h ↦ not_hasLaw_const_zero_noncentralF _ _ _
    (h.congr (.of_forall fun ω ↦ ?_))⟩
  · have hm : m (g i) = 0 := by fin_cases i <;> rfl
    rw [hm]
    exact ⟨measurable_id.aemeasurable, Measure.map_id⟩
  · have hw : withinSS g (fun i ↦ Y i ω) = 0 := withinSS_comp g (fun _ ↦ ω)
    simp [hw]

end Sharpness

end TauCeti
