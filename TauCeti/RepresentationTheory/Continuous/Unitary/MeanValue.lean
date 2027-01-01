/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Amenable.Complex
public import TauCeti.RepresentationTheory.Continuous.Invariants
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Invariant means of coefficients of unitary representations

Let `π` be a strongly continuous unitary representation of a topological group `G` on `V`. Its
coefficients `x ↦ ⟪π x v, w⟫` are bounded and uniformly continuous, so they form elements
`matrixCoeffComplexUCB v w` of `TauCeti.ComplexUCB G`, and a mean `M` on `G` can be evaluated at
them and at their products. Let `V` be a Hilbert space and `M` a left-invariant mean.

* The mean of a coefficient is given by the orthogonal projection `P` onto the invariant vectors,
  `M (x ↦ ⟪π x v, w⟫) = ⟪P v, w⟫`. This is a mean ergodic theorem for `M`.
* The mean of a product of two coefficients along the orbit of a vector `ξ` defines the *second
  moment operator* `T` of the orbit,

  ```text
  ⟪T v, w⟫ = M (x ↦ ⟪π x ξ, w⟫ * conj ⟪π x ξ, v⟫).
  ```

  It is the `M`-average of the rank-one operators `v ↦ ⟪π x ξ, v⟫ • π x ξ`. It is positive, it
  commutes with `π`, and its trace is at most `‖ξ‖²` by Bessel's inequality. So it is a compact
  self-adjoint intertwiner, and its eigenspaces for nonzero eigenvalues are finite-dimensional
  subrepresentations of `π`; see
  `ContRepresentation.exists_finiteDimensional_invariant_norm_sub_lt`.

## Main definitions

* `ContRepresentation.IsUnitary.matrixCoeffComplexUCB`: a coefficient as an element of
  `ComplexUCB G`.
* `ContRepresentation.IsUnitary.orbitSecondMoment`: the second moment operator of an orbit.

## Main results

* `ContRepresentation.IsUnitary.apply_matrixCoeffComplexUCB`: the mean of a coefficient.
* `ContRepresentation.IsUnitary.norm_inner_sq_le_apply_matrixCoeffComplexUCB`: the lower bound
  `|⟪e, v⟫|² ≤ M (x ↦ ⟪π x v, v⟫)` for an invariant unit vector `e`.
* `ContRepresentation.IsUnitary.isPositive_orbitSecondMoment`,
  `ContRepresentation.IsUnitary.commute_orbitSecondMoment`,
  `ContRepresentation.IsUnitary.isCompactOperator_orbitSecondMoment`: the second moment operator is
  a compact positive intertwiner.

## References

* B. Bekka, P. de la Harpe, A. Valette, *Kazhdan's Property (T)*, Appendix A.1 (invariant
  Hilbert–Schmidt operators and finite-dimensional subrepresentations) and Appendix G.1 (means).
-/

public section

noncomputable section

open InnerProductSpace
open scoped BoundedContinuousFunction ComplexOrder InnerProductSpace Topology

namespace ContRepresentation.IsUnitary

open TauCeti

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] {π : ContRepresentation ℂ G V}

/-- The matrix coefficient `x ↦ ⟪π x v, w⟫` of a strongly continuous unitary representation, as an
element of `ComplexUCB G`. This is the function `ContRepresentation.matrixCoeff`, which is defined
for representations that are continuous in operator norm. -/
def matrixCoeffComplexUCB (hπ : π.IsUnitary) (hc : ∀ v, Continuous fun g ↦ π g v) (v w : V) :
    ComplexUCB G :=
  ⟨.ofNormedAddCommGroup (fun x ↦ ⟪π x v, w⟫_ℂ) ((hc v).inner continuous_const) (‖v‖ * ‖w‖)
      fun x ↦ hπ.norm_inner_map_le x v w, by
    refine mem_complexUCB_iff.2 fun ε hε ↦ ?_
    have hlim : Filter.Tendsto (fun u ↦ ‖v‖ * ‖π u w - w‖) (𝓝 1) (𝓝 0) := by
      have h : Continuous fun u ↦ ‖v‖ * ‖π u w - w‖ := by
        have := hc w
        fun_prop
      simpa using h.tendsto 1
    filter_upwards [hlim.eventually_lt_const hε] with u hu x
    refine lt_of_le_of_lt ?_ hu
    have h : ⟪π (u * x) v, w⟫_ℂ - ⟪π x v, w⟫_ℂ = ⟪π x v, π u⁻¹ w - w⟫_ℂ := by
      rw [inner_sub_right, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        hπ.inner_map_left]
    rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup, h, ← hπ.norm_map_inv_sub,
      ← hπ.norm_map x v]
    exact norm_inner_le_norm _ _⟩

variable (hπ : π.IsUnitary) (hc : ∀ v, Continuous fun g ↦ π g v)

/-- The value of a coefficient. -/
@[simp]
theorem matrixCoeffComplexUCB_apply (v w : V) (x : G) :
    (hπ.matrixCoeffComplexUCB hc v w : G →ᵇ ℂ) x = ⟪π x v, w⟫_ℂ :=
  (rfl)

/-- Left translation of a coefficient moves its second vector. -/
theorem leftTranslation_matrixCoeffComplexUCB (g : G) (v w : V) :
    ComplexUCB.leftTranslation g (hπ.matrixCoeffComplexUCB hc v w) =
      hπ.matrixCoeffComplexUCB hc v (π g w) :=
  ComplexUCB.ext fun x ↦ by simp [hπ.inner_map_right]

/-- A coefficient is bounded by the product of the norms of its two vectors. -/
theorem norm_matrixCoeffComplexUCB_le (v w : V) : ‖hπ.matrixCoeffComplexUCB hc v w‖ ≤ ‖v‖ * ‖w‖ :=
  (ComplexUCB.norm_le (by positivity)).2 fun x ↦ by
    simpa using hπ.norm_inner_map_le x v w

section Mean

variable [CompleteSpace V] (M : ComplexMean G)

/-- **The mean of a coefficient.** A left-invariant mean `M` evaluates the coefficient
`x ↦ ⟪π x v, w⟫` to `⟪P v, w⟫`, where `P` is the orthogonal projection onto the invariant
vectors. -/
theorem apply_matrixCoeffComplexUCB {M : ComplexMean G} (hM : M.IsLeftInvariant) (v w : V) :
    M (hπ.matrixCoeffComplexUCB hc v w) = ⟪π.invariants.starProjection v, w⟫_ℂ := by
  -- The mean is a bounded linear functional of `w`.
  let ℓ : StrongDual ℂ V := LinearMap.mkContinuous
    { toFun w := M (hπ.matrixCoeffComplexUCB hc v w)
      map_add' w w' := by
        rw [← map_add]
        exact congrArg M (ComplexUCB.ext fun x ↦ by simp [inner_add_right])
      map_smul' c w := by
        rw [RingHom.id_apply, ← map_smul]
        exact congrArg M (ComplexUCB.ext fun x ↦ by simp [inner_smul_right]) }
    ‖v‖ fun w ↦ (M.norm_apply_le _).trans (hπ.norm_matrixCoeffComplexUCB_le hc v w)
  have hℓ (w) : ℓ w = M (hπ.matrixCoeffComplexUCB hc v w) := by simp [ℓ]
  set z := (toDual ℂ V).symm ℓ
  have hz (w) : ⟪z, w⟫_ℂ = M (hπ.matrixCoeffComplexUCB hc v w) := by
    rw [toDual_symm_apply, hℓ]
  have hzinv : z ∈ π.invariants := hπ.toDual_symm_mem_invariants ℓ fun g w ↦ by
    rw [hℓ, hℓ, ← hπ.leftTranslation_matrixCoeffComplexUCB, hM.apply_leftTranslation]
  rw [← hz, Submodule.eq_starProjection_of_mem_of_inner_eq_zero hzinv fun w hw ↦ ?_]
  have hconst : hπ.matrixCoeffComplexUCB hc v w = ⟪v, w⟫_ℂ • 1 := ComplexUCB.ext fun x ↦ by
    have := (π.mem_invariants w).1 hw x⁻¹
    simp [hπ.inner_map_left, this]
  rw [inner_sub_left, hz, hconst]
  simp

/-- An invariant unit vector `e` bounds the mean of a diagonal coefficient from below:
`|⟪e, v⟫|² ≤ M (x ↦ ⟪π x v, v⟫)`. -/
theorem norm_inner_sq_le_apply_matrixCoeffComplexUCB {M : ComplexMean G} (hM : M.IsLeftInvariant)
    {e : V} (he : e ∈ π.invariants) (he₁ : ‖e‖ = 1) (v : V) :
    ((‖⟪e, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) ≤ M (hπ.matrixCoeffComplexUCB hc v v) := by
  have h : ⟪e, v⟫_ℂ = ⟪e, π.invariants.starProjection v⟫_ℂ := by
    rw [← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 he]
  have hP : ⟪π.invariants.starProjection v, v⟫_ℂ =
      ((‖π.invariants.starProjection v‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, ← Complex.coe_algebraMap, ← inner_self_eq_norm_sq_to_K,
      ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)]
  rw [hπ.apply_matrixCoeffComplexUCB hc hM, hP, h]
  have := norm_inner_le_norm (𝕜 := ℂ) e (π.invariants.starProjection v)
  rw [he₁, one_mul] at this
  exact_mod_cast pow_le_pow_left₀ (norm_nonneg _) this 2

/-- The second moment operator of the orbit of `ξ` under a complex mean `M`: the bounded operator
`T` with `⟪T v, w⟫ = M (x ↦ ⟪π x ξ, w⟫ * conj ⟪π x ξ, v⟫)`. -/
def orbitSecondMoment (ξ : V) : V →L[ℂ] V :=
  continuousLinearMapOfBilin <| LinearMap.mkContinuous₂
    (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
      (fun v w ↦ M (hπ.matrixCoeffComplexUCB hc ξ w * star (hπ.matrixCoeffComplexUCB hc ξ v)))
      (fun v v' w ↦ by
        rw [← map_add]
        exact congrArg M (ComplexUCB.ext fun x ↦ by simp [inner_add_left, mul_add]))
      (fun c v w ↦ by
        rw [← map_smul]
        exact congrArg M (ComplexUCB.ext fun x ↦ by simp [inner_smul_left, mul_left_comm]))
      (fun v w w' ↦ by
        rw [← map_add]
        exact congrArg M (ComplexUCB.ext fun x ↦ by simp [inner_add_right, add_mul]))
      fun c v w ↦ by
        rw [← map_smul]
        exact congrArg M (ComplexUCB.ext fun x ↦ by simp [inner_smul_right, mul_assoc]))
    (‖ξ‖ ^ 2) fun v w ↦ by
      calc ‖M (hπ.matrixCoeffComplexUCB hc ξ w * star (hπ.matrixCoeffComplexUCB hc ξ v))‖
          ≤ ‖hπ.matrixCoeffComplexUCB hc ξ w * star (hπ.matrixCoeffComplexUCB hc ξ v)‖ :=
            M.norm_apply_le _
        _ ≤ ‖ξ‖ * ‖w‖ * (‖ξ‖ * ‖v‖) := by
          grw [norm_mul_le, norm_star, hπ.norm_matrixCoeffComplexUCB_le,
            hπ.norm_matrixCoeffComplexUCB_le]
        _ = ‖ξ‖ ^ 2 * ‖v‖ * ‖w‖ := by ring

/-- The defining property of the second moment operator. -/
@[simp]
theorem inner_orbitSecondMoment_left (ξ v w : V) :
    ⟪hπ.orbitSecondMoment hc M ξ v, w⟫_ℂ =
      M (hπ.matrixCoeffComplexUCB hc ξ w * star (hπ.matrixCoeffComplexUCB hc ξ v)) := by
  rw [orbitSecondMoment, continuousLinearMapOfBilin_apply]
  exact LinearMap.mkContinuous₂_apply _ _ v w

/-- The second moment operator is positive. -/
theorem isPositive_orbitSecondMoment (ξ : V) : (hπ.orbitSecondMoment hc M ξ).IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff_complex _).2 fun v ↦ ?_
  have h : 0 ≤ ⟪hπ.orbitSecondMoment hc M ξ v, v⟫_ℂ := by
    rw [hπ.inner_orbitSecondMoment_left]
    exact M.apply_nonneg fun x ↦ by simpa using mul_star_self_nonneg ⟪π x ξ, v⟫_ℂ
  exact ⟨RCLike.conj_eq_iff_re.1 (RCLike.conj_eq_iff_im.2 (RCLike.nonneg_iff.1 h).2),
    (RCLike.nonneg_iff.1 h).1⟩

/-- The second moment operator for a left-invariant mean commutes with the representation. -/
theorem commute_orbitSecondMoment {M : ComplexMean G} (hM : M.IsLeftInvariant) (ξ : V) (g : G) :
    Commute (hπ.orbitSecondMoment hc M ξ) (π g) := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℂ fun w ↦ ?_
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  rw [hπ.inner_map_left, hπ.inner_orbitSecondMoment_left, hπ.inner_orbitSecondMoment_left,
    ← hM.apply_leftTranslation g (hπ.matrixCoeffComplexUCB hc ξ (π g⁻¹ w) * _)]
  refine congrArg M (ComplexUCB.ext fun x ↦ ?_)
  have h₁ : ⟪π (g⁻¹ * x) ξ, π g⁻¹ w⟫_ℂ = ⟪π x ξ, w⟫_ℂ := by
    rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hπ.inner_map_map]
  have h₂ : ⟪π (g⁻¹ * x) ξ, v⟫_ℂ = ⟪π x ξ, π g v⟫_ℂ := by
    rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hπ.inner_map_left,
      inv_inv]
  simp only [ComplexUCB.leftTranslation_apply, Subalgebra.coe_mul,
    _root_.mul_apply, ComplexUCB.star_apply, matrixCoeffComplexUCB_apply, h₁, h₂]

/-- The second moment operator of the orbit of `ξ` has trace at most `‖ξ‖²`: its diagonal
coefficients along a finite part of an orthonormal family sum to at most `‖ξ‖²`. -/
theorem sum_re_inner_orbitSecondMoment_le (ξ : V) {ι : Type*} {e : ι → V}
    (he : Orthonormal ℂ e) (s : Finset ι) :
    ∑ i ∈ s, (⟪hπ.orbitSecondMoment hc M ξ (e i), e i⟫_ℂ).re ≤ ‖ξ‖ ^ 2 := by
  simp only [hπ.inner_orbitSecondMoment_left]
  rw [← Complex.re_sum, ← map_sum]
  refine (Complex.re_le_norm _).trans ((M.norm_apply_le _).trans ?_)
  refine (ComplexUCB.norm_le (by positivity)).2 fun x ↦ ?_
  have h : ((∑ i ∈ s, hπ.matrixCoeffComplexUCB hc ξ (e i) *
      star (hπ.matrixCoeffComplexUCB hc ξ (e i)) : ComplexUCB G) : G →ᵇ ℂ) x =
        ((∑ i ∈ s, ‖⟪e i, π x ξ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [AddSubmonoidClass.coe_finsetSum, FunLike.coe_sum,
      Finset.sum_apply, Subalgebra.coe_mul, _root_.mul_apply,
      ComplexUCB.star_apply, matrixCoeffComplexUCB_apply, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_sum, norm_inner_symm (π x ξ)]
  rw [h, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← hπ.norm_map x ξ]
  exact he.sum_inner_products_le (π x ξ)

/-- The second moment operator is compact. In fact it is a positive operator of finite trace, hence
Hilbert–Schmidt. -/
theorem isCompactOperator_orbitSecondMoment (ξ : V) :
    IsCompactOperator (hπ.orbitSecondMoment hc M ξ) := by
  set T := hπ.orbitSecondMoment hc M ξ
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ V
  refine ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top (b := b)
    (ne_top_of_le_ne_top ENNReal.coe_ne_top (?_ : _ ≤ ((Real.toNNReal (√‖T‖ * ‖ξ‖) : NNReal) :
      ENNReal) ^ 2))
  refine ContinuousLinearMap.hilbertSchmidtEnergy_le_sq_iff.2 fun t ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), mul_pow, Real.sq_sqrt (norm_nonneg _)]
  calc ∑ i ∈ t, ‖T (b i)‖ ^ 2 ≤ ∑ i ∈ t, ‖T‖ * (⟪T (b i), b i⟫_ℂ).re :=
        Finset.sum_le_sum fun i _ ↦ ContinuousLinearMap.norm_apply_sq_le_of_nonneg_of_le
          (ContinuousLinearMap.nonneg_iff_isPositive.2 (hπ.isPositive_orbitSecondMoment hc M ξ))
          le_rfl (b i)
    _ ≤ ‖T‖ * ‖ξ‖ ^ 2 := by
        rw [← Finset.mul_sum]
        gcongr
        exact hπ.sum_re_inner_orbitSecondMoment_le hc M ξ b.orthonormal t

end Mean

end ContRepresentation.IsUnitary
