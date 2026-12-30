/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Statistics.Semiparametric.ScoreSpace
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.Kernel.Randomization

/-!
# The efficient score of partially linear regression

In the Gaussian partially linear regression model the observation is `(D, X, Y)` with
`Y = Dᵀβ + g(X) + ε`, where the error `ε ~ N(0, σ²)` is independent of the regressor `D` with
values in `ℝ^ι` and of the covariate `X`, and the function `g` is unknown. The score for `β` is
`D ε / σ²`, and the nuisance scores are functions `a(D, X)` (from the law of `(D, X)`), the
functions `k(X) ε / σ²` (from `g`) and `ε² - σ²` (from an unknown variance). The efficient score
for `β` is `V ε / σ²` with `V = D - E[D | X]`: not knowing `g` replaces `D` by its residual given
`X`. The efficient information matrix is `Q / σ²` with `Q = E[V Vᵀ]`, and for positive definite
`Q` the efficient influence function is `Q⁻¹ V ε`.

## Main results

* `TauCeti.efficientScore_partiallyLinear`: the efficient score, the efficient information matrix,
  its inverse and the efficient influence function.

## Implementation notes

The map `(D, X, Y) ↦ ((D, X), ε)` is measurable with measurable inverse, up to a choice of version
of `g`, and takes the law of the observation to a product measure. In these coordinates every score
is of the form `a(D, X) b(ε)`, so inner products of scores are products of two integrals. The
difference `E[D | X] ε / σ²` of the two scores is a nuisance score, and `V ε / σ²` is orthogonal to
the nuisance scores because `E[ε] = E[ε³] = 0` and `E[k(X) V] = 0`.

## References

* P. J. Bickel, C. A. J. Klaassen, Y. Ritov and J. A. Wellner, *Efficient and Adaptive
  Estimation for Semiparametric Models*, Johns Hopkins University Press, 1993, §4.3, Example 5,
  pp. 107–110.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §25.11.3,
  pp. 415–418.
-/

public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped RealInnerProductSpace NNReal

namespace TauCeti

section Coordinates

variable {Ω Z : Type*} [MeasurableSpace Ω] {𝓧 mZ : MeasurableSpace Z} {P : Measure Ω}
  {L : Measure Z} {v : ℝ≥0} {π : Ω ≃ᵐ Z × ℝ}

/-- In coordinates `π = (z, ε)` with `z` and `ε` independent, the inner product of two functions of
the form `a(z) b(ε)` is the product of the integrals over `z` and over `ε`. -/
private theorem inner_eq_integral_mul_integral [SFinite L]
    (hπ : MeasurePreserving π P (L.prod (gaussianReal 0 v))) {u w : Lp ℝ 2 P} {a a' : Z → ℝ}
    {b b' : ℝ → ℝ} (hu : u =ᵐ[P] fun o ↦ a (π o).1 * b (π o).2)
    (hw : w =ᵐ[P] fun o ↦ a' (π o).1 * b' (π o).2) :
    ⟪u, w⟫ = (∫ z, a z * a' z ∂L) * ∫ x, b x * b' x ∂gaussianReal 0 v := by
  rw [← integral_prod_mul, ← hπ.integral_comp', L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu, hw] with o h₁ h₂
  rw [h₁, h₂, Real.inner_apply]
  ring

/-- If `a(z) ε / v` is square integrable, with `z` and `ε ~ N(0, v)` independent and `v ≠ 0`, then
`a` is square integrable. -/
private theorem memLp_of_ae_eq_mul_div [SFinite L] (hv : v ≠ 0)
    (hπ : MeasurePreserving π P (L.prod (gaussianReal 0 v))) {u : Lp ℝ 2 P} {a : Z → ℝ}
    (hu : u =ᵐ[P] fun o ↦ a (π o).1 * ((π o).2 / v)) : MemLp a 2 L := by
  have h : MemLp (fun p : ℝ × Z ↦ a p.2 * (p.1 / v)) 2 ((gaussianReal 0 v).prod L) := by
    have h₁ : MemLp (fun p : Z × ℝ ↦ a p.1 * (p.2 / v)) 2 (L.prod (gaussianReal 0 v)) := by
      rw [← hπ.map_eq, π.measurableEmbedding.memLp_map_measure_iff]
      exact (memLp_congr_ae hu).1 (Lp.memLp u)
    exact h₁.comp_measurePreserving measurePreserving_swap
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  obtain ⟨x, hx, hx0⟩ := (h.ae_memLp_prod_right.and (ae_ne (gaussianReal 0 v) 0)).exists
  have hx' : x / (v : ℝ) ≠ 0 := div_ne_zero hx0 (NNReal.coe_ne_zero.2 hv)
  simpa only [mul_inv_cancel_right₀ hx'] using hx.mul_const (x / (v : ℝ))⁻¹

/-- The efficient score of `D(z) ε / v` in coordinates `(z, ε)`, where `z` and `ε ~ N(0, v)` are
independent: relative to nuisance scores of the forms `a(z)`, `k(z) ε / v` with `k` measurable for
the σ-algebra `𝓧`, and `ε² - v`, it is `(D - E[D | 𝓧]) ε / v`. -/
private theorem efficientScore_ae_eq [IsFiniteMeasure L]
    (hπ : MeasurePreserving π P (L.prod (gaussianReal 0 v)))
    (h𝓧 : 𝓧 ≤ mZ) {D m : Z → ℝ} (hm : v ≠ 0 → m =ᵐ[L] L[D | 𝓧]) {ℓ : Lp ℝ 2 P}
    (hℓ : ℓ =ᵐ[P] fun o ↦ D (π o).1 * ((π o).2 / v)) {N : Set (Lp ℝ 2 P)}
    (hN : ∀ u ∈ N, (∃ a : Z → ℝ, u =ᵐ[P] fun o ↦ a (π o).1) ∨
      (∃ k : Z → ℝ, (AEStronglyMeasurable k L → AEStronglyMeasurable[𝓧] k L) ∧
        u =ᵐ[P] fun o ↦ k (π o).1 * ((π o).2 / v)) ∨ u =ᵐ[P] fun o ↦ (π o).2 ^ 2 - v)
    (hNm : ∀ u : Lp ℝ 2 P, (u =ᵐ[P] fun o ↦ m (π o).1 * ((π o).2 / v)) → u ∈ tangentSpace P N) :
    efficientScore P N ℓ =ᵐ[P] fun o ↦ (D (π o).1 - m (π o).1) * ((π o).2 / v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · have hz : ℓ = 0 := Lp.eq_zero_iff_ae_eq_zero.2 (hℓ.trans (.of_forall fun o ↦ by simp))
    rw [hz, map_zero]
    exact (Lp.coeFn_zero ℝ 2 P).trans (.of_forall fun o ↦ by simp)
  replace hm := hm hv
  have hD : MemLp D 2 L := memLp_of_ae_eq_mul_div hv hπ hℓ
  have hm2 : MemLp m 2 L := (memLp_congr_ae hm).2 (hD.condExp one_le_two)
  -- The class `n` of `m(z) ε / v` lies in the nuisance tangent space.
  have hid : MemLp (fun x : ℝ ↦ x / v) 2 (gaussianReal 0 v) := by
    simpa only [div_eq_mul_inv, id_eq] using
      (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).mul_const (v : ℝ)⁻¹
  have hn : MemLp (fun o ↦ m (π o).1 * ((π o).2 / v)) 2 P :=
    (hm2.mul_prod hid).comp_measurePreserving hπ
  have hdiff : ℓ - hn.toLp =ᵐ[P] fun o ↦ (D (π o).1 - m (π o).1) * ((π o).2 / v) := by
    filter_upwards [Lp.coeFn_sub ℓ hn.toLp, hℓ, hn.coeFn_toLp] with o h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, h₂, h₃, sub_mul]
  have hz : ∫ x, x / (v : ℝ) ∂gaussianReal 0 v = 0 := by
    rw [integral_div, integral_id_gaussianReal, zero_div]
  -- It remains to see that `ℓ - n` is orthogonal to the nuisance scores.
  suffices h : efficientScore P N (ℓ - hn.toLp) = ℓ - hn.toLp by
    rw [← sub_add_cancel ℓ hn.toLp, efficientScore_add_of_mem_tangentSpace N _
      (hNm _ hn.coeFn_toLp), h]
    exact hdiff
  have key {u : Lp ℝ 2 P} {a : Z → ℝ} {b : ℝ → ℝ} (hu : u =ᵐ[P] fun o ↦ a (π o).1 * b (π o).2) :=
    inner_eq_integral_mul_integral hπ (a' := fun z ↦ D z - m z) (b' := fun x ↦ x / v) hu hdiff
  refine (efficientScore_eq_self_iff N _).2 fun u hu ↦ ?_
  rcases hN u hu with ⟨a, ha⟩ | ⟨k, hk, hku⟩ | hε
  · rw [key (b := fun _ ↦ 1) (by simpa only [mul_one] using ha)]
    simp only [one_mul, hz, mul_zero]
  · have hk2 := memLp_of_ae_eq_mul_div hv hπ hku
    have h0 : ∫ z, k z * (D z - m z) ∂L = 0 := by
      rw [← MeasureTheory.integral_mul_sub_condExp h𝓧 (hk hk2.aestronglyMeasurable)
        (hD.integrable one_le_two)]
      exact integral_congr_ae (hm.mono fun z hz ↦ by simp only [hz])
    rw [key (b := fun x ↦ x / v) hku, h0, zero_mul]
  · rw [key (a := fun _ ↦ 1) (b := fun x ↦ x ^ 2 - v) (by simpa only [one_mul] using hε),
      integral_eq_zero_of_odd (g := fun x : ℝ ↦ (x ^ 2 - v) * (x / v))
        (.of_forall fun x ↦ by ring), mul_zero]

/-- If the efficient scores are `Vⱼ(z) ε / v` in coordinates `(z, ε)`, where `z` and `ε ~ N(0, v)`
are independent, then the efficient information matrix is `E[Vᵢ Vⱼ] / v`. -/
private theorem efficientInformationMatrix_eq_of_ae_eq [SFinite L] {ι : Type*}
    (hπ : MeasurePreserving π P (L.prod (gaussianReal 0 v))) {ℓ : ι → Lp ℝ 2 P} {N : Set (Lp ℝ 2 P)}
    {V : ι → Z → ℝ}
    (hs : ∀ j, efficientScore P N (ℓ j) =ᵐ[P] fun o ↦ V j (π o).1 * ((π o).2 / v)) :
    efficientInformationMatrix P N ℓ =
      (v : ℝ)⁻¹ • Matrix.of fun i j ↦ ∫ o, V i (π o).1 * V j (π o).1 ∂P := by
  ext i j
  have hV : ∫ o, V i (π o).1 * V j (π o).1 ∂P = ∫ z, V i z * V j z ∂L := by
    have h := integral_prod_mul (μ := L) (ν := gaussianReal 0 v) (fun z ↦ V i z * V j z)
      fun _ ↦ (1 : ℝ)
    rw [← hπ.integral_comp'] at h
    simpa only [mul_one, integral_const, probReal_univ, smul_eq_mul] using h
  have hv : ∫ x, x / (v : ℝ) * (x / v) ∂gaussianReal 0 v = (v : ℝ)⁻¹ := by
    simp only [← sq, div_pow]
    rw [integral_div, Probability.integral_sq_gaussianReal, zero_pow two_ne_zero, add_zero, sq,
      div_self_mul_self']
  rw [efficientInformationMatrix_apply, inner_eq_integral_mul_integral hπ
    (b := fun x ↦ x / v) (b' := fun x ↦ x / v) (hs i) (hs j), hv, Matrix.smul_apply,
    Matrix.of_apply, hV, smul_eq_mul, mul_comm]

/-- In coordinates `(z, ε)` with `ε ~ N(0, v)`, the error `ε` vanishes almost surely if `v = 0`. -/
private theorem ae_snd_eq_zero (hπ : MeasurePreserving π P (L.prod (gaussianReal 0 v))) :
    ∀ᵐ o ∂P, (v : ℝ) = 0 → (π o).2 = 0 := by
  refine (quasiMeasurePreserving_snd.comp hπ.quasiMeasurePreserving).ae
    (p := fun x ↦ (v : ℝ) = 0 → x = 0) ?_
  rcases eq_or_ne v 0 with h0 | h0
  · simp [h0, gaussianReal_zero_var, ae_dirac_eq]
  · exact .of_forall fun x hx ↦ absurd (NNReal.coe_eq_zero.1 hx) h0

end Coordinates

/-- If `sⱼ = Vⱼ ε / c`, then `∑ₗ (c • M)ⱼₗ sₗ = (M V)ⱼ ε`, provided that `ε` vanishes
when `c` does. -/
private theorem sum_smul_ae_eq_mulVec_mul {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] {c : ℝ} (M : Matrix ι ι ℝ) {s : ι → Lp ℝ 2 P} {V : Ω → ι → ℝ} {ε : Ω → ℝ}
    (hs : ∀ j, s j =ᵐ[P] fun o ↦ V o j * ε o / c) (hε : ∀ᵐ o ∂P, c = 0 → ε o = 0) (j : ι) :
    (∑ l, (c • M) j l • s l : Lp ℝ 2 P) =ᵐ[P] fun o ↦ M.mulVec (V o) j * ε o := by
  filter_upwards [Lp.coeFn_finsetSum_smul Finset.univ ((c • M) j) s, ae_all_iff.2 hs, hε]
    with o h₁ h₂ h₃
  rw [h₁, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [h₂, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  rcases eq_or_ne c 0 with hc | hc
  · rw [h₃ hc, hc, mul_zero, mul_zero, div_zero, mul_zero]
  · field_simp

/-- If a function of the second coordinate is almost everywhere strongly measurable for a finite
measure `L` on `E × W`, with `E` standard Borel, then it is so for the second marginal of `L`. The
measure with exchanged coordinates is the image of a product measure under a map
`(x, u) ↦ (x, f x u)` with `f` jointly measurable, and for a product measure the claim is known. -/
private theorem aestronglyMeasurable_of_comp_snd {E W : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [MeasurableSpace W] {L : Measure (E × W)} [IsFiniteMeasure L]
    {k : W → ℝ} (hk : AEStronglyMeasurable (fun z ↦ k z.2) L) :
    AEStronglyMeasurable k L.snd := by
  cases isEmpty_or_nonempty E
  · simp [L.eq_zero_of_isEmpty]
  obtain ⟨f, hf, hL⟩ := Probability.exists_measurable_map_prod_volume_eq (L.map Prod.swap)
  have hf' : Measurable fun p : W × unitInterval ↦ f p.1 p.2 := hf
  have hL' : ((L.map Prod.swap).fst.prod volume).map (fun p ↦ (f p.1 p.2, p.1)) = L := by
    have h := congrArg (map Prod.swap) hL
    rwa [map_map measurable_swap (measurable_fst.prodMk hf'),
      map_map measurable_swap measurable_swap, Prod.swap_swap_eq, map_id] at h
  rw [← hL'] at hk
  rw [← fst_map_swap]
  exact (hk.comp_measurable (hf'.prodMk measurable_fst)).of_comp_fst (NeZero.ne _)

section Regression

variable {W : Type*} [MeasurableSpace W] {ι : Type*}

/-- The coordinates `((D, X), Y - f (D, X))` of an observation `(D, X, Y)`. -/
private def residualEquiv {f : EuclideanSpace ℝ ι × W → ℝ} (hf : Measurable f) :
    EuclideanSpace ℝ ι × W × ℝ ≃ᵐ (EuclideanSpace ℝ ι × W) × ℝ where
  toFun o := ((o.1, o.2.1), o.2.2 - f (o.1, o.2.1))
  invFun p := (p.1.1, p.1.2, f p.1 + p.2)
  left_inv o := by simp
  right_inv p := by simp
  measurable_toFun := by
    simp only [Equiv.coe_fn_mk]
    fun_prop
  measurable_invFun := by
    simp only [Equiv.coe_fn_symm_mk]
    fun_prop

private theorem residualEquiv_apply {f : EuclideanSpace ℝ ι × W → ℝ} (hf : Measurable f)
    (o : EuclideanSpace ℝ ι × W × ℝ) :
    residualEquiv hf o = ((o.1, o.2.1), o.2.2 - f (o.1, o.2.1)) :=
  rfl

private theorem residualEquiv_symm_apply {f : EuclideanSpace ℝ ι × W → ℝ} (hf : Measurable f)
    (p : (EuclideanSpace ℝ ι × W) × ℝ) :
    (residualEquiv hf).symm p = (p.1.1, p.1.2, f p.1 + p.2) :=
  rfl

variable [Fintype ι]

/-- The law of partially linear regression is a product in suitable coordinates. -/
private theorem exists_measurableEquiv {L : Measure (EuclideanSpace ℝ ι × W)}
    {β : EuclideanSpace ℝ ι} {g : W → ℝ} (hg : AEMeasurable (fun z ↦ g z.2) L) (v : ℝ≥0) :
    ∃ π : EuclideanSpace ℝ ι × W × ℝ ≃ᵐ (EuclideanSpace ℝ ι × W) × ℝ,
      MeasurePreserving π ((L.prod (gaussianReal 0 v)).map
        fun p ↦ (p.1.1, p.1.2, ⟪p.1.1, β⟫ + g p.1.2 + p.2)) (L.prod (gaussianReal 0 v)) ∧
      (∀ o, (π o).1 = (o.1, o.2.1)) ∧
      ∀ᵐ o ∂(L.prod (gaussianReal 0 v)).map
        (fun p ↦ (p.1.1, p.1.2, ⟪p.1.1, β⟫ + g p.1.2 + p.2)),
        (π o).2 = o.2.2 - ⟪o.1, β⟫ - g o.2.1 := by
  have hf : Measurable fun z : EuclideanSpace ℝ ι × W ↦ ⟪z.1, β⟫ + hg.mk _ z :=
    (by fun_prop : Measurable fun z : EuclideanSpace ℝ ι × W ↦ ⟪z.1, β⟫).add hg.measurable_mk
  have hmap : (L.prod (gaussianReal 0 v)).map
      (fun p ↦ (p.1.1, p.1.2, ⟪p.1.1, β⟫ + g p.1.2 + p.2)) =
        (L.prod (gaussianReal 0 v)).map (residualEquiv hf).symm := by
    refine map_congr ?_
    filter_upwards [quasiMeasurePreserving_fst.ae hg.ae_eq_mk] with p hp
    rw [residualEquiv_symm_apply, hp]
  rw [hmap]
  have hπ : MeasurePreserving (residualEquiv hf) _ _ :=
    ((residualEquiv hf).symm.measurable.measurePreserving (L.prod (gaussianReal 0 v))).symm
  refine ⟨residualEquiv hf, hπ, fun o ↦ by rw [residualEquiv_apply], ?_⟩
  filter_upwards [(quasiMeasurePreserving_fst.comp hπ.quasiMeasurePreserving).ae hg.ae_eq_mk]
    with o ho
  rw [Function.comp_apply, residualEquiv_apply] at ho
  rw [residualEquiv_apply, ← ho, sub_sub]

/-- The inverse of a multiple of an invertible matrix, also for the multiple `0`. -/
private theorem inv_inv_smul_of_posDef [DecidableEq ι] (c : ℝ) {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) :
    (c⁻¹ • Q)⁻¹ = c • Q⁻¹ := by
  rcases eq_or_ne c 0 with h0 | h0
  · simp [h0]
  · simpa [Units.smul_def] using Q.inv_smul' (Units.mk0 _ (inv_ne_zero h0))
      ((Matrix.isUnit_iff_isUnit_det Q).1 hQ.isUnit)

variable [DecidableEq ι] {L : Measure (EuclideanSpace ℝ ι × W)} [IsFiniteMeasure L]
  {β : EuclideanSpace ℝ ι} {g : W → ℝ} {σsq : ℝ≥0} {P : Measure (EuclideanSpace ℝ ι × W × ℝ)}
  {mD : W → EuclideanSpace ℝ ι} {ℓ : ι → Lp ℝ 2 P} {N : Set (Lp ℝ 2 P)}

/-- **The efficient score of partially linear regression.** Let `L` be the law of `(D, X)`, and let
`P` be the law of `(D, X, Y)` with `Y = Dᵀβ + g(X) + ε` and `ε ~ N(0, σ²)` independent of `(D, X)`.
Let `ℓⱼ = Dⱼ ε / σ²` be the scores for `β`, assumed to be in `L²(P)`. Let `N` be a set of nuisance
scores, each of the form `a(D, X)`, `k(X) ε / σ²` or `ε² - σ²`, whose tangent space contains all the
square-integrable `k(X) ε / σ²`. With `V = D - E[D | X]` and `Q = E[V Vᵀ]`:

* the efficient score is `V ε / σ²`;
* the efficient information matrix is `σ⁻² Q`;
* if `Q` is positive definite, the inverse of the efficient information matrix is `σ² Q⁻¹`, and the
  efficient influence function is `Q⁻¹ V ε`.

The functions `a` and `k` need not be measurable. In the degenerate case `σ² = 0` the scores and
their information matrix are `0`, by the convention `x / 0 = 0`. -/
theorem efficientScore_partiallyLinear (hg : AEMeasurable (fun z ↦ g z.2) L)
    (hP : P = (L.prod (gaussianReal 0 σsq)).map
      fun p ↦ (p.1.1, p.1.2, ⟪p.1.1, β⟫ + g p.1.2 + p.2))
    (hmD : (fun z ↦ mD z.2) =ᵐ[L] L[fun z ↦ z.1 | MeasurableSpace.comap Prod.snd inferInstance])
    (hℓ : ∀ j, ℓ j =ᵐ[P] fun o ↦ o.1 j * (o.2.2 - ⟪o.1, β⟫ - g o.2.1) / σsq)
    (hN : ∀ u ∈ N, (∃ a : EuclideanSpace ℝ ι × W → ℝ, u =ᵐ[P] fun o ↦ a (o.1, o.2.1)) ∨
      (∃ k : W → ℝ, u =ᵐ[P] fun o ↦ k o.2.1 * (o.2.2 - ⟪o.1, β⟫ - g o.2.1) / σsq) ∨
      u =ᵐ[P] fun o ↦ (o.2.2 - ⟪o.1, β⟫ - g o.2.1) ^ 2 - σsq)
    (hNk : ∀ u : Lp ℝ 2 P,
      (∃ k : W → ℝ, u =ᵐ[P] fun o ↦ k o.2.1 * (o.2.2 - ⟪o.1, β⟫ - g o.2.1) / σsq) →
        u ∈ tangentSpace P N) :
    let ε : EuclideanSpace ℝ ι × W × ℝ → ℝ := fun o ↦ o.2.2 - ⟪o.1, β⟫ - g o.2.1
    let V : EuclideanSpace ℝ ι × W × ℝ → EuclideanSpace ℝ ι := fun o ↦ o.1 - mD o.2.1
    let Q : Matrix ι ι ℝ := Matrix.of fun i j ↦ ∫ o, V o i * V o j ∂P
    (∀ j, efficientScore P N (ℓ j) =ᵐ[P] fun o ↦ V o j * ε o / σsq) ∧
      efficientInformationMatrix P N ℓ = (σsq : ℝ)⁻¹ • Q ∧
      (Q.PosDef → (efficientInformationMatrix P N ℓ)⁻¹ = (σsq : ℝ) • Q⁻¹ ∧
        ∀ j, (∑ l, (efficientInformationMatrix P N ℓ)⁻¹ j l • efficientScore P N (ℓ l) : Lp ℝ 2 P)
          =ᵐ[P] fun o ↦ Q⁻¹.mulVec (fun i ↦ V o i) j * ε o) := by
  intro ε V Q
  obtain ⟨π, hπ, hπ₁, hπ₂⟩ := exists_measurableEquiv (β := β) hg σsq
  rw [← hP] at hπ hπ₂
  have hscore (j : ι) : efficientScore P N (ℓ j) =ᵐ[P] fun o ↦ V o j * ε o / σsq := by
    have hℓ' (i : ι) : ℓ i =ᵐ[P] fun o ↦ (π o).1.1 i * ((π o).2 / σsq) := by
      filter_upwards [hℓ i, hπ₂] with o h₁ h₂
      rw [h₁, h₂, hπ₁, mul_div_assoc]
    have hm (h0 : σsq ≠ 0) : (fun z : EuclideanSpace ℝ ι × W ↦ mD z.2 j) =ᵐ[L]
        L[fun z ↦ z.1 j | MeasurableSpace.comap Prod.snd inferInstance] := by
      have hD : Integrable (fun z : EuclideanSpace ℝ ι × W ↦ z.1) L := .of_eval_piLp fun i ↦
        (memLp_of_ae_eq_mul_div (a := fun z ↦ z.1 i) h0 hπ (hℓ' i)).integrable one_le_two
      filter_upwards [hmD, (EuclideanSpace.proj (𝕜 := ℝ) j).comp_condExp_comm hD] with z h₁ h₂
      simpa [h₁, Function.comp_def] using h₂
    refine (efficientScore_ae_eq hπ measurable_snd.comap_le hm (hℓ' j) (fun u hu ↦ ?_)
      fun u hu ↦ hNk u ⟨fun x ↦ mD x j, ?_⟩).trans ?_
    · rcases hN u hu with ⟨a, ha⟩ | ⟨k, hk⟩ | hε
      · exact .inl ⟨a, by simpa only [hπ₁] using ha⟩
      · refine .inr (.inl ⟨fun z ↦ k z.2, fun hkm ↦ ?_, ?_⟩)
        · exact (aestronglyMeasurable_of_comp_snd hkm).comp_ae_measurable'
            measurable_snd.aemeasurable
        · filter_upwards [hk, hπ₂] with o h₁ h₂
          rw [h₁, h₂, hπ₁, mul_div_assoc]
      · refine .inr (.inr ?_)
        filter_upwards [hε, hπ₂] with o h₁ h₂
        rw [h₁, h₂]
    · filter_upwards [hu, hπ₂] with o h₁ h₂
      rw [h₁, h₂, hπ₁, mul_div_assoc]
    · filter_upwards [hπ₂] with o h₂
      rw [h₂, hπ₁, mul_div_assoc, PiLp.sub_apply]
  have hQ : efficientInformationMatrix P N ℓ = (σsq : ℝ)⁻¹ • Q := by
    rw [efficientInformationMatrix_eq_of_ae_eq hπ (V := fun j z ↦ z.1 j - mD z.2 j) fun j ↦ ?_]
    · simp only [Q, V, hπ₁, PiLp.sub_apply]
    · filter_upwards [hscore j, hπ₂] with o h₁ h₂
      rw [h₁, h₂, hπ₁, mul_div_assoc, PiLp.sub_apply]
  have hε : ∀ᵐ o ∂P, (σsq : ℝ) = 0 → ε o = 0 := by
    filter_upwards [hπ₂, ae_snd_eq_zero hπ] with o h₁ h₂ h0
    rw [← h₂ h0, h₁]
  refine ⟨hscore, hQ, fun hQpos ↦ ?_⟩
  have hinv : (efficientInformationMatrix P N ℓ)⁻¹ = (σsq : ℝ) • Q⁻¹ := by
    rw [hQ, inv_inv_smul_of_posDef _ hQpos]
  exact ⟨hinv, hinv ▸ sum_smul_ae_eq_mulVec_mul Q⁻¹ hscore hε⟩

end Regression

end TauCeti
