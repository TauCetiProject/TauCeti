/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projection
public import TauCeti.Statistics.LinearModel.Aitken
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.InnerProductSpace.LeastSquares.Weighted
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.InnerProductSpace.Positive.OrthogonalTranslate
import TauCeti.Analysis.InnerProductSpace.Projection.Approximation
import TauCeti.Analysis.InnerProductSpace.Projection.LinearMap
import TauCeti.LinearAlgebra.Projection

/-!
# Generalized least squares and the Aitken oblique projection

For a centred square-integrable error vector `ε : Ω → F` with covariance operator
`S : F →ₗ[ℝ] F` and a mean `μ` in a subspace `L` of a real inner product space `F`, this file
develops the statistical properties of the Aitken oblique projection
`Q = L.projection (Submodule.map S Lᗮ) hcompl` onto `L` along `S (Lᗮ)` and of the generalized
least-squares (GLS) estimator `(X† S⁻¹ X)⁻¹ X† S⁻¹ Y` for a design `X : E →ₗ[ℝ] F`.

The underlying deterministic operator theory (complementarity of `L` and `S (Lᗮ)`, intertwining
`Q S = S Q†`, weighted Pythagoras, weighted quadratic minimization, and explicit design formulas)
is in `TauCeti.Analysis.InnerProductSpace.LeastSquares.Weighted` and
`TauCeti.Analysis.InnerProductSpace.Positive.Basic`.

## Main results

* **Subspace-level GLS (`Q` onto `L` along `S (Lᗮ)`).** Without assuming finite-dimensionality or
  completeness of `F`, `Q (μ + ε) - μ` is centred with covariance operator `Q ∘ₗ S`
  (`TauCeti.IsCenteredWithCovariance.projection_sub`), `⟪a, Q (μ + ε)⟫` is unbiased for `⟪a, μ⟫`
  (`TauCeti.IsCenteredWithCovariance.integral_inner_projection_add`), and `⟪a, Q (μ + ε)⟫` has
  variance at most that of every unbiased affine estimator `⟪b, μ + ε⟫ + t`
  (`TauCeti.IsCenteredWithCovariance.variance_inner_projection_le_of_forall_integral_add_const`).
  In finite dimension, every unbiased `⟪b, μ + ε⟫` satisfies the exact Aitken variance identity
  `Var ⟪b, Y⟫ = Var ⟪a, Q Y⟫ + ⟪b - Q† a, S (b - Q† a)⟫`
  (`TauCeti.IsCenteredWithCovariance.variance_inner_eq_variance_inner_projection_add`), attaining
  equality iff `b = Q† a` (and `t = 0` for affine estimators)
  (`TauCeti.IsCenteredWithCovariance.variance_inner_eq_variance_inner_projection_iff`,
  `TauCeti.IsCenteredWithCovariance.variance_inner_add_const_eq_variance_inner_projection_iff`).
* **Operator-level Aitken theorem.** Any `B : F →ₗ[ℝ] G` agreeing with `A` on `L` yields `B ε`
  with covariance `(A Q) S (A Q)† + (B - A Q) S (B - A Q)†`
  (`TauCeti.IsCenteredWithCovariance.comp_of_eqOn_projection`), attaining `(A Q) S (A Q)†` iff
  `B = A Q` (`TauCeti.IsCenteredWithCovariance.comp_iff_of_eqOn_projection`).
* **Design-level GLS.** Any linear left inverse `A` of `X` (`A ∘ₗ X = id`) is unbiased for `β`
  (`TauCeti.IsCenteredWithCovariance.integral_comp_add_of_comp_eq_id`). When `Sinv ∘ₗ S = id` and
  `T ∘ₗ X† ∘ₗ Sinv ∘ₗ X = id`, `(T ∘ₗ X† ∘ₗ Sinv) (X β + ε) - β` is centred with covariance `T`
  (`TauCeti.IsCenteredWithCovariance.comp_adjoint_comp_sub_of_comp_eq_id`), specializing to the
  canonical `Ring.inverse` estimator `(X† S⁻¹ X)⁻¹ X† S⁻¹ Y`
  (`TauCeti.IsCenteredWithCovariance.ringInverse_comp_adjoint_comp_ringInverse_sub`,
  `TauCeti.IsCenteredWithCovariance.integral_ringInverse_comp_adjoint_comp_ringInverse_add`).
  Every unbiased affine estimator of `⟪c, β⟫` satisfies the exact Aitken variance gap
  (`TauCeti.IsCenteredWithCovariance.variance_inner_add_const_eq_variance_inner_comp_adjoint_comp_add`),
  making `⟪c, (X† S⁻¹ X)⁻¹ X† S⁻¹ Y⟫` the unique affine BLUE
  (`TauCeti.IsCenteredWithCovariance.variance_inner_ringInverse_comp_adjoint_comp_ringInverse_le`,
  `TauCeti.IsCenteredWithCovariance.variance_inner_add_const_eq_variance_inner_ringInverse_iff`),
  and every linear unbiased estimator `B Y` (`B ∘ₗ X = id`) has covariance
  `T + (B - G) S (B - G)†` (`G = T ∘ₗ X† ∘ₗ Sinv`), attaining `T` iff `B = G`
  (`TauCeti.IsCenteredWithCovariance.comp_of_comp_eq_id`,
  `TauCeti.IsCenteredWithCovariance.comp_iff_of_comp_eq_id`).

## References

* A. C. Aitken, *On least squares and linear combination of observations*, Proceedings of the
  Royal Society of Edinburgh 55 (1935), 42–48.
* C. R. Shalizi, *The Truth About Linear Regression*, draft of 20 October 2025, Sections 21.3 and
  21.6.1, pp. 363–364 and 376–377.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Module
open scoped InnerProductSpace RealInnerProductSpace Topology ENNReal

namespace TauCeti.IsCenteredWithCovariance

/-! ### Subspace-level generalized least squares (general inner product space) -/

section SubspaceGLS

variable {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {P : Measure Ω} {ε : Ω → F} {S : F →ₗ[ℝ] F} {L : Submodule ℝ F}

private theorem toCompl_apply_mem_topologicalClosure (h : IsCenteredWithCovariance ε S P)
    {s : Set F} (hs_ae : ∀ᵐ ω ∂P, ε ω ∈ s) (v : F) :
    UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (S v) ∈
      (Submodule.span ℝ (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) '' s)).topologicalClosure := by
  let ι : F →ₗᵢ[ℝ] UniformSpace.Completion F := UniformSpace.Completion.toComplₗᵢ
  let K : Submodule ℝ (UniformSpace.Completion F) := (Submodule.span ℝ (ι '' s)).topologicalClosure
  have : CompleteSpace K :=
    (Submodule.span ℝ (ι '' s)).isClosed_topologicalClosure.completeSpace_coe
  change ι (S v) ∈ K
  rw [← K.orthogonal_orthogonal, Submodule.mem_orthogonal]
  intro u hu
  obtain ⟨u_n, hu_lim⟩ : ∃ u_n : ℕ → F, Tendsto (fun n ↦ ι (u_n n)) atTop (𝓝 u) := by
    have hmem : u ∈ closure (Set.range (ι : F → UniformSpace.Completion F)) := by
      rw [UniformSpace.Completion.coe_toComplₗᵢ, UniformSpace.Completion.denseRange_coe.closure_eq]
      exact Set.mem_univ u
    obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.mp hmem
    exact ⟨fun n ↦ Classical.choose (hx n), by
      simpa only [fun n ↦ Classical.choose_spec (hx n)] using hlim⟩
  have hInt : Integrable (fun ω ↦ ‖ε ω‖ * ‖⟪v, ε ω⟫‖) P :=
    h.memLp.norm.integrable_mul (h.memLp_inner v).norm
  have hbound (n : ℕ) : ‖⟪ι (u_n n), ι (S v)⟫‖ ≤
      ‖ι (u_n n) - u‖ * ∫ ω, ‖ε ω‖ * ‖⟪v, ε ω⟫‖ ∂P := by
    rw [ι.inner_map_map, ← h.integral_inner_mul_inner, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
      ((h.memLp_inner (u_n n)).integrable_mul (h.memLp_inner v)).norm (hInt.const_mul _) ?_)
    filter_upwards [hs_ae] with ω hω
    have h0 : ⟪u, ι (ε ω)⟫ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (Submodule.le_topologicalClosure _
        (Submodule.subset_span (Set.mem_image_of_mem ι hω))) hu
    have heq : ⟪u_n n, ε ω⟫ = ⟪ι (u_n n) - u, ι (ε ω)⟫ := by
      rw [inner_sub_left, ι.inner_map_map, h0, sub_zero]
    rw [norm_mul, heq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((norm_inner_le_norm _ _).trans_eq (by rw [ι.norm_map])) (norm_nonneg _)
  exact tendsto_nhds_unique (hu_lim.inner tendsto_const_nhds)
    (squeeze_zero_norm hbound (by
      simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp hu_lim).mul_const
        (∫ ω, ‖ε ω‖ * ‖⟪v, ε ω⟫‖ ∂P))))

private theorem exists_isSeparable_ae_mem_projection (h : IsCenteredWithCovariance ε S P)
    (hcompl : IsCompl L (Submodule.map S Lᗮ)) :
    ∃ T : Set L, TopologicalSpace.IsSeparable T ∧
      ∀ᵐ ω ∂P, (⟨L.projection (Submodule.map S Lᗮ) hcompl (ε ω),
        Submodule.projection_apply_mem hcompl (ε ω)⟩ : L) ∈ T := by
  obtain ⟨s, hs_sep, hs_ae⟩ := h.memLp.aestronglyMeasurable.isSeparable_ae_range
  let ι : F →ₗᵢ[ℝ] UniformSpace.Completion F := UniformSpace.Completion.toComplₗᵢ
  let K : Submodule ℝ (UniformSpace.Completion F) := (Submodule.span ℝ (ι '' s)).topologicalClosure
  have : TopologicalSpace.SeparableSpace K :=
    ((hs_sep.image ι.continuous).span.closure).separableSpace
  let g : L →ₗᵢ[ℝ] UniformSpace.Completion F := ι.comp L.subtypeₗᵢ
  let T : Set L := g ⁻¹' (K : Set (UniformSpace.Completion F))
  have hind : Topology.IsInducing (fun x : T ↦ (⟨g x.val, x.property⟩ : K)) :=
    (Topology.IsInducing.subtypeVal.of_comp_iff).mp
      (g.isometry.isUniformInducing.isInducing.comp Topology.IsInducing.subtypeVal)
  have : SecondCountableTopology T := hind.secondCountableTopology
  refine ⟨T, TopologicalSpace.IsSeparable.of_subtype T, ?_⟩
  filter_upwards [hs_ae] with ω hω
  rcases Submodule.sub_projection_mem hcompl (ε ω) with ⟨v, -, hEq⟩
  have hεK : ι (ε ω) ∈ K :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_image_of_mem ι hω))
  have hproj : L.projection (Submodule.map S Lᗮ) hcompl (ε ω) = ε ω - S v := by
    rw [hEq, sub_sub_cancel]
  change ι (L.projection (Submodule.map S Lᗮ) hcompl (ε ω)) ∈ K
  rw [hproj, map_sub]
  exact K.sub_mem hεK (h.toCompl_apply_mem_topologicalClosure hs_ae v)

private theorem enorm_starProjection_sq_eq_sum {ι : Type*} [Fintype ι] {U : Submodule ℝ L}
    [U.HasOrthogonalProjection] (e : OrthonormalBasis ι ℝ U) (v : L) :
    ‖((U.starProjection v : L) : F)‖ₑ ^ (2 : ℝ) =
      ∑ i, ‖⟪((e i : L) : F), (v : F)⟫‖ₑ ^ (2 : ℝ) := by
  simp_rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  congr 1
  rw [Submodule.norm_coe, Submodule.starProjection_apply, Submodule.norm_coe,
    ← e.sum_sq_norm_inner_right]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, Submodule.coe_inner]

private theorem sum_lintegral_enorm_inner_projection_le {ι : Type*} [Fintype ι]
    (h : IsCenteredWithCovariance ε S P) (hcompl : IsCompl L (Submodule.map S Lᗮ))
    {u : ι → F} (hu : Orthonormal ℝ u) :
    ∑ i, ∫⁻ ω, ‖⟪u i, L.projection (Submodule.map S Lᗮ) hcompl (ε ω)⟫‖ₑ ^ (2 : ℝ) ∂P ≤
      ∫⁻ ω, ‖ε ω‖ₑ ^ (2 : ℝ) ∂P := by
  have hEq (v : F) : ∫⁻ ω, ‖⟪v, ε ω⟫‖ₑ ^ (2 : ℝ) ∂P = ENNReal.ofReal ⟪v, S v⟫ := by
    rw [h.inner_apply_self, ofReal_integral_eq_lintegral_ofReal
      (h.memLp_inner v).integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun ω ↦ by
      rw [ENNReal.rpow_two, ← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
        sq_abs]
  calc ∑ i, ∫⁻ ω, ‖⟪u i, L.projection (Submodule.map S Lᗮ) hcompl (ε ω)⟫‖ₑ ^ (2 : ℝ) ∂P
      ≤ ∑ i, ∫⁻ ω, ‖⟪u i, ε ω⟫‖ₑ ^ (2 : ℝ) ∂P := Finset.sum_le_sum fun i _ ↦ by
        obtain ⟨b, hb_orth, hSb, hinner⟩ :=
          h.isSymmetric.exists_sub_mem_orthogonal_inner_projection_eq hcompl (u i)
        have hle : ⟪b, S b⟫ ≤ ⟪u i, S (u i)⟫ := by
          conv_rhs =>
            rw [h.isSymmetric.inner_apply_self_eq_add_of_sub_mem_orthogonal (b₀ := b)
              (hSb ▸ Submodule.projection_apply_mem hcompl _)
              (by rw [← neg_sub]; exact Lᗮ.neg_mem hb_orth)]
          exact le_add_of_nonneg_right (h.isPositive.inner_nonneg_right _)
        simpa only [hinner, hEq] using ENNReal.ofReal_le_ofReal hle
    _ = ∫⁻ ω, ∑ i, ‖⟪u i, ε ω⟫‖ₑ ^ (2 : ℝ) ∂P :=
        (lintegral_finsetSum' _ fun i _ ↦
          (h.memLp_inner _).aestronglyMeasurable.eNorm.pow_const 2).symm
    _ ≤ ∫⁻ ω, ‖ε ω‖ₑ ^ (2 : ℝ) ∂P := lintegral_mono fun ω ↦ by
        simp_rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hu.sum_inner_products_le (ε ω))

private theorem memLp_projection (h : IsCenteredWithCovariance ε S P)
    (hcompl : IsCompl L (Submodule.map S Lᗮ)) :
    MemLp (fun ω ↦ L.projection (Submodule.map S Lᗮ) hcompl (ε ω)) 2 P := by
  obtain ⟨T, hT_sep, hT_ae⟩ := h.exists_isSeparable_ae_mem_projection hcompl
  obtain ⟨U, hU_fin, -, hU_lim⟩ :=
    hT_sep.exists_monotone_finiteDimensional_tendsto_starProjection (𝕜 := ℝ)
  have := hU_fin
  have hmeas_inner (u : F) :
      AEStronglyMeasurable (fun ω ↦ ⟪u, L.projection (Submodule.map S Lᗮ) hcompl (ε ω)⟫) P := by
    obtain ⟨b, -, -, hinner⟩ := h.isSymmetric.exists_sub_mem_orthogonal_inner_projection_eq hcompl u
    simpa only [hinner] using (h.memLp_inner b).aestronglyMeasurable
  let f (n : ℕ) (ω : Ω) : F :=
    ((U n).starProjection ⟨L.projection (Submodule.map S Lᗮ) hcompl (ε ω),
      Submodule.projection_apply_mem hcompl (ε ω)⟩ : F)
  have hf_meas (n : ℕ) : AEStronglyMeasurable (f n) P := by
    set e := stdOrthonormalBasis ℝ (U n)
    have hsum : f n = fun ω ↦
        ∑ i, ⟪((e i : L) : F), L.projection (Submodule.map S Lᗮ) hcompl (ε ω)⟫ • ((e i : L) : F) :=
      funext fun ω ↦ by
        simp only [f, Submodule.starProjection_apply, e.orthogonalProjectionOnto_apply_eq_sum,
          Submodule.coe_sum, Submodule.coe_smul]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Submodule.coe_inner]
    rw [hsum]
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (hmeas_inner ((e i : L) : F)).smul_const ((e i : L) : F)
  have hf_lim : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ f n ω) atTop (𝓝 (L.projection (Submodule.map S Lᗮ) hcompl (ε ω))) :=
    hT_ae.mono fun _ hω ↦ (L.subtypeL.continuous.tendsto _).comp (hU_lim _ (subset_closure hω))
  have hQ_meas : AEStronglyMeasurable (fun ω ↦ L.projection (Submodule.map S Lᗮ) hcompl (ε ω)) P :=
    aestronglyMeasurable_of_tendsto_ae atTop hf_meas hf_lim
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hQ_meas,
    ENNReal.toReal_ofNat]
  have hfatou : ∫⁻ ω, ‖L.projection (Submodule.map S Lᗮ) hcompl (ε ω)‖ₑ ^ (2 : ℝ) ∂P ≤
      liminf (fun n ↦ ∫⁻ ω, ‖f n ω‖ₑ ^ (2 : ℝ) ∂P) atTop :=
    (lintegral_congr_ae <| hf_lim.mono fun _ hω ↦
      ((((ENNReal.continuous_rpow_const (y := (2 : ℝ))).comp
        continuous_eNorm).tendsto _).comp hω).liminf_eq.symm).trans_le
      (lintegral_liminf_le' fun n ↦ (hf_meas n).eNorm.pow_const 2)
  have hbound (n : ℕ) : ∫⁻ ω, ‖f n ω‖ₑ ^ (2 : ℝ) ∂P ≤ ∫⁻ ω, ‖ε ω‖ₑ ^ (2 : ℝ) ∂P := by
    set e := stdOrthonormalBasis ℝ (U n)
    simp_rw [f, enorm_starProjection_sq_eq_sum e]
    rw [lintegral_finsetSum' _ fun i _ ↦ (hmeas_inner ((e i : L) : F)).eNorm.pow_const 2]
    exact h.sum_lintegral_enorm_inner_projection_le hcompl (orthonormal_iff_ite.mpr fun i j ↦ by
      rw [← Submodule.coe_inner, ← Submodule.coe_inner, orthonormal_iff_ite.mp e.orthonormal])
  have hε_lt : ∫⁻ ω, ‖ε ω‖ₑ ^ (2 : ℝ) ∂P < ⊤ := by
    simpa using (memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      h.memLp.aestronglyMeasurable).mp h.memLp
  exact lt_of_le_of_lt (hfatou.trans
    (liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall hbound)))) hε_lt

/-- The GLS fitted value `Q (μ + ε)` for `μ ∈ L` has error `Q (μ + ε) - μ` centred with covariance
operator `Q ∘ₗ S`, on any real inner product space (no completeness or finite-dimensionality is
required). -/
theorem projection_sub (h : IsCenteredWithCovariance ε S P)
    (hcompl : IsCompl L (Submodule.map S Lᗮ)) {μ : F} (hμ : μ ∈ L) :
    IsCenteredWithCovariance (fun ω ↦ L.projection (Submodule.map S Lᗮ) hcompl (μ + ε ω) - μ)
      (L.projection (Submodule.map S Lᗮ) hcompl ∘ₗ S) P := by
  have hQeq : (fun ω ↦ L.projection (Submodule.map S Lᗮ) hcompl (μ + ε ω) - μ) =
      fun ω ↦ L.projection (Submodule.map S Lᗮ) hcompl (ε ω) := funext fun ω ↦ by
    rw [map_add, Submodule.projection_apply_of_mem_left hcompl hμ, add_sub_cancel_left]
  rw [hQeq]
  refine ⟨h.memLp_projection hcompl, fun u ↦ ?_, fun u v ↦ ?_⟩
  · obtain ⟨b, -, -, hinner⟩ := h.isSymmetric.exists_sub_mem_orthogonal_inner_projection_eq hcompl u
    simpa only [hinner] using h.integral_inner b
  · obtain ⟨bu, hbu, -, hu⟩ := h.isSymmetric.exists_sub_mem_orthogonal_inner_projection_eq hcompl u
    obtain ⟨bv, -, hSbv, hv⟩ := h.isSymmetric.exists_sub_mem_orthogonal_inner_projection_eq hcompl v
    simp_rw [hu, hv]
    rw [h.integral_inner_mul_inner, hSbv, LinearMap.comp_apply, ← sub_eq_zero, ← inner_sub_left]
    exact Submodule.inner_left_of_mem_orthogonal (Submodule.projection_apply_mem hcompl (S v)) hbu

/-- For `μ ∈ L`, the GLS estimator `⟪a, Q (μ + ε)⟫` is unbiased for `⟪a, μ⟫`. No completeness or
finite-dimensionality of `F` is required. -/
theorem integral_inner_projection_add [IsProbabilityMeasure P] (h : IsCenteredWithCovariance ε S P)
    (hcompl : IsCompl L (Submodule.map S Lᗮ)) {μ : F} (hμ : μ ∈ L) (a : F) :
    ∫ ω, ⟪a, L.projection (Submodule.map S Lᗮ) hcompl (μ + ε ω)⟫ ∂P = ⟪a, μ⟫ := by
  obtain ⟨b, hb, -, hinner⟩ := h.isSymmetric.exists_sub_mem_orthogonal_inner_projection_eq hcompl a
  simp_rw [hinner]
  rw [h.integral_inner_add, ← sub_eq_zero, ← inner_sub_left]
  exact Submodule.inner_left_of_mem_orthogonal hμ hb

/-- **Affine BLUE inequality for `⟪a, Q Y⟫`.** Every affine estimator `⟪b, Y⟫ + t` unbiased for
`⟪a, μ⟫` on `L` has variance at least `Var ⟪a, Q Y⟫`. No completeness or finite-dimensionality of
`F` is required. -/
theorem variance_inner_projection_le_of_forall_integral_add_const [IsProbabilityMeasure P]
    (h : IsCenteredWithCovariance ε S P) (hcompl : IsCompl L (Submodule.map S Lᗮ)) {a b : F}
    {t : ℝ} (hunb : ∀ μ ∈ L, ∫ ω, (⟪b, μ + ε ω⟫ + t) ∂P = ⟪a, μ⟫) (μ : F) :
    Var[fun ω ↦ ⟪a, L.projection (Submodule.map S Lᗮ) hcompl (μ + ε ω)⟫; P] ≤
      Var[fun ω ↦ ⟪b, μ + ε ω⟫ + t; P] := by
  obtain ⟨ht, hb⟩ := (h.forall_integral_inner_add_add_const_eq_iff (L := L)).mp hunb
  obtain ⟨b₀, hb₀, hSb₀, hinner⟩ :=
    h.isSymmetric.exists_sub_mem_orthogonal_inner_projection_eq hcompl a
  subst ht
  simp_rw [add_zero, hinner]
  rw [h.variance_inner_eq_add_of_apply_mem (b₀ := b₀) (b := b)
    (hSb₀ ▸ Submodule.projection_apply_mem hcompl (S a))
    (by simpa using Lᗮ.sub_mem hb hb₀) μ]
  exact le_add_of_nonneg_right (h.isPositive.inner_nonneg_right _)

end SubspaceGLS

/-! ### Finite-dimensional Aitken variance identity and operator form -/

section SubspaceAndOperatorGLS

variable {Ω F G : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  {P : Measure Ω} {ε : Ω → F} {S : F →ₗ[ℝ] F} {L : Submodule ℝ F}

/-- **Aitken variance identity for `Q`.** For every `b` with `b - a ∈ Lᗮ`,
`Var ⟪b, Y⟫ = Var ⟪a, Q Y⟫ + ⟪b - Q† a, S (b - Q† a)⟫` (with `⟪a, Q Y⟫ = ⟪Q† a, Y⟫`). -/
theorem variance_inner_eq_variance_inner_projection_add [IsProbabilityMeasure P]
    (h : IsCenteredWithCovariance ε S P) (hcompl : IsCompl L (Submodule.map S Lᗮ)) {a b : F}
    (hb : b - a ∈ Lᗮ) (μ : F) :
    Var[fun ω ↦ ⟪b, μ + ε ω⟫; P] =
      Var[fun ω ↦ ⟪a, L.projection (Submodule.map S Lᗮ) hcompl (μ + ε ω)⟫; P] +
        ⟪b - (L.projection (Submodule.map S Lᗮ) hcompl).adjoint a,
          S (b - (L.projection (Submodule.map S Lᗮ) hcompl).adjoint a)⟫ := by
  simp_rw [← LinearMap.adjoint_inner_left (L.projection (Submodule.map S Lᗮ) hcompl)]
  exact h.variance_inner_eq_add_of_apply_mem (h.isSymmetric.apply_adjoint_projection_mem hcompl a)
    (by simpa using Lᗮ.sub_mem hb (LinearMap.adjoint_projection_sub_mem_orthogonal hcompl a)) μ

/-- **Uniqueness of the GLS BLUE coefficient.** Under `IsCompl L (Submodule.map S Lᗮ)`, an unbiased
linear estimator `⟪b, Y⟫` attains the minimum variance `Var ⟪a, Q Y⟫` iff `b = Q† a`. -/
theorem variance_inner_eq_variance_inner_projection_iff [IsProbabilityMeasure P]
    (h : IsCenteredWithCovariance ε S P) (hcompl : IsCompl L (Submodule.map S Lᗮ)) {a b : F}
    (hb : b - a ∈ Lᗮ) (μ : F) :
    Var[fun ω ↦ ⟪b, μ + ε ω⟫; P] =
        Var[fun ω ↦ ⟪a, L.projection (Submodule.map S Lᗮ) hcompl (μ + ε ω)⟫; P] ↔
      b = (L.projection (Submodule.map S Lᗮ) hcompl).adjoint a := by
  rw [h.variance_inner_eq_variance_inner_projection_add hcompl hb μ, add_eq_left]
  refine ⟨fun h0 ↦ sub_eq_zero.mp (Submodule.disjoint_def.mp
      ((h.isPositive.isCompl_map_orthogonal_iff L).mp hcompl) _
      (by simpa using Lᗮ.sub_mem hb (LinearMap.adjoint_projection_sub_mem_orthogonal hcompl a))
      (h.isPositive.apply_eq_zero_of_inner_map_self_eq_zero (by rwa [real_inner_comm]))),
    fun hEq ↦ by rw [hEq, sub_self, map_zero, inner_zero_right]⟩

/-- **Uniqueness of the affine BLUE `⟪a, Q Y⟫`.** An affine estimator `⟪b, Y⟫ + t` unbiased for
`⟪a, μ⟫` on `L` attains the minimum variance `Var ⟪a, Q Y⟫` iff `b = Q† a ∧ t = 0`. -/
theorem variance_inner_add_const_eq_variance_inner_projection_iff [IsProbabilityMeasure P]
    (h : IsCenteredWithCovariance ε S P) (hcompl : IsCompl L (Submodule.map S Lᗮ)) {a b : F}
    {t : ℝ} (hunb : ∀ μ ∈ L, ∫ ω, (⟪b, μ + ε ω⟫ + t) ∂P = ⟪a, μ⟫) (μ : F) :
    Var[fun ω ↦ ⟪b, μ + ε ω⟫ + t; P] =
        Var[fun ω ↦ ⟪a, L.projection (Submodule.map S Lᗮ) hcompl (μ + ε ω)⟫; P] ↔
      b = (L.projection (Submodule.map S Lᗮ) hcompl).adjoint a ∧ t = 0 := by
  obtain ⟨ht, hb⟩ := (h.forall_integral_inner_add_add_const_eq_iff (L := L)).mp hunb
  subst ht
  simpa only [add_zero, and_true] using
    h.variance_inner_eq_variance_inner_projection_iff hcompl hb μ

/-- **Operator form of Aitken's theorem.** If `B` agrees with `A` on `L`, the covariance operator
of `B ε` is that of `A Q ε` plus `(B - A Q) ∘ₗ S ∘ₗ (B - A Q)†`. -/
theorem comp_of_eqOn_projection (h : IsCenteredWithCovariance ε S P)
    (hcompl : IsCompl L (Submodule.map S Lᗮ)) {A B : F →ₗ[ℝ] G} (hAB : Set.EqOn B A L) :
    IsCenteredWithCovariance (fun ω ↦ B (ε ω))
      ((A ∘ₗ L.projection (Submodule.map S Lᗮ) hcompl) ∘ₗ S ∘ₗ
          (A ∘ₗ L.projection (Submodule.map S Lᗮ) hcompl).adjoint +
        (B - A ∘ₗ L.projection (Submodule.map S Lᗮ) hcompl) ∘ₗ S ∘ₗ
          (B - A ∘ₗ L.projection (Submodule.map S Lᗮ) hcompl).adjoint) P := by
  have hB := h.comp B
  rwa [h.isSymmetric.comp_comp_adjoint_eq_add_of_eqOn hcompl hAB] at hB

/-- **Equality case of the operator form of Aitken's theorem.** Under
`IsCompl L (Submodule.map S Lᗮ)`, `B ε` has covariance operator `(A Q) S (A Q)†` iff `B = A Q`. -/
theorem comp_iff_of_eqOn_projection (h : IsCenteredWithCovariance ε S P)
    (hcompl : IsCompl L (Submodule.map S Lᗮ)) {A B : F →ₗ[ℝ] G} (hAB : Set.EqOn B A L) :
    IsCenteredWithCovariance (fun ω ↦ B (ε ω))
        ((A ∘ₗ L.projection (Submodule.map S Lᗮ) hcompl) ∘ₗ S ∘ₗ
          (A ∘ₗ L.projection (Submodule.map S Lᗮ) hcompl).adjoint) P ↔
      B = A ∘ₗ L.projection (Submodule.map S Lᗮ) hcompl :=
  ⟨fun h' ↦ (h.isPositive.comp_comp_adjoint_eq_iff_of_eqOn hcompl hAB).mp ((h.comp B).unique h'),
    fun hEq ↦ hEq ▸ h.comp (A ∘ₗ L.projection (Submodule.map S Lᗮ) hcompl)⟩

end SubspaceAndOperatorGLS

/-! ### Generalized least squares for an injective design -/

section DesignUnbiased

/-- **Unbiasedness of any linear left inverse of the design `X`.** If `A ∘ₗ X = id` and `ε` is
centred in a finite-dimensional real inner product space `F`, then `A (X β + ε)` has mean `β`. -/
theorem integral_comp_add_of_comp_eq_id {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : Ω → F} {S : F →ₗ[ℝ] F}
    (h : IsCenteredWithCovariance ε S P) {X : E →ₗ[ℝ] F} {A : F →ₗ[ℝ] E}
    (hAX : A ∘ₗ X = LinearMap.id) (β : E) :
    ∫ ω, A (X β + ε ω) ∂P = β := by
  have : FiniteDimensional ℝ E :=
    FiniteDimensional.of_injective X (LinearMap.injective_of_comp_eq_id X A hAX)
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hε_int : Integrable ε P := h.memLp.integrable one_le_two
  have hε0 : ∫ ω, ε ω ∂P = 0 :=
    integral_eq_zero_of_forall_integral_inner_eq_zero ℝ ε hε_int h.integral_inner
  have hAeq : (fun ω ↦ A (X β + ε ω)) = fun ω ↦ β + A.toContinuousLinearMap (ε ω) :=
    funext fun ω ↦ by
      rw [map_add, show A (X β) = β from LinearMap.congr_fun hAX β,
        LinearMap.coe_toContinuousLinearMap']
  rw [hAeq, integral_add (integrable_const β) (A.toContinuousLinearMap.integrable_comp hε_int),
    A.toContinuousLinearMap.integral_comp_comm hε_int, hε0, map_zero, add_zero, integral_const,
    probReal_univ, one_smul]

end DesignUnbiased

section DesignAlgebra

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private theorem gls_covariance_eq {S Sinv : F →ₗ[ℝ] F} {X : E →ₗ[ℝ] F} {T : E →ₗ[ℝ] E}
    (hSinv : Sinv ∘ₗ S = LinearMap.id) (hT : T ∘ₗ X.adjoint ∘ₗ Sinv ∘ₗ X = LinearMap.id) :
    (T ∘ₗ X.adjoint ∘ₗ Sinv) ∘ₗ S ∘ₗ (T ∘ₗ X.adjoint ∘ₗ Sinv).adjoint = T := by
  have hTadj : (X.adjoint ∘ₗ Sinv.adjoint ∘ₗ X) ∘ₗ T.adjoint = LinearMap.id := by
    simpa only [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint, LinearMap.adjoint_id,
      LinearMap.comp_assoc] using congrArg LinearMap.adjoint hT
  calc (T ∘ₗ X.adjoint ∘ₗ Sinv) ∘ₗ S ∘ₗ (T ∘ₗ X.adjoint ∘ₗ Sinv).adjoint
      = T ∘ₗ X.adjoint ∘ₗ (Sinv ∘ₗ S) ∘ₗ Sinv.adjoint ∘ₗ X ∘ₗ T.adjoint := by
          simp only [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint, LinearMap.comp_assoc]
    _ = T ∘ₗ (X.adjoint ∘ₗ Sinv.adjoint ∘ₗ X) ∘ₗ T.adjoint := by
          simp only [hSinv, LinearMap.id_comp, LinearMap.comp_assoc]
    _ = T := by rw [hTadj, LinearMap.comp_id]

private theorem gls_comp_projection_eq {S Sinv : F →ₗ[ℝ] F} {X : E →ₗ[ℝ] F} {T : E →ₗ[ℝ] E}
    (hSinv : Sinv ∘ₗ S = LinearMap.id) (hT : T ∘ₗ X.adjoint ∘ₗ Sinv ∘ₗ X = LinearMap.id)
    {B : F →ₗ[ℝ] E} (hBX : B ∘ₗ X = LinearMap.id)
    (hcompl : IsCompl (LinearMap.range X) (Submodule.map S (LinearMap.range X)ᗮ)) :
    let G := T ∘ₗ X.adjoint ∘ₗ Sinv
    G ∘ₗ (LinearMap.range X).projection (Submodule.map S (LinearMap.range X)ᗮ) hcompl = G ∧
      Set.EqOn B G (LinearMap.range X) ∧ G ∘ₗ S ∘ₗ G.adjoint = T := by
  intro G
  refine ⟨?_, fun _ ⟨v, hv⟩ ↦ by
      rw [← hv, show B (X v) = v from LinearMap.congr_fun hBX v,
        show G (X v) = v from LinearMap.congr_fun hT v],
    gls_covariance_eq hSinv hT⟩
  rw [LinearMap.projection_range_eq_of_comp_eq_id hSinv hT hcompl, ← LinearMap.comp_assoc,
    show G ∘ₗ X = LinearMap.id by simpa [G, LinearMap.comp_assoc] using hT, LinearMap.id_comp]

end DesignAlgebra

section DesignGLS

variable {Ω E F : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {P : Measure Ω} {ε : Ω → F} {S : F →ₗ[ℝ] F} {X : E →ₗ[ℝ] F}

private theorem eq_zero_and_adjoint_eq_of_forall_integral_add_const [IsProbabilityMeasure P]
    (h : IsCenteredWithCovariance ε S P) {b : F} {t : ℝ} {c : E}
    (hunb : ∀ β', ∫ ω, (⟪b, X β' + ε ω⟫ + t) ∂P = ⟪c, β'⟫) : t = 0 ∧ X.adjoint b = c := by
  have ht : t = 0 := by have h0 := hunb 0; rw [h.integral_inner_add_add_const] at h0; simpa using h0
  refine ⟨ht, ext_inner_right ℝ fun β' ↦ ?_⟩
  have hβ' := hunb β'
  rw [h.integral_inner_add_add_const, ht, add_zero] at hβ'
  rw [LinearMap.adjoint_inner_left, hβ']

/-- **Covariance operator of the GLS estimator (general inverses `Sinv`, `T`).** If
`Sinv ∘ₗ S = id` and `T ∘ₗ X† ∘ₗ Sinv ∘ₗ X = id`, then `(T ∘ₗ X† ∘ₗ Sinv) (X β + ε) - β` is
centred with covariance operator `T`. -/
theorem comp_adjoint_comp_sub_of_comp_eq_id (h : IsCenteredWithCovariance ε S P) {Sinv : F →ₗ[ℝ] F}
    {T : E →ₗ[ℝ] E} (hSinv : Sinv ∘ₗ S = LinearMap.id)
    (hT : T ∘ₗ X.adjoint ∘ₗ Sinv ∘ₗ X = LinearMap.id) (β : E) :
    IsCenteredWithCovariance (fun ω ↦ (T ∘ₗ X.adjoint ∘ₗ Sinv) (X β + ε ω) - β) T P := by
  have herr : (fun ω ↦ (T ∘ₗ X.adjoint ∘ₗ Sinv) (X β + ε ω) - β) =
      fun ω ↦ (T ∘ₗ X.adjoint ∘ₗ Sinv) (ε ω) := funext fun ω ↦ by
    rw [map_add, show (T ∘ₗ X.adjoint ∘ₗ Sinv) (X β) = β from LinearMap.congr_fun hT β,
      add_sub_cancel_left]
  rw [herr]
  simpa only [gls_covariance_eq hSinv hT] using h.comp (T ∘ₗ X.adjoint ∘ₗ Sinv)

/-- **Covariance operator of the GLS estimator (`Ring.inverse` form).** -/
theorem ringInverse_comp_adjoint_comp_ringInverse_sub (h : IsCenteredWithCovariance ε S P)
    (hS : Function.Injective S) (hX : Function.Injective X) (β : E) :
    IsCenteredWithCovariance
      (fun ω ↦ (Ring.inverse (X.adjoint ∘ₗ Ring.inverse S ∘ₗ X) ∘ₗ X.adjoint ∘ₗ Ring.inverse S)
        (X β + ε ω) - β)
      (Ring.inverse (X.adjoint ∘ₗ Ring.inverse S ∘ₗ X)) P :=
  h.comp_adjoint_comp_sub_of_comp_eq_id
    (Ring.inverse_mul_cancel S
      ((LinearMap.isUnit_iff_ker_eq_bot S).mpr (LinearMap.ker_eq_bot.mpr hS)))
    (Ring.inverse_mul_cancel _
      ((h.isPositive.isUnit_adjoint_comp_ringInverse_comp_iff hS X).mpr hX))
    β

/-- **Unbiasedness of the GLS estimator for `β` (`Ring.inverse` form).** -/
theorem integral_ringInverse_comp_adjoint_comp_ringInverse_add [IsProbabilityMeasure P]
    (h : IsCenteredWithCovariance ε S P) (hS : Function.Injective S) (hX : Function.Injective X)
    (β : E) :
    ∫ ω, (Ring.inverse (X.adjoint ∘ₗ Ring.inverse S ∘ₗ X) ∘ₗ X.adjoint ∘ₗ Ring.inverse S)
      (X β + ε ω) ∂P = β :=
  h.integral_comp_add_of_comp_eq_id (X := X) (by
    have hmul := Ring.inverse_mul_cancel _
      ((h.isPositive.isUnit_adjoint_comp_ringInverse_comp_iff hS X).mpr hX)
    simpa only [Module.End.mul_eq_comp, Module.End.one_eq_id, LinearMap.comp_assoc] using hmul) β

/-- **Aitken variance identity for the GLS estimator (general inverses `Sinv`, `T`).** -/
theorem variance_inner_add_const_eq_variance_inner_comp_adjoint_comp_add [IsProbabilityMeasure P]
    (h : IsCenteredWithCovariance ε S P) {Sinv : F →ₗ[ℝ] F} {T : E →ₗ[ℝ] E}
    (hSinv : Sinv ∘ₗ S = LinearMap.id) (hT : T ∘ₗ X.adjoint ∘ₗ Sinv ∘ₗ X = LinearMap.id)
    {b : F} {t : ℝ} {c : E}
    (hunb : ∀ β', ∫ ω, (⟪b, X β' + ε ω⟫ + t) ∂P = ⟪c, β'⟫) (β : E) :
    Var[fun ω ↦ ⟪b, X β + ε ω⟫ + t; P] =
      Var[fun ω ↦ ⟪c, (T ∘ₗ X.adjoint ∘ₗ Sinv) (X β + ε ω)⟫; P] +
        ⟪b - Sinv (X (T c)), S (b - Sinv (X (T c)))⟫ := by
  obtain ⟨ht, hXb⟩ := h.eq_zero_and_adjoint_eq_of_forall_integral_add_const hunb
  have hcompl := h.isPositive.isCompl_map_orthogonal_of_injective
    (LinearMap.injective_of_comp_eq_id S Sinv hSinv) (LinearMap.range X)
  have hQadj : ((LinearMap.range X).projection (Submodule.map S (LinearMap.range X)ᗮ)
      hcompl).adjoint b = Sinv (X (T c)) := by
    rw [h.isSymmetric.adjoint_projection_range_eq_of_comp_eq_id hSinv hT hcompl]
    simp only [LinearMap.comp_apply, hXb]
  have hSinv_pos := h.isPositive.isPositive_of_comp_eq_id hSinv
  have hT_pos := (hSinv_pos.adjoint_conj X).isPositive_of_comp_eq_id hT
  have hgls : (fun ω ↦ ⟪c, (T ∘ₗ X.adjoint ∘ₗ Sinv) (X β + ε ω)⟫) = fun ω ↦
      ⟪b, (LinearMap.range X).projection (Submodule.map S (LinearMap.range X)ᗮ)
        hcompl (X β + ε ω)⟫ := funext fun ω ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hT_pos.isSymmetric,
      LinearMap.adjoint_inner_right, ← hSinv_pos.isSymmetric, ← hQadj, LinearMap.adjoint_inner_left]
  rw [ht, hgls, ← hQadj]
  simpa only [add_zero] using h.variance_inner_eq_variance_inner_projection_add hcompl
    (a := b) (b := b) (by simp) (X β)

/-- **BLUE variance inequality for the GLS estimator (`Ring.inverse` form).** Among all unbiased
affine estimators `⟪b, Y⟫ + t` of `⟪c, β⟫`, `⟪c, (X† S⁻¹ X)⁻¹ X† S⁻¹ Y⟫` has variance at most
`Var[⟪b, Y⟫ + t]`. (When `S` or `X` is non-injective, `Ring.inverse` vanishes and the inequality
reduces to `0 ≤ Var`.) -/
theorem variance_inner_ringInverse_comp_adjoint_comp_ringInverse_le [IsProbabilityMeasure P]
    (h : IsCenteredWithCovariance ε S P) {b : F} {t : ℝ} {c : E}
    (hunb : ∀ β', ∫ ω, (⟪b, X β' + ε ω⟫ + t) ∂P = ⟪c, β'⟫) (β : E) :
    Var[fun ω ↦ ⟪c, (Ring.inverse (X.adjoint ∘ₗ Ring.inverse S ∘ₗ X) ∘ₗ X.adjoint ∘ₗ
          Ring.inverse S) (X β + ε ω)⟫; P] ≤
      Var[fun ω ↦ ⟪b, X β + ε ω⟫ + t; P] := by
  by_cases hS : Function.Injective S
  · by_cases hX : Function.Injective X
    · have hid := h.variance_inner_add_const_eq_variance_inner_comp_adjoint_comp_add
        (Ring.inverse_mul_cancel S ((LinearMap.isUnit_iff_ker_eq_bot S).mpr
          (LinearMap.ker_eq_bot.mpr hS)))
        (Ring.inverse_mul_cancel _
          ((h.isPositive.isUnit_adjoint_comp_ringInverse_comp_iff hS X).mpr hX)) hunb β
      exact hid ▸ le_add_of_nonneg_right (h.isPositive.inner_nonneg_right _)
    · have hnot : ¬ IsUnit (X.adjoint ∘ₗ Ring.inverse S ∘ₗ X) :=
        fun hu ↦ hX ((h.isPositive.isUnit_adjoint_comp_ringInverse_comp_iff hS X).mp hu)
      simp only [Ring.inverse_non_unit _ hnot, LinearMap.zero_comp, LinearMap.zero_apply,
        inner_zero_right, ← Pi.zero_def, variance_zero]
      exact variance_nonneg _ _
  · have hnot : ¬ IsUnit S := fun hu ↦
      hS (LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot S).mp hu))
    simp only [Ring.inverse_non_unit S hnot, LinearMap.comp_zero, LinearMap.zero_apply,
      inner_zero_right, ← Pi.zero_def, variance_zero]
    exact variance_nonneg _ _

/-- **Uniqueness of the GLS BLUE (`Ring.inverse` form).** For injective `S` (and any `X`, without
requiring injectivity of `X`), an unbiased affine estimator `⟪b, Y⟫ + t` of `⟪c, β⟫` attains the
variance of `⟪c, (X† S⁻¹ X)⁻¹ X† S⁻¹ Y⟫` iff `b = S⁻¹ X (X† S⁻¹ X)⁻¹ c ∧ t = 0`. -/
theorem variance_inner_add_const_eq_variance_inner_ringInverse_iff [IsProbabilityMeasure P]
    (h : IsCenteredWithCovariance ε S P) (hS : Function.Injective S) {b : F} {t : ℝ} {c : E}
    (hunb : ∀ β', ∫ ω, (⟪b, X β' + ε ω⟫ + t) ∂P = ⟪c, β'⟫) (β : E) :
    Var[fun ω ↦ ⟪b, X β + ε ω⟫ + t; P] =
        Var[fun ω ↦ ⟪c, (Ring.inverse (X.adjoint ∘ₗ Ring.inverse S ∘ₗ X) ∘ₗ X.adjoint ∘ₗ
            Ring.inverse S) (X β + ε ω)⟫; P] ↔
      b = Ring.inverse S (X (Ring.inverse (X.adjoint ∘ₗ Ring.inverse S ∘ₗ X) c)) ∧ t = 0 := by
  obtain ⟨ht, -⟩ := h.eq_zero_and_adjoint_eq_of_forall_integral_add_const hunb
  by_cases hX : Function.Injective X
  · have hid := h.variance_inner_add_const_eq_variance_inner_comp_adjoint_comp_add
      (Ring.inverse_mul_cancel S ((LinearMap.isUnit_iff_ker_eq_bot S).mpr
        (LinearMap.ker_eq_bot.mpr hS)))
      (Ring.inverse_mul_cancel _
        ((h.isPositive.isUnit_adjoint_comp_ringInverse_comp_iff hS X).mpr hX)) hunb β
    rw [hid, add_eq_left, and_iff_left ht]
    exact ⟨fun h0 ↦ sub_eq_zero.mp (hS (by
        have h' := h.isPositive.apply_eq_zero_of_inner_map_self_eq_zero (by rwa [real_inner_comm])
        rw [h', map_zero])),
      fun hEq ↦ by rw [hEq, sub_self, map_zero, inner_zero_right]⟩
  · have hnot : ¬ IsUnit (X.adjoint ∘ₗ Ring.inverse S ∘ₗ X) :=
      fun hu ↦ hX ((h.isPositive.isUnit_adjoint_comp_ringInverse_comp_iff hS X).mp hu)
    simp only [Ring.inverse_non_unit _ hnot, LinearMap.zero_comp, LinearMap.zero_apply,
      inner_zero_right, ← Pi.zero_def, variance_zero, map_zero, ht, add_zero, and_true,
      h.variance_inner_add]
    exact ⟨fun h0 ↦ hS (by
        have h' := h.isPositive.apply_eq_zero_of_inner_map_self_eq_zero (by rwa [real_inner_comm])
        rw [h', map_zero]),
      fun hEq ↦ by rw [hEq, map_zero, inner_zero_right]⟩

/-- **Operator-level Aitken decomposition for the GLS estimator.** Any linear unbiased estimator
`B Y` of `β` (`B ∘ₗ X = id`) has covariance operator `T + (B - G) ∘ₗ S ∘ₗ (B - G)†` where
`G = T ∘ₗ X† ∘ₗ Sinv`. -/
theorem comp_of_comp_eq_id (h : IsCenteredWithCovariance ε S P) {Sinv : F →ₗ[ℝ] F}
    {T : E →ₗ[ℝ] E} (hSinv : Sinv ∘ₗ S = LinearMap.id)
    (hT : T ∘ₗ X.adjoint ∘ₗ Sinv ∘ₗ X = LinearMap.id) {B : F →ₗ[ℝ] E}
    (hBX : B ∘ₗ X = LinearMap.id) :
    IsCenteredWithCovariance (fun ω ↦ B (ε ω))
      (T + (B - T ∘ₗ X.adjoint ∘ₗ Sinv) ∘ₗ S ∘ₗ (B - T ∘ₗ X.adjoint ∘ₗ Sinv).adjoint) P := by
  have hcompl := h.isPositive.isCompl_map_orthogonal_of_injective
    (LinearMap.injective_of_comp_eq_id S Sinv hSinv) (LinearMap.range X)
  obtain ⟨hGQ, hEqOn, hGSG⟩ := gls_comp_projection_eq hSinv hT hBX hcompl
  simpa only [hGQ, hGSG] using h.comp_of_eqOn_projection hcompl hEqOn

/-- **Equality case of operator-level GLS optimality.** Under `Sinv ∘ₗ S = id`,
`T ∘ₗ X† ∘ₗ Sinv ∘ₗ X = id`, and `B ∘ₗ X = id`, `B ε` has covariance operator `T` iff
`B = T ∘ₗ X† ∘ₗ Sinv`. -/
theorem comp_iff_of_comp_eq_id (h : IsCenteredWithCovariance ε S P) {Sinv : F →ₗ[ℝ] F}
    {T : E →ₗ[ℝ] E} (hSinv : Sinv ∘ₗ S = LinearMap.id)
    (hT : T ∘ₗ X.adjoint ∘ₗ Sinv ∘ₗ X = LinearMap.id) {B : F →ₗ[ℝ] E}
    (hBX : B ∘ₗ X = LinearMap.id) :
    IsCenteredWithCovariance (fun ω ↦ B (ε ω)) T P ↔ B = T ∘ₗ X.adjoint ∘ₗ Sinv := by
  have hcompl := h.isPositive.isCompl_map_orthogonal_of_injective
    (LinearMap.injective_of_comp_eq_id S Sinv hSinv) (LinearMap.range X)
  obtain ⟨hGQ, hEqOn, hGSG⟩ := gls_comp_projection_eq hSinv hT hBX hcompl
  simpa only [hGQ, hGSG] using h.comp_iff_of_eqOn_projection hcompl hEqOn

end DesignGLS

end TauCeti.IsCenteredWithCovariance

/-! ### Worked checks and sharpness examples -/

section Sharpness

private def diag2 (d₀ d₁ : ℝ) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![d₀ * x 0, d₁ * x 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

private theorem inner_diag2 (d₀ d₁ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, diag2 d₀ d₁ y⟫ = d₀ * x 0 * y 0 + d₁ * x 1 * y 1 := by
  simp [diag2, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]; ring

private theorem diag2_isPositive {d₀ d₁ : ℝ} (h₀ : 0 ≤ d₀) (h₁ : 0 ≤ d₁) :
    (diag2 d₀ d₁).IsPositive :=
  ⟨fun x y ↦ by rw [real_inner_comm, inner_diag2, inner_diag2]; ring, fun x ↦ by
    rw [RCLike.re_to_real, real_inner_comm, inner_diag2]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]⟩

private def constLine2 : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℝ {WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ)}

private theorem mem_constLine2_iff (x : EuclideanSpace ℝ (Fin 2)) : x ∈ constLine2 ↔ x 0 = x 1 := by
  rw [constLine2, Submodule.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ ⟨x 0, by ext i; fin_cases i <;> simp [h]⟩⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
  simp at h0 h1
  linarith

private theorem mem_constLine2_orthogonal_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ constLine2ᗮ ↔ x 0 + x 1 = 0 := by
  rw [constLine2, Submodule.mem_orthogonal_singleton_iff_inner_left]
  simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]

private theorem diag2_one_zero_not_injective : ¬ Function.Injective (diag2 1 0) := fun hinj ↦ by
  have h0 : diag2 1 0 (WithLp.toLp 2 ![0, 1]) = 0 := by ext i; fin_cases i <;> simp [diag2]
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (hinj (h0.trans (map_zero _).symm))
  norm_num at h1

/-- Worked check: `S = diag(1, 4)` on `ℝ²`, `L = span{(1, 1)}`, `b₀ = Q† (1/2, 1/2) = (4/5, 1/5)`,
`Q ≠ P_L`, and `⟪b₀, S b₀⟫ = 4/5`, `⟪a - b₀, S (a - b₀)⟫ = 9/20`. -/
example :
    let S := diag2 1 4; let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let b₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 / 5, 1 / 5]
    ∃ hcompl : IsCompl constLine2 (Submodule.map S constLine2ᗮ),
      (constLine2.projection (Submodule.map S constLine2ᗮ) hcompl).adjoint a = b₀ ∧
        constLine2.projection (Submodule.map S constLine2ᗮ) hcompl ≠
          constLine2.starProjection.toLinearMap ∧
        ⟪b₀, S b₀⟫ = 4 / 5 ∧ ⟪a - b₀, S (a - b₀)⟫ = 9 / 20 := by
  intro S a b₀
  have hS := diag2_isPositive (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 4)
  have hcompl := hS.isCompl_map_orthogonal_of_injective (fun x y hxy ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hxy
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hxy
    ext i; fin_cases i <;> simp [diag2] at h0 h1 ⊢ <;> linarith) constLine2
  refine ⟨hcompl, ((hS.isSymmetric.sub_mem_orthogonal_and_apply_mem_iff_eq_adjoint_projection
      hcompl a b₀).mp
    ⟨by rw [mem_constLine2_orthogonal_iff]; norm_num [b₀, a],
     by rw [mem_constLine2_iff]; norm_num [S, diag2, b₀]⟩).symm, ?_,
    by simp only [S, inner_diag2, b₀]; norm_num,
    by simp only [S, inner_diag2, a, b₀, PiLp.sub_apply]; norm_num⟩
  rw [ne_eq, hS.isSymmetric.projection_eq_starProjection_iff_mem_invtSubmodule hcompl,
    Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  intro hinv
  have hbad := (mem_constLine2_iff _).mp
    (hinv _ ((mem_constLine2_iff (WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ))).mpr (by norm_num)))
  norm_num [S, diag2] at hbad

/-- Singular covariance check (`Disjoint Lᗮ S.ker` without invertibility): `S = diag(1, 0)` on `ℝ²`
and `L = span{(1, 1)}` give `IsCompl L (S (Lᗮ))` with `Q† (1/2, 1/2) = (0, 1)` and variance `0`. -/
example :
    let S := diag2 1 0; let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let b₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    ¬ Function.Injective S ∧ ∃ hcompl : IsCompl constLine2 (Submodule.map S constLine2ᗮ),
      (constLine2.projection (Submodule.map S constLine2ᗮ) hcompl).adjoint a = b₀ ∧
        ⟪b₀, S b₀⟫ = 0 := by
  intro S a b₀
  have hS := diag2_isPositive (by norm_num : (0 : ℝ) ≤ 1) le_rfl
  have hcompl := (hS.isCompl_map_orthogonal_iff constLine2).mpr <| by
    rw [Submodule.disjoint_def]; intro x hxL hxS; rw [mem_constLine2_orthogonal_iff] at hxL
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (LinearMap.mem_ker.mp hxS)
    simp [diag2] at h0; ext i; fin_cases i <;> simp <;> linarith
  exact ⟨diag2_one_zero_not_injective, hcompl,
    ((hS.isSymmetric.sub_mem_orthogonal_and_apply_mem_iff_eq_adjoint_projection hcompl a b₀).mp
      ⟨by rw [mem_constLine2_orthogonal_iff]; norm_num [b₀, a],
       by rw [mem_constLine2_iff]; norm_num [S, diag2, b₀]⟩).symm,
    by simp only [S, inner_diag2, b₀]; norm_num⟩

/-- Sharpness of `Disjoint Lᗮ S.ker` (`S = 0`), `S.IsPositive` (indefinite bijective
`S = diag(1, -1)`), and `Function.Injective X` (rank-1 `X = diag(1, 0)` with `S = id`). -/
example :
    (¬ IsCompl (⊥ : Submodule ℝ ℝ) (Submodule.map (0 : ℝ →ₗ[ℝ] ℝ) (⊥ : Submodule ℝ ℝ)ᗮ)) ∧
      ((diag2 1 (-1)).IsSymmetric ∧ Function.Bijective (diag2 1 (-1)) ∧
        ¬ IsCompl constLine2 (Submodule.map (diag2 1 (-1)) constLine2ᗮ)) ∧
      ¬ IsUnit ((diag2 1 0).adjoint ∘ₗ Ring.inverse (LinearMap.id : _ →ₗ[ℝ] _) ∘ₗ diag2 1 0) := by
  refine ⟨fun hc ↦ ?_, ⟨fun x y ↦ by rw [real_inner_comm, inner_diag2, inner_diag2]; ring,
    Function.bijective_iff_has_inverse.mpr ⟨diag2 1 (-1),
      fun x ↦ by ext i; fin_cases i <;> simp [diag2],
      fun x ↦ by ext i; fin_cases i <;> simp [diag2]⟩, fun hc ↦ ?_⟩, ?_⟩
  · have h1 : (1 : ℝ) ∈ (⊥ : Submodule ℝ ℝ) :=
      (show (⊥ : Submodule ℝ ℝ) ⊔ Submodule.map (0 : ℝ →ₗ[ℝ] ℝ) (⊥ : Submodule ℝ ℝ)ᗮ = ⊥ by simp) ▸
        hc.codisjoint.eq_top ▸ Submodule.mem_top
    simp at h1
  · have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) <|
      Submodule.disjoint_def.mp hc.disjoint (WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ))
        ((mem_constLine2_iff _).mpr (by norm_num))
        ⟨WithLp.toLp 2 (![1, -1] : Fin 2 → ℝ), (mem_constLine2_orthogonal_iff _).mpr (by norm_num),
          by ext i; fin_cases i <;> simp [diag2]⟩
    norm_num at hc0
  · rw [(LinearMap.isPositive_id (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2)))
      |>.isUnit_adjoint_comp_ringInverse_comp_iff Function.injective_id (diag2 1 0)]
    exact diag2_one_zero_not_injective

end Sharpness
