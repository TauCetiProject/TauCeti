/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projection
public import TauCeti.Statistics.LinearModel.Aitken
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.InnerProductSpace.Positive.OrthogonalTranslate
import TauCeti.LinearAlgebra.Projection

/-!
# Generalized least squares and the Aitken oblique projection

For a subspace `L` of a finite-dimensional inner product space `F` and a positive endomorphism
`S : F →ₗ[𝕜] F` (the covariance operator of the centred error `ε` in `Y = μ + ε`, `μ ∈ L`), this
file develops the oblique projection `Q` onto `L` along `S (Lᗮ)` and generalized least squares.

## Main results

* **Oblique projection `Q`.** `L` and `S (Lᗮ)` are disjoint for every positive `S`
  (`LinearMap.IsPositive.disjoint_map_orthogonal`), and complementary iff `Disjoint Lᗮ S.ker`
  (`LinearMap.IsPositive.isCompl_map_orthogonal_iff`). Setting
  `Q = L.projection (Submodule.map S Lᗮ) h`, `Q ∘ₗ S = S ∘ₗ Q†`
  (`LinearMap.IsSymmetric.projection_comp_eq_comp_adjoint_projection`), `b₀ = Q† a` uniquely solves
  `b₀ - a ∈ Lᗮ ∧ S b₀ ∈ L`
  (`LinearMap.IsPositive.sub_mem_orthogonal_and_apply_mem_iff_eq_adjoint_projection`), and
  `Q = L.starProjection` iff `L ∈ Module.End.invtSubmodule S`
  (`LinearMap.IsSymmetric.projection_eq_starProjection_iff_mem_invtSubmodule`).
* **`S⁻¹`-orthogonality and minimization.** For `Sinv ∘ₗ S = id`, `Q` is the
  `⟪·, Sinv ·⟫`-orthogonal projection onto `L` (`LinearMap.IsSymmetric.inner_projection_apply_eq`,
  `LinearMap.eq_projection_iff_mem_and_forall_inner_apply_sub_eq_zero`), satisfies weighted
  Pythagoras (`LinearMap.IsPositive.inner_sub_apply_sub_eq_add`), and over `ℝ` uniquely minimizes
  `m ↦ ⟪y - m, Sinv (y - m)⟫` on `L` (`LinearMap.IsPositive.isLeast_image_inner_sub_apply_sub`,
  `LinearMap.IsPositive.existsUnique_min_inner_sub_apply_sub`).
* **Design formulas and BLUE optimality.** `X† S⁻¹ X` is invertible iff `X` is injective
  (`LinearMap.IsPositive.isUnit_adjoint_comp_ringInverse_comp_iff`), GLS minimizers solve
  `X† Sinv X b = X† Sinv y` (`LinearMap.IsPositive.forall_inner_sub_apply_le_iff_adjoint_apply`),
  and for injective `X`, `Q = X (X† S⁻¹ X)⁻¹ X† S⁻¹`
  (`LinearMap.IsPositive.projection_range_eq_ringInverse`). Under `IsCompl L (Submodule.map S Lᗮ)`,
  `⟪a, Q Y⟫` is the unique affine BLUE of `⟪a, μ⟫`
  (`TauCeti.IsCenteredWithCovariance.variance_inner_eq_variance_inner_projection_add`,
  `TauCeti.IsCenteredWithCovariance.comp_of_eqOn_projection`). For injective `X` and `S`,
  `(X† S⁻¹ X)⁻¹ X† S⁻¹ Y` is unbiased for `β` with covariance `(X† S⁻¹ X)⁻¹` and is the unique
  BLUE of every `⟪c, β⟫` (`TauCeti.IsCenteredWithCovariance.gls_sub`,
  `TauCeti.IsCenteredWithCovariance.integral_gls`,
  `TauCeti.IsCenteredWithCovariance.variance_inner_gls_le_of_forall_integral_add_const`).

## References

* A. C. Aitken, *On least squares and linear combination of observations*, Proceedings of the
  Royal Society of Edinburgh 55 (1935), 42–48.
* C. R. Shalizi, *The Truth About Linear Regression*, draft of 20 October 2025, Sections 21.3 and
  21.6.1, pp. 363–364 and 376–377.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Module
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Positive inverses and weighted Gram operators -/

namespace LinearMap

section PositiveInverse

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

private theorem comp_eq_id_symm [FiniteDimensional 𝕜 F] {A B : F →ₗ[𝕜] F}
    (h : A ∘ₗ B = LinearMap.id) : B ∘ₗ A = LinearMap.id := by
  have hsurj := LinearMap.injective_iff_surjective.mp (LinearMap.injective_of_comp_eq_id B A h)
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := hsurj y
  simpa only [comp_apply, id_apply] using congrArg B (LinearMap.congr_fun h x)

private theorem ringInverse_comp_self [FiniteDimensional 𝕜 F] {S : F →ₗ[𝕜] F}
    (hS : Function.Injective S) : Ring.inverse S ∘ₗ S = LinearMap.id :=
  Ring.inverse_mul_cancel S ((LinearMap.isUnit_iff_ker_eq_bot S).mpr (LinearMap.ker_eq_bot.mpr hS))

/-- Any left inverse of a positive endomorphism on a finite-dimensional inner product space is
positive. -/
theorem IsPositive.isPositive_of_comp_eq_id [FiniteDimensional 𝕜 F] {S Sinv : F →ₗ[𝕜] F}
    (hS : S.IsPositive) (hSinv : Sinv ∘ₗ S = LinearMap.id) : Sinv.IsPositive := by
  have hS_Sinv (x : F) : S (Sinv x) = x := LinearMap.congr_fun (comp_eq_id_symm hSinv) x
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · nth_rw 1 [← hS_Sinv y]; rw [← hS.isSymmetric (Sinv x) (Sinv y), hS_Sinv x]
  · rw [← RCLike.conj_re, inner_conj_symm]; nth_rw 1 [← hS_Sinv x]
    exact hS.re_inner_nonneg_left (Sinv x)

/-- The `Ring.inverse` of a positive injective endomorphism is positive. -/
theorem IsPositive.isPositive_ringInverse [FiniteDimensional 𝕜 F] {S : F →ₗ[𝕜] F}
    (hS : S.IsPositive) (hS_inj : Function.Injective S) : (Ring.inverse S).IsPositive :=
  hS.isPositive_of_comp_eq_id (ringInverse_comp_self hS_inj)

/-- Conjugating a positive operator `W` by `X` yields a positive operator `X† ∘ₗ W ∘ₗ X`. -/
theorem IsPositive.adjoint_comp_comp [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    {W : F →ₗ[𝕜] F} (hW : W.IsPositive) (X : E →ₗ[𝕜] F) : (X.adjoint ∘ₗ W ∘ₗ X).IsPositive :=
  ⟨fun u v ↦ by
    simp only [comp_apply, adjoint_inner_left, adjoint_inner_right]; exact hW.isSymmetric _ _,
   fun u ↦ by simp only [comp_apply, adjoint_inner_left]; exact hW.re_inner_nonneg_left (X u)⟩

/-- For positive injective `W`, the weighted Gram operator `X† ∘ₗ W ∘ₗ X` has kernel `ker X`. -/
theorem IsPositive.ker_adjoint_comp_comp [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    {W : F →ₗ[𝕜] F} (hW : W.IsPositive) (hW_inj : Function.Injective W) (X : E →ₗ[𝕜] F) :
    LinearMap.ker (X.adjoint ∘ₗ W ∘ₗ X) = LinearMap.ker X := by
  ext x; simp only [mem_ker, comp_apply]
  refine ⟨fun hx ↦ hW_inj (by
    have h0 : ⟪W (X x), X x⟫_𝕜 = 0 := by rw [← adjoint_inner_left, hx, inner_zero_left]
    rw [hW.apply_eq_zero_of_inner_map_self_eq_zero h0, map_zero]),
    fun hx ↦ by rw [hx, map_zero, map_zero]⟩

/-- For positive injective `S`, `X† ∘ₗ S⁻¹ ∘ₗ X` is a unit in `Module.End 𝕜 E` iff `X` is
injective. -/
theorem IsPositive.isUnit_adjoint_comp_ringInverse_comp_iff [FiniteDimensional 𝕜 E]
    [FiniteDimensional 𝕜 F] {S : F →ₗ[𝕜] F} (hS : S.IsPositive) (hS_inj : Function.Injective S)
    (X : E →ₗ[𝕜] F) :
    IsUnit (X.adjoint ∘ₗ Ring.inverse S ∘ₗ X) ↔ Function.Injective X := by
  rw [LinearMap.isUnit_iff_ker_eq_bot,
    (hS.isPositive_ringInverse hS_inj).ker_adjoint_comp_comp
      (LinearMap.injective_of_comp_eq_id (Ring.inverse S) S
        (comp_eq_id_symm (ringInverse_comp_self hS_inj))) X, ker_eq_bot]

end PositiveInverse

/-! ### Complementarity and the Aitken oblique projection -/

section ObliqueProjection

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

private theorem sub_projection_mem {L q : Submodule 𝕜 F} (h : IsCompl L q) (y : F) :
    y - L.projection q h y ∈ q := by
  have hker : y - L.projection q h y ∈ LinearMap.ker (L.projection q h) := by
    rw [LinearMap.mem_ker, map_sub, Submodule.projection_projection h y, sub_self]
  rwa [Submodule.ker_projection h] at hker

/-- For any positive operator `S` and any subspace `L`, `L` and `S (Lᗮ)` are disjoint. No
finite-dimensionality or invertibility of `S` is required. -/
theorem IsPositive.disjoint_map_orthogonal {S : F →ₗ[𝕜] F} (hS : S.IsPositive)
    (L : Submodule 𝕜 F) : Disjoint L (Submodule.map S Lᗮ) := by
  rw [Submodule.disjoint_def]
  rintro x hxL ⟨v, hv, rfl⟩
  exact hS.apply_eq_zero_of_inner_map_self_eq_zero (Submodule.inner_right_of_mem_orthogonal hxL hv)

/-- For positive `S` on a finite-dimensional inner product space, `L` and `S (Lᗮ)` are
complementary iff `Lᗮ` meets `ker S` only in zero. -/
theorem IsPositive.isCompl_map_orthogonal_iff [FiniteDimensional 𝕜 F] {S : F →ₗ[𝕜] F}
    (hS : S.IsPositive) (L : Submodule 𝕜 F) :
    IsCompl L (Submodule.map S Lᗮ) ↔ Disjoint Lᗮ S.ker := by
  have hdisj := hS.disjoint_map_orthogonal L
  have hdom := LinearMap.finrank_range_add_finrank_ker (S.domRestrict Lᗮ)
  rw [show LinearMap.range (S.domRestrict Lᗮ) = Submodule.map S Lᗮ by
        ext y; simp [Submodule.mem_map],
      show LinearMap.ker (S.domRestrict Lᗮ) = S.ker.comap Lᗮ.subtype by ext ⟨x, _⟩; simp] at hdom
  have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq L (Submodule.map S Lᗮ)
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hdim_sum
  have horth := L.finrank_add_finrank_orthogonal
  have hker_zero : Module.finrank 𝕜 (S.ker.comap Lᗮ.subtype) = 0 ↔ Disjoint Lᗮ S.ker := by
    rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff, Submodule.disjoint_def]
    exact ⟨fun h x hxL hxS ↦ congrArg Subtype.val (h ⟨x, hxL⟩ hxS),
      fun h ⟨x, hxL⟩ hxS ↦ Subtype.ext (h x hxL hxS)⟩
  rw [isCompl_iff, and_iff_right hdisj, codisjoint_iff, ← hker_zero,
    show L ⊔ Submodule.map S Lᗮ = ⊤ ↔ Module.finrank 𝕜 ↥(L ⊔ Submodule.map S Lᗮ) =
      Module.finrank 𝕜 F from ⟨fun h ↦ by rw [h, finrank_top], Submodule.eq_top_of_finrank_eq⟩]
  omega

/-- For positive injective `S` on a finite-dimensional space, `L` and `S (Lᗮ)` are complementary. -/
theorem IsPositive.isCompl_map_orthogonal_of_injective [FiniteDimensional 𝕜 F] {S : F →ₗ[𝕜] F}
    (hS : S.IsPositive) (hS_inj : Function.Injective S) (L : Submodule 𝕜 F) :
    IsCompl L (Submodule.map S Lᗮ) :=
  (hS.isCompl_map_orthogonal_iff L).mpr
    (by rw [LinearMap.ker_eq_bot.mpr hS_inj]; exact disjoint_bot_right)

variable [FiniteDimensional 𝕜 F]

/-- For any projection `Q` onto `L` along a complement `q`, `Q† a - a ∈ Lᗮ`. -/
theorem adjoint_projection_sub_mem_orthogonal {L q : Submodule 𝕜 F} (h : IsCompl L q) (a : F) :
    (L.projection q h).adjoint a - a ∈ Lᗮ := by
  rw [Submodule.mem_orthogonal]; intro m hm
  rw [inner_sub_right, adjoint_inner_right, Submodule.projection_apply_of_mem_left h hm, sub_self]

/-- For symmetric `S` and `Q` the projection onto `L` along `S (Lᗮ)`, `S (Q† a) ∈ L`. -/
theorem IsSymmetric.apply_adjoint_projection_mem {S : F →ₗ[𝕜] F} (hS : S.IsSymmetric)
    {L : Submodule 𝕜 F} (h : IsCompl L (Submodule.map S Lᗮ)) (a : F) :
    S ((L.projection (Submodule.map S Lᗮ) h).adjoint a) ∈ L := by
  set Q := L.projection (Submodule.map S Lᗮ) h
  suffices S (Q.adjoint a) ∈ Lᗮᗮ by rwa [L.orthogonal_orthogonal] at this
  rw [Submodule.mem_orthogonal]; intro v hv
  rw [← hS v, adjoint_inner_right,
    Submodule.projection_apply_of_mem_right h (Submodule.mem_map_of_mem hv), inner_zero_left]

/-- **Intertwining identity `Q S = S Q†`.** For symmetric `S` and `Q` the projection onto `L` along
`S (Lᗮ)`, `Q ∘ₗ S = S ∘ₗ Q†`. -/
theorem IsSymmetric.projection_comp_eq_comp_adjoint_projection {S : F →ₗ[𝕜] F}
    (hS : S.IsSymmetric) {L : Submodule 𝕜 F} (h : IsCompl L (Submodule.map S Lᗮ)) :
    L.projection (Submodule.map S Lᗮ) h ∘ₗ S =
      S ∘ₗ (L.projection (Submodule.map S Lᗮ) h).adjoint := by
  set Q := L.projection (Submodule.map S Lᗮ) h
  refine LinearMap.ext fun w ↦ ext_inner_left 𝕜 fun a ↦ ?_
  have h1' := sub_eq_zero.mp <| (inner_sub_left _ _ _).symm.trans <|
    Submodule.inner_left_of_mem_orthogonal (hS.apply_adjoint_projection_mem h w)
      (adjoint_projection_sub_mem_orthogonal h a)
  have h2' := sub_eq_zero.mp <| (inner_sub_right _ _ _).symm.trans <|
    Submodule.inner_right_of_mem_orthogonal (hS.apply_adjoint_projection_mem h a)
      (adjoint_projection_sub_mem_orthogonal h w)
  rw [comp_apply, ← adjoint_inner_left, ← hS (Q.adjoint a) w, ← h2', hS (Q.adjoint a), h1',
    comp_apply]

/-- **Identification of the Aitken vector `b₀ = Q† a`.** For positive `S` and `Q` the projection
onto `L` along `S (Lᗮ)`, `b - a ∈ Lᗮ ∧ S b ∈ L` iff `b = Q† a`. -/
theorem IsPositive.sub_mem_orthogonal_and_apply_mem_iff_eq_adjoint_projection {S : F →ₗ[𝕜] F}
    (hS : S.IsPositive) {L : Submodule 𝕜 F} (h : IsCompl L (Submodule.map S Lᗮ)) (a b : F) :
    (b - a ∈ Lᗮ ∧ S b ∈ L) ↔ b = (L.projection (Submodule.map S Lᗮ) h).adjoint a := by
  have hQ₁ := adjoint_projection_sub_mem_orthogonal h a
  have hQ₂ := hS.isSymmetric.apply_adjoint_projection_mem h a
  refine ⟨fun ⟨hb₁, hb₂⟩ ↦ ?_, fun hb ↦ hb ▸ ⟨hQ₁, hQ₂⟩⟩
  obtain ⟨_, -, huniq⟩ := hS.existsUnique_sub_mem_orthogonal_apply_mem
    ((hS.isCompl_map_orthogonal_iff L).mp h) a
  exact (huniq b ⟨hb₁, hb₂⟩).trans (huniq _ ⟨hQ₁, hQ₂⟩).symm

/-- **When GLS coincides with OLS.** For symmetric `S` and `Q` the projection onto `L` along
`S (Lᗮ)`, `Q = P_L` iff `S` maps `L` into `L`. -/
theorem IsSymmetric.projection_eq_starProjection_iff_mem_invtSubmodule {S : F →ₗ[𝕜] F}
    (hS : S.IsSymmetric) {L : Submodule 𝕜 F} (h : IsCompl L (Submodule.map S Lᗮ)) :
    L.projection (Submodule.map S Lᗮ) h = L.starProjection.toLinearMap ↔
      L ∈ Module.End.invtSubmodule S := by
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  refine ⟨fun hQ m hm ↦ ?_, fun hinv ↦ LinearMap.ext fun y ↦ ?_⟩
  · suffices S m ∈ Lᗮᗮ by rwa [L.orthogonal_orthogonal] at this
    rw [Submodule.mem_orthogonal]; intro v hv; rw [← hS v m]
    exact Submodule.inner_left_of_mem_orthogonal hm (L.starProjection_apply_eq_zero_iff.mp <| by
      simpa [hQ] using Submodule.projection_apply_of_mem_right h (Submodule.mem_map_of_mem hv))
  · refine (L.eq_starProjection_of_mem_orthogonal (Submodule.projection_apply_mem h y) ?_).symm
    rcases sub_projection_mem h y with ⟨v, hv, hEq⟩
    rw [← hEq, Submodule.mem_orthogonal]; intro m hm; rw [← hS m v]
    exact Submodule.inner_right_of_mem_orthogonal (hinv m hm) hv

/-- For `S = c • id`, the oblique projection onto `L` along `S (Lᗮ)` is `L.starProjection`. -/
theorem projection_smul_id_eq_starProjection {c : 𝕜} (L : Submodule 𝕜 F)
    (h : IsCompl L (Submodule.map (c • LinearMap.id) Lᗮ)) :
    L.projection (Submodule.map (c • LinearMap.id) Lᗮ) h = L.starProjection.toLinearMap := by
  refine LinearMap.ext fun y ↦ ?_
  rcases sub_projection_mem h y with ⟨v, hv, hEq⟩
  exact (L.eq_starProjection_of_mem_orthogonal
    (Submodule.projection_apply_mem h y) (hEq ▸ Lᗮ.smul_mem c hv)).symm

end ObliqueProjection

/-! ### `S⁻¹`-orthogonality and weighted quadratic minimization -/

section WeightedProjection

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [FiniteDimensional 𝕜 F]

/-- If `S` is symmetric with left inverse `Sinv`, then `Sinv ∘ₗ Q = Q† ∘ₗ Sinv`. -/
theorem IsSymmetric.comp_projection_eq_adjoint_projection_comp {S Sinv : F →ₗ[𝕜] F}
    (hS : S.IsSymmetric) (hSinv : Sinv ∘ₗ S = LinearMap.id) {L : Submodule 𝕜 F}
    (h : IsCompl L (Submodule.map S Lᗮ)) :
    Sinv ∘ₗ L.projection (Submodule.map S Lᗮ) h =
      (L.projection (Submodule.map S Lᗮ) h).adjoint ∘ₗ Sinv := by
  calc
    Sinv ∘ₗ L.projection (Submodule.map S Lᗮ) h
        = Sinv ∘ₗ (L.projection (Submodule.map S Lᗮ) h ∘ₗ S) ∘ₗ Sinv := by
            simp only [comp_assoc, comp_eq_id_symm hSinv, comp_id]
    _ = (L.projection (Submodule.map S Lᗮ) h).adjoint ∘ₗ Sinv := by
          rw [hS.projection_comp_eq_comp_adjoint_projection h, ← comp_assoc, ← comp_assoc,
            hSinv, id_comp]

/-- `Q` is self-adjoint for the weighted inner product `(u, v) ↦ ⟪u, Sinv v⟫`. -/
theorem IsSymmetric.inner_projection_apply_eq {S Sinv : F →ₗ[𝕜] F} (hS : S.IsSymmetric)
    (hSinv : Sinv ∘ₗ S = LinearMap.id) {L : Submodule 𝕜 F} (h : IsCompl L (Submodule.map S Lᗮ))
    (u v : F) :
    ⟪L.projection (Submodule.map S Lᗮ) h u, Sinv v⟫_𝕜 =
      ⟪u, Sinv (L.projection (Submodule.map S Lᗮ) h v)⟫_𝕜 := by
  rw [← adjoint_inner_right, ← comp_apply, ← hS.comp_projection_eq_adjoint_projection_comp hSinv h,
    comp_apply]

/-- **Characterization of `Q` as the `S⁻¹`-orthogonal projection onto `L`.** `m₀ = Q y` iff
`m₀ ∈ L` and `y - m₀` is `S⁻¹`-orthogonal to every vector in `L`. -/
theorem eq_projection_iff_mem_and_forall_inner_apply_sub_eq_zero {S Sinv : F →ₗ[𝕜] F}
    (hSinv : Sinv ∘ₗ S = LinearMap.id) {L : Submodule 𝕜 F} (h : IsCompl L (Submodule.map S Lᗮ))
    (y m₀ : F) :
    m₀ = L.projection (Submodule.map S Lᗮ) h y ↔
      m₀ ∈ L ∧ ∀ m ∈ L, ⟪m, Sinv (y - m₀)⟫_𝕜 = 0 := by
  refine ⟨fun hm₀ ↦ ?_, fun ⟨hm₀, horth⟩ ↦ ?_⟩
  · subst hm₀; refine ⟨Submodule.projection_apply_mem h y, fun m hm ↦ ?_⟩
    rcases sub_projection_mem h y with ⟨v, hv, hEq⟩
    rw [← hEq, ← comp_apply, hSinv, id_apply]
    exact Submodule.inner_right_of_mem_orthogonal hm hv
  · exact (Submodule.projection_apply_eq_of_mem_of_sub_mem h hm₀
      ⟨Sinv (y - m₀), (Submodule.mem_orthogonal L _).mpr horth,
        LinearMap.congr_fun (comp_eq_id_symm hSinv) (y - m₀)⟩).symm

/-- **Weighted Pythagorean decomposition for `Q`.** For every `y : F` and `m ∈ L`,
`⟪y - m, Sinv (y - m)⟫ = ⟪y - Q y, Sinv (y - Q y)⟫ + ⟪Q y - m, Sinv (Q y - m)⟫`. -/
theorem IsPositive.inner_sub_apply_sub_eq_add {S Sinv : F →ₗ[𝕜] F} (hS : S.IsPositive)
    (hSinv : Sinv ∘ₗ S = LinearMap.id) {L : Submodule 𝕜 F} (h : IsCompl L (Submodule.map S Lᗮ))
    (y : F) {m : F} (hm : m ∈ L) :
    ⟪y - m, Sinv (y - m)⟫_𝕜 =
      ⟪y - L.projection (Submodule.map S Lᗮ) h y,
          Sinv (y - L.projection (Submodule.map S Lᗮ) h y)⟫_𝕜 +
        ⟪L.projection (Submodule.map S Lᗮ) h y - m,
          Sinv (L.projection (Submodule.map S Lᗮ) h y - m)⟫_𝕜 := by
  set Qy := L.projection (Submodule.map S Lᗮ) h y
  have h1 : ⟪Qy - m, Sinv (y - Qy)⟫_𝕜 = 0 :=
    ((eq_projection_iff_mem_and_forall_inner_apply_sub_eq_zero hSinv h y Qy).mp rfl).right _
      (L.sub_mem (Submodule.projection_apply_mem h y) hm)
  have h2 : ⟪y - Qy, Sinv (Qy - m)⟫_𝕜 = 0 := by
    rw [← (hS.isPositive_of_comp_eq_id hSinv).isSymmetric, ← inner_conj_symm, h1, map_zero]
  rw [show y - m = (y - Qy) + (Qy - m) by abel, map_add, inner_add_left, inner_add_right,
    inner_add_right, h1, h2, add_zero, zero_add]

end WeightedProjection

section WeightedMinimization

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Over `ℝ`, `Q y` achieves the least value of `m ↦ ⟪y - m, Sinv (y - m)⟫` on `L`. -/
theorem IsPositive.isLeast_image_inner_sub_apply_sub {S Sinv : F →ₗ[ℝ] F} (hS : S.IsPositive)
    (hSinv : Sinv ∘ₗ S = LinearMap.id) {L : Submodule ℝ F} (h : IsCompl L (Submodule.map S Lᗮ))
    (y : F) :
    IsLeast ((fun m : F ↦ ⟪y - m, Sinv (y - m)⟫) '' (L : Set F))
      ⟪y - L.projection (Submodule.map S Lᗮ) h y,
        Sinv (y - L.projection (Submodule.map S Lᗮ) h y)⟫ := by
  refine ⟨⟨L.projection (Submodule.map S Lᗮ) h y, Submodule.projection_apply_mem h y, rfl⟩, ?_⟩
  rintro _ ⟨m, hm, rfl⟩; dsimp only; rw [hS.inner_sub_apply_sub_eq_add hSinv h y hm]
  exact le_add_of_nonneg_right ((hS.isPositive_of_comp_eq_id hSinv).inner_nonneg_right _)

/-- **Unique minimizer characterization.** A point `m ∈ L` achieves at most the weighted squared
distance of `Q y` iff `m = Q y`. -/
theorem IsPositive.inner_sub_apply_sub_le_iff_eq_projection {S Sinv : F →ₗ[ℝ] F}
    (hS : S.IsPositive) (hSinv : Sinv ∘ₗ S = LinearMap.id) {L : Submodule ℝ F}
    (h : IsCompl L (Submodule.map S Lᗮ)) (y : F) {m : F} (hm : m ∈ L) :
    ⟪y - m, Sinv (y - m)⟫ ≤
      ⟪y - L.projection (Submodule.map S Lᗮ) h y,
          Sinv (y - L.projection (Submodule.map S Lᗮ) h y)⟫ ↔
      m = L.projection (Submodule.map S Lᗮ) h y := by
  have hpos := hS.isPositive_of_comp_eq_id hSinv
  refine ⟨fun hle ↦ ?_, fun hEq ↦ hEq ▸ le_rfl⟩
  rw [hS.inner_sub_apply_sub_eq_add hSinv h y hm] at hle
  have h0 : ⟪Sinv (L.projection (Submodule.map S Lᗮ) h y - m),
      L.projection (Submodule.map S Lᗮ) h y - m⟫ = 0 := by
    rw [real_inner_comm]; exact le_antisymm (by linarith) (hpos.inner_nonneg_right _)
  exact (sub_eq_zero.mp (LinearMap.injective_of_comp_eq_id Sinv S (comp_eq_id_symm hSinv) (by
    rw [hpos.apply_eq_zero_of_inner_map_self_eq_zero h0, map_zero]))).symm

/-- `Q y` is the unique minimizer of `m ↦ ⟪y - m, Sinv (y - m)⟫` over `m ∈ L`. -/
theorem IsPositive.existsUnique_min_inner_sub_apply_sub {S Sinv : F →ₗ[ℝ] F} (hS : S.IsPositive)
    (hSinv : Sinv ∘ₗ S = LinearMap.id) {L : Submodule ℝ F} (h : IsCompl L (Submodule.map S Lᗮ))
    (y : F) :
    ∃! m : F, m ∈ L ∧ ∀ m' ∈ L, ⟪y - m, Sinv (y - m)⟫ ≤ ⟪y - m', Sinv (y - m')⟫ :=
  ⟨L.projection (Submodule.map S Lᗮ) h y,
    ⟨Submodule.projection_apply_mem h y, fun m' hm' ↦
      (hS.isLeast_image_inner_sub_apply_sub hSinv h y).right ⟨m', hm', rfl⟩⟩,
    fun _ ⟨hm, hmin⟩ ↦ (hS.inner_sub_apply_sub_le_iff_eq_projection hSinv h y hm).mp
      (hmin _ (Submodule.projection_apply_mem h y))⟩

end WeightedMinimization

/-! ### Explicit GLS design formulas and generalized normal equations -/

section DesignFormula

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **Explicit formula for the GLS oblique projection.** If `Sinv ∘ₗ S = id` and
`T ∘ₗ X† ∘ₗ Sinv ∘ₗ X = id`, then `Q = X ∘ₗ T ∘ₗ X† ∘ₗ Sinv`. -/
theorem projection_range_eq_of_comp_eq_id {X : E →ₗ[𝕜] F} {S Sinv : F →ₗ[𝕜] F} {T : E →ₗ[𝕜] E}
    (hSinv : Sinv ∘ₗ S = LinearMap.id) (hT : T ∘ₗ X.adjoint ∘ₗ Sinv ∘ₗ X = LinearMap.id)
    (h : IsCompl (LinearMap.range X) (Submodule.map S (LinearMap.range X)ᗮ)) :
    (LinearMap.range X).projection (Submodule.map S (LinearMap.range X)ᗮ) h =
      X ∘ₗ T ∘ₗ X.adjoint ∘ₗ Sinv := by
  refine LinearMap.ext fun y ↦ ?_
  set p := (X ∘ₗ T ∘ₗ X.adjoint ∘ₗ Sinv) y
  have horth : Sinv (y - p) ∈ (LinearMap.range X)ᗮ := by
    rw [LinearMap.orthogonal_range, LinearMap.mem_ker, map_sub, map_sub, sub_eq_zero]
    simpa only [comp_apply, id_apply, p] using
      (LinearMap.congr_fun (comp_eq_id_symm hT) (X.adjoint (Sinv y))).symm
  exact Submodule.projection_apply_eq_of_mem_of_sub_mem h ⟨(T ∘ₗ X.adjoint ∘ₗ Sinv) y, rfl⟩
    ⟨Sinv (y - p), horth, LinearMap.congr_fun (comp_eq_id_symm hSinv) (y - p)⟩

/-- **Adjoint of the explicit GLS projection.** For positive `S`, `Q† = Sinv ∘ₗ X ∘ₗ T ∘ₗ X†`. -/
theorem IsPositive.adjoint_projection_range_eq_of_comp_eq_id {X : E →ₗ[𝕜] F} {S Sinv : F →ₗ[𝕜] F}
    {T : E →ₗ[𝕜] E} (hS : S.IsPositive) (hSinv : Sinv ∘ₗ S = LinearMap.id)
    (hT : T ∘ₗ X.adjoint ∘ₗ Sinv ∘ₗ X = LinearMap.id)
    (h : IsCompl (LinearMap.range X) (Submodule.map S (LinearMap.range X)ᗮ)) :
    ((LinearMap.range X).projection (Submodule.map S (LinearMap.range X)ᗮ) h).adjoint =
      Sinv ∘ₗ X ∘ₗ T ∘ₗ X.adjoint := by
  have hSinv_pos := hS.isPositive_of_comp_eq_id hSinv
  have hT_pos := (hSinv_pos.adjoint_comp_comp X).isPositive_of_comp_eq_id hT
  rw [projection_range_eq_of_comp_eq_id hSinv hT h]
  simp only [adjoint_comp, adjoint_adjoint, hSinv_pos.isSymmetric.adjoint_eq,
    hT_pos.isSymmetric.adjoint_eq, comp_assoc]

/-- Canonical `Ring.inverse` formula `Q = X ∘ₗ (X† S⁻¹ X)⁻¹ ∘ₗ X† ∘ₗ S⁻¹`. -/
theorem IsPositive.projection_range_eq_ringInverse {X : E →ₗ[𝕜] F} {S : F →ₗ[𝕜] F}
    (hS : S.IsPositive) (hS_inj : Function.Injective S) (hX : Function.Injective X) :
    (LinearMap.range X).projection (Submodule.map S (LinearMap.range X)ᗮ)
        (hS.isCompl_map_orthogonal_of_injective hS_inj (LinearMap.range X)) =
      X ∘ₗ Ring.inverse (X.adjoint ∘ₗ Ring.inverse S ∘ₗ X) ∘ₗ X.adjoint ∘ₗ Ring.inverse S :=
  projection_range_eq_of_comp_eq_id (ringInverse_comp_self hS_inj)
    (Ring.inverse_mul_cancel _ ((hS.isUnit_adjoint_comp_ringInverse_comp_iff hS_inj X).mpr hX)) _

end DesignFormula

section DesignMinimization

/-- **GLS fitted value for a design of any rank.** Over any real vector space `E`, `b` minimizes
`b' ↦ ⟪y - X b', Sinv (y - X b')⟫` iff `X b = Q y`. -/
theorem IsPositive.forall_inner_sub_apply_le_iff_apply_eq_projection {E F : Type*}
    [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {X : E →ₗ[ℝ] F} {S Sinv : F →ₗ[ℝ] F} (hS : S.IsPositive) (hSinv : Sinv ∘ₗ S = LinearMap.id)
    (h : IsCompl (LinearMap.range X) (Submodule.map S (LinearMap.range X)ᗮ)) (y : F) (b : E) :
    (∀ b' : E, ⟪y - X b, Sinv (y - X b)⟫ ≤ ⟪y - X b', Sinv (y - X b')⟫) ↔
      X b = (LinearMap.range X).projection (Submodule.map S (LinearMap.range X)ᗮ) h y := by
  refine ⟨fun hmin ↦ ?_, fun hXb b' ↦ hXb ▸
    (hS.isLeast_image_inner_sub_apply_sub hSinv h y).right ⟨X b', ⟨b', rfl⟩, rfl⟩⟩
  obtain ⟨b₀, hb₀⟩ := Submodule.projection_apply_mem h y
  exact (hS.inner_sub_apply_sub_le_iff_eq_projection hSinv h y ⟨b, rfl⟩).mp
    (by simpa [hb₀] using hmin b₀)

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Generalized normal equations for a design of any rank.** `b` minimizes
`b' ↦ ⟪y - X b', Sinv (y - X b')⟫` iff `X† (Sinv (X b)) = X† (Sinv y)`. -/
theorem IsPositive.forall_inner_sub_apply_le_iff_adjoint_apply {X : E →ₗ[ℝ] F}
    {S Sinv : F →ₗ[ℝ] F} (hS : S.IsPositive) (hSinv : Sinv ∘ₗ S = LinearMap.id) (y : F) (b : E) :
    (∀ b' : E, ⟪y - X b, Sinv (y - X b)⟫ ≤ ⟪y - X b', Sinv (y - X b')⟫) ↔
      X.adjoint (Sinv (X b)) = X.adjoint (Sinv y) := by
  have hcompl := hS.isCompl_map_orthogonal_of_injective
    (LinearMap.injective_of_comp_eq_id S Sinv hSinv) (LinearMap.range X)
  rw [hS.forall_inner_sub_apply_le_iff_apply_eq_projection hSinv hcompl y b,
    eq_projection_iff_mem_and_forall_inner_apply_sub_eq_zero hSinv hcompl y (X b),
    and_iff_right (LinearMap.mem_range_self X b)]
  refine ⟨fun horth ↦ ?_, fun hnorm m hm ↦ ?_⟩
  · have hmem : Sinv (y - X b) ∈ LinearMap.ker X.adjoint :=
      LinearMap.orthogonal_range X ▸ (Submodule.mem_orthogonal _ _).mpr horth
    rw [LinearMap.mem_ker, map_sub, map_sub, sub_eq_zero] at hmem; exact hmem.symm
  · rcases hm with ⟨u, rfl⟩
    rw [← adjoint_inner_right, map_sub, map_sub, hnorm, sub_self, inner_zero_right]

/-- **Unique GLS minimizer for an injective design (general inverse `T`).** -/
theorem IsPositive.forall_inner_sub_apply_le_iff_eq_of_comp_eq_id {X : E →ₗ[ℝ] F}
    {S Sinv : F →ₗ[ℝ] F} {T : E →ₗ[ℝ] E} (hS : S.IsPositive) (hSinv : Sinv ∘ₗ S = LinearMap.id)
    (hT : T ∘ₗ X.adjoint ∘ₗ Sinv ∘ₗ X = LinearMap.id) (y : F) (b : E) :
    (∀ b' : E, ⟪y - X b, Sinv (y - X b)⟫ ≤ ⟪y - X b', Sinv (y - X b')⟫) ↔
      b = (T ∘ₗ X.adjoint ∘ₗ Sinv) y := by
  rw [hS.forall_inner_sub_apply_le_iff_adjoint_apply hSinv y b]
  refine ⟨fun hnorm ↦ ?_, fun hb ↦ hb ▸ by
    simpa only [comp_apply, id_apply] using
      LinearMap.congr_fun (comp_eq_id_symm hT) (X.adjoint (Sinv y))⟩
  simpa only [comp_apply, id_apply, hnorm] using (LinearMap.congr_fun hT b).symm

/-- **Unique GLS minimizer for an injective design (`Ring.inverse` form).** -/
theorem IsPositive.forall_inner_sub_apply_le_iff_eq_ringInverse {X : E →ₗ[ℝ] F} {S : F →ₗ[ℝ] F}
    (hS : S.IsPositive) (hS_inj : Function.Injective S) (hX : Function.Injective X) (y : F)
    (b : E) :
    (∀ b' : E, ⟪y - X b, Ring.inverse S (y - X b)⟫ ≤ ⟪y - X b', Ring.inverse S (y - X b')⟫) ↔
      b = (Ring.inverse (X.adjoint ∘ₗ Ring.inverse S ∘ₗ X) ∘ₗ X.adjoint ∘ₗ Ring.inverse S) y :=
  hS.forall_inner_sub_apply_le_iff_eq_of_comp_eq_id (ringInverse_comp_self hS_inj)
    (Ring.inverse_mul_cancel _ ((hS.isUnit_adjoint_comp_ringInverse_comp_iff hS_inj X).mpr hX)) y b

end DesignMinimization

end LinearMap

/-! ### Statistical properties of generalized least squares -/

namespace TauCeti.IsCenteredWithCovariance

section SubspaceAndOperatorGLS

variable {Ω F G : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  {P : Measure Ω} {ε : Ω → F} {S : F →ₗ[ℝ] F} {L : Submodule ℝ F}

/-- The GLS fitted value `Q (μ + ε)` for `μ ∈ L` has error `Q (μ + ε) - μ` centred with covariance
operator `Q ∘ₗ S` (equivalently `S ∘ₗ Q†`). -/
theorem projection_sub (h : IsCenteredWithCovariance ε S P)
    (hcompl : IsCompl L (Submodule.map S Lᗮ)) {μ : F} (hμ : μ ∈ L) :
    IsCenteredWithCovariance (fun ω ↦ L.projection (Submodule.map S Lᗮ) hcompl (μ + ε ω) - μ)
      (L.projection (Submodule.map S Lᗮ) hcompl ∘ₗ S) P := by
  set Q := L.projection (Submodule.map S Lᗮ) hcompl
  have hQeq : (fun ω ↦ Q (ε ω)) = fun ω ↦ Q (μ + ε ω) - μ := funext fun ω ↦ by
    rw [map_add, Submodule.projection_apply_of_mem_left hcompl hμ, add_sub_cancel_left]
  have hcov : Q ∘ₗ S ∘ₗ Q.adjoint = Q ∘ₗ S := by
    rw [← h.isSymmetric.projection_comp_eq_comp_adjoint_projection hcompl, ← LinearMap.comp_assoc]
    exact congrArg (· ∘ₗ S) (LinearMap.ext fun y ↦ Submodule.projection_projection hcompl y)
  rw [← hQeq, ← hcov]; exact h.comp Q

/-- For `μ ∈ L`, the GLS estimator `⟪a, Q (μ + ε)⟫` is unbiased for `⟪a, μ⟫`. -/
theorem integral_inner_projection_add [IsProbabilityMeasure P] (h : IsCenteredWithCovariance ε S P)
    (hcompl : IsCompl L (Submodule.map S Lᗮ)) {μ : F} (hμ : μ ∈ L) (a : F) :
    ∫ ω, ⟪a, L.projection (Submodule.map S Lᗮ) hcompl (μ + ε ω)⟫ ∂P = ⟪a, μ⟫ := by
  simp_rw [← LinearMap.adjoint_inner_left]
  rw [h.integral_inner_add, LinearMap.adjoint_inner_left,
    Submodule.projection_apply_of_mem_left hcompl hμ]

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

/-- **Affine BLUE optimality of `⟪a, Q Y⟫`.** Every affine estimator `⟪b, Y⟫ + t` unbiased for
`⟪a, μ⟫` on `L` has variance at least `Var ⟪a, Q Y⟫`, with equality iff `b = Q† a ∧ t = 0`. -/
theorem variance_inner_projection_le_of_forall_integral_add_const [IsProbabilityMeasure P]
    (h : IsCenteredWithCovariance ε S P) (hcompl : IsCompl L (Submodule.map S Lᗮ)) {a b : F}
    {t : ℝ} (hunb : ∀ μ ∈ L, ∫ ω, (⟪b, μ + ε ω⟫ + t) ∂P = ⟪a, μ⟫) (μ : F) :
    Var[fun ω ↦ ⟪a, L.projection (Submodule.map S Lᗮ) hcompl (μ + ε ω)⟫; P] ≤
        Var[fun ω ↦ ⟪b, μ + ε ω⟫ + t; P] ∧
      (Var[fun ω ↦ ⟪b, μ + ε ω⟫ + t; P] =
          Var[fun ω ↦ ⟪a, L.projection (Submodule.map S Lᗮ) hcompl (μ + ε ω)⟫; P] ↔
        b = (L.projection (Submodule.map S Lᗮ) hcompl).adjoint a ∧ t = 0) := by
  obtain ⟨ht, hb⟩ := (h.forall_integral_inner_add_add_const_eq_iff (L := L)).mp hunb
  subst ht; simp only [add_zero, and_true]
  exact ⟨(h.variance_inner_eq_variance_inner_projection_add hcompl hb μ) ▸
      le_add_of_nonneg_right (h.isPositive.inner_nonneg_right _),
    h.variance_inner_eq_variance_inner_projection_iff hcompl hb μ⟩

private theorem adjoint_sub_comp_projection_mem (hcompl : IsCompl L (Submodule.map S Lᗮ))
    {A B : F →ₗ[ℝ] G} (hAB : Set.EqOn B A L) (g : G) :
    (B - A ∘ₗ L.projection (Submodule.map S Lᗮ) hcompl).adjoint g ∈ Lᗮ := by
  rw [Submodule.mem_orthogonal]; intro m hm
  rw [LinearMap.adjoint_inner_right, LinearMap.sub_apply, LinearMap.comp_apply,
    Submodule.projection_apply_of_mem_left hcompl hm, hAB hm, sub_self, inner_zero_left]

private theorem comp_adjoint_eq_add_of_eqOn (hS : S.IsSymmetric)
    (hcompl : IsCompl L (Submodule.map S Lᗮ)) {A B : F →ₗ[ℝ] G} (hAB : Set.EqOn B A L) :
    B ∘ₗ S ∘ₗ B.adjoint =
      (A ∘ₗ L.projection (Submodule.map S Lᗮ) hcompl) ∘ₗ S ∘ₗ
          (A ∘ₗ L.projection (Submodule.map S Lᗮ) hcompl).adjoint +
        (B - A ∘ₗ L.projection (Submodule.map S Lᗮ) hcompl) ∘ₗ S ∘ₗ
          (B - A ∘ₗ L.projection (Submodule.map S Lᗮ) hcompl).adjoint := by
  set Q := L.projection (Submodule.map S Lᗮ) hcompl; set C := B - A ∘ₗ Q
  have h1 : (A ∘ₗ Q) ∘ₗ S ∘ₗ C.adjoint = 0 := LinearMap.ext fun g ↦ by
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [Submodule.projection_apply_of_mem_right hcompl
      (Submodule.mem_map_of_mem (adjoint_sub_comp_projection_mem hcompl hAB g)), map_zero]
  have h2 : C ∘ₗ S ∘ₗ (A ∘ₗ Q).adjoint = 0 := by
    simpa only [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint, hS.adjoint_eq, map_zero,
      LinearMap.comp_assoc] using congrArg LinearMap.adjoint h1
  conv_lhs => rw [show B = A ∘ₗ Q + C from (add_sub_cancel (A ∘ₗ Q) B).symm]
  simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_assoc]
  rw [show A ∘ₗ Q ∘ₗ S ∘ₗ C.adjoint = 0 by simpa [LinearMap.comp_assoc] using h1,
    h2, add_zero, zero_add]

/-- **Operator form of Aitken's theorem.** If `B` agrees with `A` on `L`, the covariance operator
of `B ε` is that of `A Q ε` plus `(B - A Q) ∘ₗ S ∘ₗ (B - A Q)†`. -/
theorem comp_of_eqOn_projection (h : IsCenteredWithCovariance ε S P)
    (hcompl : IsCompl L (Submodule.map S Lᗮ)) {A B : F →ₗ[ℝ] G} (hAB : Set.EqOn B A L) :
    IsCenteredWithCovariance (fun ω ↦ B (ε ω))
      ((A ∘ₗ L.projection (Submodule.map S Lᗮ) hcompl) ∘ₗ S ∘ₗ
          (A ∘ₗ L.projection (Submodule.map S Lᗮ) hcompl).adjoint +
        (B - A ∘ₗ L.projection (Submodule.map S Lᗮ) hcompl) ∘ₗ S ∘ₗ
          (B - A ∘ₗ L.projection (Submodule.map S Lᗮ) hcompl).adjoint) P := by
  have hB := h.comp B; rwa [comp_adjoint_eq_add_of_eqOn h.isSymmetric hcompl hAB] at hB

/-- **Equality case of the operator form of Aitken's theorem.** Under
`IsCompl L (Submodule.map S Lᗮ)`, `B ε` has covariance operator `(A Q) S (A Q)†` iff `B = A Q`. -/
theorem comp_iff_of_eqOn_projection (h : IsCenteredWithCovariance ε S P)
    (hcompl : IsCompl L (Submodule.map S Lᗮ)) {A B : F →ₗ[ℝ] G} (hAB : Set.EqOn B A L) :
    IsCenteredWithCovariance (fun ω ↦ B (ε ω))
        ((A ∘ₗ L.projection (Submodule.map S Lᗮ) hcompl) ∘ₗ S ∘ₗ
          (A ∘ₗ L.projection (Submodule.map S Lᗮ) hcompl).adjoint) P ↔
      B = A ∘ₗ L.projection (Submodule.map S Lᗮ) hcompl := by
  set Q := L.projection (Submodule.map S Lᗮ) hcompl
  refine ⟨fun h' ↦ ?_, fun hEq ↦ hEq ▸ h.comp (A ∘ₗ Q)⟩
  have heq := add_eq_left.mp ((h.comp_of_eqOn_projection hcompl hAB).unique h')
  have hCadj : (B - A ∘ₗ Q).adjoint = 0 := LinearMap.ext fun g ↦ by
    have h0 : ⟪S ((B - A ∘ₗ Q).adjoint g), (B - A ∘ₗ Q).adjoint g⟫ = 0 := by
      have hg := LinearMap.congr_fun heq g
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hg
      rw [LinearMap.adjoint_inner_right, hg, inner_zero_left]
    exact Submodule.disjoint_def.mp ((h.isPositive.isCompl_map_orthogonal_iff L).mp hcompl) _
      (adjoint_sub_comp_projection_mem hcompl hAB g)
      (h.isPositive.apply_eq_zero_of_inner_map_self_eq_zero h0)
  exact sub_eq_zero.mp (by
    simpa only [LinearMap.adjoint_adjoint, map_zero] using congrArg LinearMap.adjoint hCadj)

end SubspaceAndOperatorGLS

/-! ### Generalized least squares for an injective design -/

section DesignGLS

variable {Ω E F : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {P : Measure Ω} {ε : Ω → F} {S : F →ₗ[ℝ] F} {X : E →ₗ[ℝ] F}

omit [MeasurableSpace Ω] in
private theorem gls_error_eq {Sinv : F →ₗ[ℝ] F} {T : E →ₗ[ℝ] E}
    (hT : T ∘ₗ X.adjoint ∘ₗ Sinv ∘ₗ X = LinearMap.id) (β : E) :
    (fun ω ↦ (T ∘ₗ X.adjoint ∘ₗ Sinv) (X β + ε ω) - β) =
      fun ω ↦ (T ∘ₗ X.adjoint ∘ₗ Sinv) (ε ω) := funext fun ω ↦ by
  rw [map_add, show (T ∘ₗ X.adjoint ∘ₗ Sinv) (X β) = β from LinearMap.congr_fun hT β,
    add_sub_cancel_left]

private theorem ringInverse_gram_comp (h : IsCenteredWithCovariance ε S P)
    (hS : Function.Injective S) (hX : Function.Injective X) :
    Ring.inverse S ∘ₗ S = LinearMap.id ∧
      Ring.inverse (X.adjoint ∘ₗ Ring.inverse S ∘ₗ X) ∘ₗ
        X.adjoint ∘ₗ Ring.inverse S ∘ₗ X = LinearMap.id :=
  ⟨LinearMap.ringInverse_comp_self hS,
   Ring.inverse_mul_cancel _ ((h.isPositive.isUnit_adjoint_comp_ringInverse_comp_iff hS X).mpr hX)⟩

/-- **Covariance operator of the GLS estimator (general inverses `Sinv`, `T`).** If
`Sinv ∘ₗ S = id` and `T ∘ₗ X† ∘ₗ Sinv ∘ₗ X = id`, then `(T ∘ₗ X† ∘ₗ Sinv) (X β + ε) - β` is
centred with covariance operator `T`. -/
theorem gls_sub_of_comp_eq_id (h : IsCenteredWithCovariance ε S P) {Sinv : F →ₗ[ℝ] F}
    {T : E →ₗ[ℝ] E} (hSinv : Sinv ∘ₗ S = LinearMap.id)
    (hT : T ∘ₗ X.adjoint ∘ₗ Sinv ∘ₗ X = LinearMap.id) (β : E) :
    IsCenteredWithCovariance (fun ω ↦ (T ∘ₗ X.adjoint ∘ₗ Sinv) (X β + ε ω) - β) T P := by
  have hSinv_s := (h.isPositive.isPositive_of_comp_eq_id hSinv).isSymmetric
  have hT_s := ((h.isPositive.isPositive_of_comp_eq_id hSinv).adjoint_comp_comp X
    |>.isPositive_of_comp_eq_id hT).isSymmetric
  have hcov : (T ∘ₗ X.adjoint ∘ₗ Sinv) ∘ₗ S ∘ₗ (T ∘ₗ X.adjoint ∘ₗ Sinv).adjoint = T := by
    simp only [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint, hSinv_s.adjoint_eq,
      hT_s.adjoint_eq, LinearMap.comp_assoc]
    rw [show Sinv ∘ₗ S ∘ₗ Sinv ∘ₗ X ∘ₗ T = (Sinv ∘ₗ S) ∘ₗ Sinv ∘ₗ X ∘ₗ T by
          simp only [LinearMap.comp_assoc],
      hSinv, LinearMap.id_comp,
      show X.adjoint ∘ₗ Sinv ∘ₗ X ∘ₗ T = (X.adjoint ∘ₗ Sinv ∘ₗ X) ∘ₗ T by
        simp only [LinearMap.comp_assoc],
      LinearMap.comp_eq_id_symm hT, LinearMap.comp_id]
  rw [gls_error_eq hT β]; simpa only [hcov] using h.comp (T ∘ₗ X.adjoint ∘ₗ Sinv)

/-- **Covariance operator of the GLS estimator (`Ring.inverse` form).** -/
theorem gls_sub (h : IsCenteredWithCovariance ε S P) (hS : Function.Injective S)
    (hX : Function.Injective X) (β : E) :
    IsCenteredWithCovariance
      (fun ω ↦ (Ring.inverse (X.adjoint ∘ₗ Ring.inverse S ∘ₗ X) ∘ₗ X.adjoint ∘ₗ Ring.inverse S)
        (X β + ε ω) - β)
      (Ring.inverse (X.adjoint ∘ₗ Ring.inverse S ∘ₗ X)) P :=
  h.gls_sub_of_comp_eq_id (h.ringInverse_gram_comp hS hX).left
    (h.ringInverse_gram_comp hS hX).right β

/-- **Unbiasedness of the GLS estimator for `β` (general inverses `Sinv`, `T`).** -/
theorem integral_gls_of_comp_eq_id [IsProbabilityMeasure P] (h : IsCenteredWithCovariance ε S P)
    {Sinv : F →ₗ[ℝ] F} {T : E →ₗ[ℝ] E} (hSinv : Sinv ∘ₗ S = LinearMap.id)
    (hT : T ∘ₗ X.adjoint ∘ₗ Sinv ∘ₗ X = LinearMap.id) (β : E) :
    ∫ ω, (T ∘ₗ X.adjoint ∘ₗ Sinv) (X β + ε ω) ∂P = β := by
  have herr := h.gls_sub_of_comp_eq_id hSinv hT β
  rw [show (fun ω ↦ (T ∘ₗ X.adjoint ∘ₗ Sinv) (X β + ε ω)) =
      fun ω ↦ β + ((T ∘ₗ X.adjoint ∘ₗ Sinv) (X β + ε ω) - β) from funext fun ω ↦ by abel,
    integral_add (integrable_const β) (herr.memLp.integrable one_le_two),
    integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _
      (herr.memLp.integrable one_le_two) herr.integral_inner,
    integral_const, probReal_univ, one_smul, add_zero]

/-- **Unbiasedness of the GLS estimator for `β` (`Ring.inverse` form).** -/
theorem integral_gls [IsProbabilityMeasure P] (h : IsCenteredWithCovariance ε S P)
    (hS : Function.Injective S) (hX : Function.Injective X) (β : E) :
    ∫ ω, (Ring.inverse (X.adjoint ∘ₗ Ring.inverse S ∘ₗ X) ∘ₗ X.adjoint ∘ₗ Ring.inverse S)
      (X β + ε ω) ∂P = β :=
  h.integral_gls_of_comp_eq_id (h.ringInverse_gram_comp hS hX).left
    (h.ringInverse_gram_comp hS hX).right β

private theorem unbiased_affine_design_iff [IsProbabilityMeasure P]
    (h : IsCenteredWithCovariance ε S P) {b : F} {t : ℝ} {c : E}
    (hunb : ∀ β', ∫ ω, (⟪b, X β' + ε ω⟫ + t) ∂P = ⟪c, β'⟫) : t = 0 ∧ X.adjoint b = c := by
  have ht : t = 0 := by have h0 := hunb 0; rw [h.integral_inner_add_add_const] at h0; simpa using h0
  refine ⟨ht, ext_inner_right ℝ fun β' ↦ ?_⟩
  have hβ' := hunb β'; rw [h.integral_inner_add_add_const, ht, add_zero] at hβ'
  rw [LinearMap.adjoint_inner_left, hβ']

/-- **Aitken variance identity for the GLS estimator (general inverses `Sinv`, `T`).** -/
theorem variance_inner_add_const_eq_variance_inner_gls_add_of_comp_eq_id [IsProbabilityMeasure P]
    (h : IsCenteredWithCovariance ε S P) {Sinv : F →ₗ[ℝ] F} {T : E →ₗ[ℝ] E}
    (hSinv : Sinv ∘ₗ S = LinearMap.id) (hT : T ∘ₗ X.adjoint ∘ₗ Sinv ∘ₗ X = LinearMap.id)
    {b : F} {t : ℝ} {c : E}
    (hunb : ∀ β', ∫ ω, (⟪b, X β' + ε ω⟫ + t) ∂P = ⟪c, β'⟫) (β : E) :
    Var[fun ω ↦ ⟪b, X β + ε ω⟫ + t; P] =
      Var[fun ω ↦ ⟪c, (T ∘ₗ X.adjoint ∘ₗ Sinv) (X β + ε ω)⟫; P] +
        ⟪b - Sinv (X (T c)), S (b - Sinv (X (T c)))⟫ := by
  obtain ⟨ht, hXb⟩ := h.unbiased_affine_design_iff hunb
  have hcompl := h.isPositive.isCompl_map_orthogonal_of_injective
    (LinearMap.injective_of_comp_eq_id S Sinv hSinv) (LinearMap.range X)
  have hQadj : ((LinearMap.range X).projection (Submodule.map S (LinearMap.range X)ᗮ)
      hcompl).adjoint b = Sinv (X (T c)) := by
    rw [h.isPositive.adjoint_projection_range_eq_of_comp_eq_id hSinv hT hcompl]
    simp only [LinearMap.comp_apply, hXb]
  have hSinv_s := (h.isPositive.isPositive_of_comp_eq_id hSinv).isSymmetric
  have hT_s := ((h.isPositive.isPositive_of_comp_eq_id hSinv).adjoint_comp_comp X
    |>.isPositive_of_comp_eq_id hT).isSymmetric
  have hgls : (fun ω ↦ ⟪c, (T ∘ₗ X.adjoint ∘ₗ Sinv) (X β + ε ω)⟫) = fun ω ↦
      ⟪b, (LinearMap.range X).projection (Submodule.map S (LinearMap.range X)ᗮ)
        hcompl (X β + ε ω)⟫ := funext fun ω ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hT_s, LinearMap.adjoint_inner_right,
      ← hSinv_s, ← hQadj, LinearMap.adjoint_inner_left]
  rw [ht, hgls, ← hQadj]
  simpa only [add_zero] using h.variance_inner_eq_variance_inner_projection_add hcompl
    (a := b) (b := b) (by simp) (X β)

/-- **BLUE optimality of the GLS estimator for every `⟪c, β⟫`.** Among all unbiased affine
estimators `⟪b, Y⟫ + t` of `⟪c, β⟫`, `⟪c, (X† S⁻¹ X)⁻¹ X† S⁻¹ Y⟫` has strictly smallest variance,
with equality iff `b = S⁻¹ X (X† S⁻¹ X)⁻¹ c ∧ t = 0`. -/
theorem variance_inner_gls_le_of_forall_integral_add_const [IsProbabilityMeasure P]
    (h : IsCenteredWithCovariance ε S P) (hS : Function.Injective S) (hX : Function.Injective X)
    {b : F} {t : ℝ} {c : E}
    (hunb : ∀ β', ∫ ω, (⟪b, X β' + ε ω⟫ + t) ∂P = ⟪c, β'⟫) (β : E) :
    Var[fun ω ↦ ⟪c, (Ring.inverse (X.adjoint ∘ₗ Ring.inverse S ∘ₗ X) ∘ₗ X.adjoint ∘ₗ
          Ring.inverse S) (X β + ε ω)⟫; P] ≤
        Var[fun ω ↦ ⟪b, X β + ε ω⟫ + t; P] ∧
      (Var[fun ω ↦ ⟪b, X β + ε ω⟫ + t; P] =
          Var[fun ω ↦ ⟪c, (Ring.inverse (X.adjoint ∘ₗ Ring.inverse S ∘ₗ X) ∘ₗ X.adjoint ∘ₗ
              Ring.inverse S) (X β + ε ω)⟫; P] ↔
        b = Ring.inverse S (X (Ring.inverse (X.adjoint ∘ₗ Ring.inverse S ∘ₗ X) c)) ∧ t = 0) := by
  obtain ⟨ht, -⟩ := h.unbiased_affine_design_iff hunb
  have hid := h.variance_inner_add_const_eq_variance_inner_gls_add_of_comp_eq_id
    (h.ringInverse_gram_comp hS hX).left (h.ringInverse_gram_comp hS hX).right hunb β
  refine ⟨hid ▸ le_add_of_nonneg_right (h.isPositive.inner_nonneg_right _), ?_⟩
  rw [hid, add_eq_left, and_iff_left ht]
  exact ⟨fun h0 ↦ sub_eq_zero.mp (hS (by
      have h' := h.isPositive.apply_eq_zero_of_inner_map_self_eq_zero (by rwa [real_inner_comm])
      rw [h', map_zero])),
    fun hEq ↦ by rw [hEq, sub_self, map_zero, inner_zero_right]⟩

/-- **Operator-level BLUE optimality of the GLS estimator.** Any linear unbiased estimator `B Y` of
`β` (`B ∘ₗ X = id`) has covariance operator `T + (B - G) ∘ₗ S ∘ₗ (B - G)†` (`G = T ∘ₗ X† ∘ₗ Sinv`),
and attains `T` iff `B = G`. -/
theorem comp_gls_of_comp_eq_id (h : IsCenteredWithCovariance ε S P) {Sinv : F →ₗ[ℝ] F}
    {T : E →ₗ[ℝ] E} (hSinv : Sinv ∘ₗ S = LinearMap.id)
    (hT : T ∘ₗ X.adjoint ∘ₗ Sinv ∘ₗ X = LinearMap.id) {B : F →ₗ[ℝ] E}
    (hBX : B ∘ₗ X = LinearMap.id) :
    IsCenteredWithCovariance (fun ω ↦ B (ε ω))
        (T + (B - T ∘ₗ X.adjoint ∘ₗ Sinv) ∘ₗ S ∘ₗ (B - T ∘ₗ X.adjoint ∘ₗ Sinv).adjoint) P ∧
      (IsCenteredWithCovariance (fun ω ↦ B (ε ω)) T P ↔ B = T ∘ₗ X.adjoint ∘ₗ Sinv) := by
  set G := T ∘ₗ X.adjoint ∘ₗ Sinv
  have hcompl := h.isPositive.isCompl_map_orthogonal_of_injective
    (LinearMap.injective_of_comp_eq_id S Sinv hSinv) (LinearMap.range X)
  have hGQ : G ∘ₗ (LinearMap.range X).projection (Submodule.map S (LinearMap.range X)ᗮ) hcompl =
      G := by
    rw [LinearMap.projection_range_eq_of_comp_eq_id hSinv hT hcompl, ← LinearMap.comp_assoc,
      show G ∘ₗ X = LinearMap.id by simpa [G, LinearMap.comp_assoc] using hT, LinearMap.id_comp]
  have hEqOn : Set.EqOn B G (LinearMap.range X) := fun _ ⟨v, hv⟩ ↦ by
    rw [← hv, show B (X v) = v from LinearMap.congr_fun hBX v,
      show G (X v) = v from LinearMap.congr_fun hT v]
  have hGSG : G ∘ₗ S ∘ₗ G.adjoint = T :=
    (h.comp G).unique (gls_error_eq hT 0 ▸ h.gls_sub_of_comp_eq_id hSinv hT 0)
  exact ⟨by simpa only [hGQ, hGSG] using h.comp_of_eqOn_projection hcompl hEqOn,
    by simpa only [hGQ, hGSG] using h.comp_iff_of_eqOn_projection hcompl hEqOn⟩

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
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc; simp at h0 h1; linarith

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
  refine ⟨hcompl, ((hS.sub_mem_orthogonal_and_apply_mem_iff_eq_adjoint_projection hcompl a b₀).mp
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
    ((hS.sub_mem_orthogonal_and_apply_mem_iff_eq_adjoint_projection hcompl a b₀).mp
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
