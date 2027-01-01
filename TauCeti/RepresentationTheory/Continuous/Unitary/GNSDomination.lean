/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Unitary.PositiveDefinite
import TauCeti.RepresentationTheory.Continuous.Intertwining
import TauCeti.RepresentationTheory.Continuous.Unitary.HilbertSum
import TauCeti.RepresentationTheory.Continuous.Unitary.Polar

/-!
# Domination of GNS representations

If the difference of two positive-definite functions is positive definite, the GNS
representation of the smaller function embeds isometrically into that of the larger one.
Completeness makes the image closed. Equivariance for each group element and its inverse
makes the image invariant. The result applies in particular to continuous positive-type
functions on topological groups.

## References

* B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's Property (T)*, Proposition C.5.1.
-/

public section

open scoped ComplexOrder InnerProductSpace

namespace Matrix.PosSemidef

variable {𝕜 G : Type*} [RCLike 𝕜] [Group G] {φ φ₁ : G → 𝕜}

/-- If `φ₁` and `φ - φ₁` are positive definite, the GNS representation of `φ₁` admits a
group-equivariant linear isometric embedding into the GNS representation of `φ`.
The two positive-definiteness hypotheses imply that `φ` is positive definite, and `hφ`
indexes its GNS space and representation. -/
theorem exists_linearIsometry_intertwines_gnsRepresentation
    (hφ : (Matrix.of fun g h : G ↦ φ (g⁻¹ * h)).PosSemidef)
    (hφ₁ : (Matrix.of fun g h : G ↦ φ₁ (g⁻¹ * h)).PosSemidef)
    (hφ₂ : (Matrix.of fun g h : G ↦ (φ - φ₁) (g⁻¹ * h)).PosSemidef) :
    ∃ U : hφ₁.gnsSpace →ₗᵢ[𝕜] hφ.gnsSpace,
      ∀ g x, U (hφ₁.gnsRepresentation g x) = hφ.gnsRepresentation g (U x) := by
  -- The sum of the two cyclic coefficients is the original function.
  let ρ := hφ₁.gnsRepresentation.withLpProd 2 hφ₂.gnsRepresentation
  let ξ := WithLp.toLp 2 (hφ₁.gnsVector 1, hφ₂.gnsVector 1)
  have hρ : ρ.IsUnitary :=
    hφ₁.isUnitary_gnsRepresentation.withLpProd hφ₂.isUnitary_gnsRepresentation
  have hξ (g : G) : ⟪ξ, ρ g ξ⟫_𝕜 = φ g := by
    simp only [ρ, ξ, ContRepresentation.withLpProd_apply, WithLp.prod_inner_apply,
      WithLp.toLp_fst, WithLp.toLp_snd,
      hφ₁.inner_gnsVector_one_gnsRepresentation, hφ₂.inner_gnsVector_one_gnsRepresentation,
      Pi.sub_apply]
    abel
  let J := hφ.gnsIsometry hρ hξ
  let S : ContIntertwiningMap hφ.gnsRepresentation ρ := {
    toContinuousLinearMap := J.toContinuousLinearMap
    isIntertwining' g := by
      ext x
      simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] using
        hφ.gnsIsometry_gnsRepresentation hρ hξ g x }
  let T := (ContIntertwiningMap.withLpProdFst 2 hφ₁.gnsRepresentation
    hφ₂.gnsRepresentation).comp S
  have hT_apply (g : G) : T.toContinuousLinearMap (hφ.gnsVector g) = hφ₁.gnsVector g := by
    have hS : S (hφ.gnsVector g) = ρ g ξ := hφ.gnsIsometry_gnsVector hρ hξ g
    simp only [ContIntertwiningMap.toContinuousLinearMap_apply, T,
      ContIntertwiningMap.comp_apply, hS, ContIntertwiningMap.withLpProdFst_apply,
      ρ, ξ, ContRepresentation.withLpProd_apply, WithLp.toLp_fst,
      hφ₁.gnsRepresentation_gnsVector_one]
  -- The range contains the span of all first-summand GNS vectors.
  have hspan :
      Submodule.span 𝕜 (Set.range hφ₁.gnsVector) ≤ T.toContinuousLinearMap.toLinearMap.range := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨hφ.gnsVector g, hT_apply g⟩
  have hT : DenseRange T.toContinuousLinearMap :=
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr hφ₁.gnsVector_dense).mono hspan
  exact T.exists_linearIsometry_intertwines_of_denseRange hφ.isUnitary_gnsRepresentation
    hφ₁.isUnitary_gnsRepresentation hT

end Matrix.PosSemidef
