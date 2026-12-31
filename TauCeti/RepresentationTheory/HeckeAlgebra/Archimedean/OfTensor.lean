/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeAlgebra.Archimedean.Basic
import TauCeti.Geometry.Lie.Distribution.JetVanishing
import TauCeti.RepresentationTheory.Continuous.GFinite.Representative

/-!
# The archimedean Hecke algebra is spanned by the products `u * (a · dk)`

Let `G` be a real Lie group with Lie algebra `𝔤` and let `K` be a compact subgroup. The Hecke
algebra `H(𝔤, K)` was defined analytically, as an algebra of distributions on `G`. This file proves
that it is as small as it can be: every element is a finite sum of products `u * (a · dk)` with `u`
in the enveloping algebra of `𝔤_ℂ` and `a` a representative function of `K`. In other words the
comparison map `U(𝔤_ℂ) ⊗ 𝓡(K) → H(𝔤, K)` is surjective.

Let `T` be supported on `K` and finite under right translation by `K`.

* There is a representative function `a` with `T * (a · dk) = T`. The distributions `T * (a · dk)`
  lie in the finite-dimensional span of the right translates of `T`, so it is enough that a function
  `f` killed by all of them is killed by `T`. The function `F(k) = (T * δ_k) f` on `K` is
  representative, and taking `a` to be its complex conjugate gives `∫ |F|² = 0`.
* Since `T` is supported on `K`, it vanishes on the functions killed by all `δ_x * u` with `x ∈ K`
  and `u` of degree at most some `N`. By `T = T * (a · dk)`, it therefore vanishes on the functions
  killed by all `δ_x * u * (a · dk)`. Moving `δ_x` to the right, past `u`, shows that these lie in
  the finite-dimensional space of the `v * (b · dk)`, with `v` of degree at most `N` and `b` in the
  span of the left translates of `a`. So `T` lies in this space.

Only finiteness on the right is used, and the products `u * (a · dk)` are finite on both sides.
Hence finiteness on one side can be dropped from the definition of `H(𝔤, K)`.

## Main results

* `TauCeti.CompactlySupportedDistribution.exists_mul_haarDensity_eq_self`: a distribution finite
  under right translation by `K` is fixed by a representative density.
* `TauCeti.archimedeanHeckeAlgebra.ofTensor_surjective`: `U(𝔤_ℂ) ⊗ 𝓡(K) → H(𝔤, K)` is surjective.
* `TauCeti.mem_archimedeanHeckeAlgebra_iff_right`: `H(𝔤, K)` consists of the distributions supported
  on `K` and finite under right translation by `K`.

## References

* D. Flath, *Decomposition of representations into tensor products*, Proc. Sympos. Pure Math. 33,
  Part 1 (1979), 179–183, §3.
* A. W. Knapp and D. A. Vogan, *Cohomological Induction and Unitary Representations*, Princeton
  University Press (1995), Chapter I.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff LieGroup Manifold TensorProduct TauCeti.ManifoldWeakWhitney

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [SigmaCompactSpace G] {K : Subgroup G} [CompactSpace K]

open CompactlySupportedDistribution

section Comparison

variable [IsTopologicalGroup G] [MeasurableSpace K] [BorelSpace K]

/-- **A distribution finite under right translation by `K` is fixed by a representative density.**
If the translates `T * δ_k` for `k ∈ K` span a finite-dimensional space, then `T * (a · dk) = T` for
some representative function `a` of `K`. -/
theorem CompactlySupportedDistribution.exists_mul_haarDensity_eq_self
    {T : CompactlySupportedDistribution I G}
    (hT : Representation.IsGFinite ((rightTranslation I G).comp K.subtype) T) :
    ∃ a ∈ representativeSubmodule ℂ K, T * haarDensity I K a = T := by
  have hint (a : C(K, ℂ)) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) : (T * haarDensity I K a) f = ∫ k : K,
      a k * (T * delta (k : G) : CompactlySupportedDistribution I G) f ∂haarProb K := by
    simp [apply_convolutionOperator_haarDensity, -convolutionOperator_apply_apply]
  -- The span `V` of the right translates of `T` contains `T * (a · dk)` for all `a`.
  let ρ := (rightTranslation I G).comp K.subtype
  let V := Submodule.span ℂ (range fun k : K ↦ T * delta (k : G))
  have hV : FiniteDimensional ℂ V := by
    have := (Representation.isGFinite_iff _ T).1 hT
    refine Submodule.finiteDimensional_of_le (Submodule.span_le.2 ?_)
      (S₂ := Submodule.span ℂ (range fun k : K ↦ ρ k T))
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨k⁻¹, by simp [ρ]⟩
  let L : C(K, ℂ) →ₗ[ℂ] CompactlySupportedDistribution I G :=
    LinearMap.mulLeft ℂ T ∘ₗ haarDensity I K
  let V₀ := (representativeSubmodule ℂ K).map L
  have hV₀ : V₀ ≤ V := by
    rintro _ ⟨a, -, rfl⟩
    refine mem_of_forall_apply_eq_zero ((Submodule.fg_iff_finiteDimensional V).2 hV) fun f hf ↦ ?_
    have (k : K) : (T * delta (k : G) : CompactlySupportedDistribution I G) f = 0 :=
      hf _ (Submodule.subset_span ⟨k, rfl⟩)
    simp only [L, LinearMap.comp_apply, LinearMap.mulLeft_apply, hint, this,
      mul_zero, integral_zero]
  have := Submodule.finiteDimensional_of_le hV₀
  obtain ⟨a, ha, h⟩ : T ∈ V₀ := by
    refine mem_of_forall_apply_eq_zero ((Submodule.fg_iff_finiteDimensional V₀).2 this)
      fun f hf ↦ ?_
    -- If `V₀` kills `f`, then the function `F k = (T * δ_k) f` is orthogonal to itself.
    let Φ : CompactlySupportedDistribution I G →ₗ[ℂ] C(K, ℂ) :=
      { toFun S := ⟨fun k ↦ (S * delta (k : G) : CompactlySupportedDistribution I G) f,
          (continuous_mul_delta_apply S f).comp continuous_subtypeVal⟩
        map_add' S S' := by ext k; simp
        map_smul' c S := by ext k; simp }
    have hF : Φ T ∈ representativeSubmodule ℂ K := by
      refine mem_representativeSubmodule_iff_finiteDimensional_comp_mulLeft.2 <|
        Submodule.finiteDimensional_of_le (S₂ := V.map Φ) (Submodule.span_le.2 ?_)
      rintro _ ⟨k, rfl⟩
      exact ⟨_, Submodule.subset_span ⟨k, rfl⟩, by
        ext h; simp [Φ, mul_assoc, -CompactlySupportedDistribution.mul_apply]⟩
    have h0 : ∫ k, ‖Φ T k‖ ^ 2 ∂haarProb K = 0 := by
      have := hf _ ⟨_, star_mem_representativeSubmodule hF, rfl⟩
      simp only [L, LinearMap.comp_apply, LinearMap.mulLeft_apply, hint] at this
      rw [← Complex.ofReal_eq_zero, ← integral_complex_ofReal, ← this]
      refine integral_congr_ae (.of_forall fun k ↦ ?_)
      simpa [Φ] using (Complex.conj_mul' _).symm
    have h1 : (fun k ↦ ‖Φ T k‖ ^ 2) = 0 :=
      Continuous.ae_eq_iff_eq (haarProb K) (by fun_prop) continuous_zero |>.1 <|
        (integral_eq_zero_iff_of_nonneg (fun k ↦ by positivity)
          (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))).1 h0
    simpa [Φ, -CompactlySupportedDistribution.mul_apply] using congrFun h1 1
  exact ⟨a, ha, h⟩

variable [I.Boundaryless]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- A distribution supported on `K` and finite under right translation by `K` is a value of the
comparison map `U(𝔤_ℂ) ⊗ 𝓡(K) → H(𝔤, K)`. -/
theorem archimedeanHeckeAlgebra.exists_ofTensor_eq {T : CompactlySupportedDistribution I G}
    (hT : T ∈ supportedOn (K : Set G))
    (hr : Representation.IsGFinite ((rightTranslation I G).comp K.subtype) T) :
    ∃ z, (archimedeanHeckeAlgebra.ofTensor I K z : CompactlySupportedDistribution I G) = T := by
  obtain ⟨a, ha, haT⟩ := exists_mul_haarDensity_eq_self hr
  obtain ⟨N, hN⟩ := exists_apply_eq_zero_of_convolutionOperator_eq_zero hT
  -- The span `A` of the left translates of `a`.
  let A := Submodule.span ℂ (range fun k : K ↦ a.comp (ContinuousMap.mulLeft k))
  have hA : A.FG := (Submodule.fg_iff_finiteDimensional A).2
    (finiteDimensional_span_range_comp_mulLeft ha id)
  let W := orderLEOne I G ^ N * A.map (haarDensity I K)
  have hW : W ≤ (LinearMap.range (archimedeanHeckeAlgebra.ofTensor I K)).map
      (archimedeanHeckeAlgebra I K).toSubmodule.subtype := by
    refine Submodule.mul_le.2 ?_
    rintro u hu _ ⟨c, hc, rfl⟩
    obtain ⟨v, rfl⟩ := orderLEOne_pow_le_range N hu
    have hc' : c ∈ representativeSubmodule ℂ K := by
      refine Submodule.span_le.2 ?_ hc
      rintro _ ⟨k, rfl⟩
      have := finiteDimensional_span_range_comp_mulLeft ha (k * ·)
      have h : (fun g : K ↦ (a.comp (ContinuousMap.mulLeft k)).comp (ContinuousMap.mulLeft g)) =
          fun g ↦ a.comp (ContinuousMap.mulLeft (k * g)) := by
        ext
        simp [mul_assoc]
      refine mem_representativeSubmodule_iff_finiteDimensional_comp_mulLeft.2 ?_
      rwa [h]
    exact ⟨_, ⟨v ⊗ₜ ⟨c, hc'⟩, rfl⟩, by simp⟩
  suffices h : T ∈ W by
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := hW h
    exact ⟨z, hz⟩
  refine mem_of_forall_apply_eq_zero ((fg_orderLEOne.pow N).mul (hA.map _)) fun f hf ↦ ?_
  rw [← haT, CompactlySupportedDistribution.mul_apply]
  refine hN _ fun u hu x hx ↦ ?_
  -- The value at `x ∈ K` is that of `δ_x * u * (a · dk)` at `f`, and this distribution lies in `W`.
  have h : delta x * u * haarDensity I K a ∈ W := by
    have h₁ : delta x * u ∈ orderLEOne I G ^ N * Submodule.span ℂ {delta x} :=
      span_delta_mul_orderLEOne_pow_le x N
        (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) hu)
    refine mul_le_mul_right (c := A.map (haarDensity I K)) ?_ _
      (mul_assoc (orderLEOne I G ^ N) _ _ ▸ Submodule.mul_mem_mul h₁
        (Submodule.mem_span_singleton_self (haarDensity I K a)))
    rw [Submodule.span_mul_span, singleton_mul_singleton, Submodule.span_singleton_le_iff_mem,
      delta_mul_haarDensity ⟨x, hx⟩]
    exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨_, rfl⟩)
  simpa [mul_assoc, -convolutionOperator_apply_apply] using hf _ h

variable (I K) in
/-- **The comparison map `U(𝔤_ℂ) ⊗ 𝓡(K) → H(𝔤, K)` is surjective**: every element of the Hecke
algebra is a finite sum of distributions `u * (a · dk)`, with `u` in the enveloping algebra and
`a` a representative function of `K`. -/
theorem archimedeanHeckeAlgebra.ofTensor_surjective :
    Function.Surjective (archimedeanHeckeAlgebra.ofTensor I K) := fun T ↦ by
  obtain ⟨hs, -, hr⟩ := mem_archimedeanHeckeAlgebra_iff.1 T.property
  obtain ⟨z, hz⟩ := archimedeanHeckeAlgebra.exists_ofTensor_eq hs hr
  exact ⟨z, Subtype.ext hz⟩

end Comparison

/-- **The Hecke algebra consists of the distributions supported on `K` and finite under right
translation by `K`.** Finiteness under left translation follows. -/
theorem mem_archimedeanHeckeAlgebra_iff_right [I.Boundaryless]
    {T : CompactlySupportedDistribution I G} :
    T ∈ archimedeanHeckeAlgebra I K ↔ T ∈ supportedOn (K : Set G) ∧
      Representation.IsGFinite ((rightTranslation I G).comp K.subtype) T := by
  refine ⟨fun h ↦ ?_, fun ⟨hs, hr⟩ ↦ ?_⟩
  · obtain ⟨hs, -, hr⟩ := mem_archimedeanHeckeAlgebra_iff.1 h
    exact ⟨hs, hr⟩
  · have := topologicalGroup_of_lieGroup I ∞ (G := G)
    let _ : MeasurableSpace K := borel K
    have : BorelSpace K := ⟨rfl⟩
    obtain ⟨z, rfl⟩ := archimedeanHeckeAlgebra.exists_ofTensor_eq hs hr
    exact (archimedeanHeckeAlgebra.ofTensor I K z).property

end TauCeti
