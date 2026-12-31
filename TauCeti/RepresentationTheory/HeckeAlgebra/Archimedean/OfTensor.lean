/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeAlgebra.Archimedean.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Functoriality
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Noetherian.Basic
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

* There is a representative function `a` with `T * (a · dk) = T`
  (`TauCeti.CompactlySupportedDistribution.exists_mul_haarDensity_eq_self`).
* Since `T` is supported on `K`, it vanishes on the functions killed by all `δ_x * u` with `x ∈ K`
  and `u` of degree at most some `N`. By `T = T * (a · dk)`, it therefore vanishes on the functions
  killed by all `δ_x * u * (a · dk)`. Moving `δ_x` to the right, past `u`, shows that these lie in
  the finite-dimensional space of the `v * (b · dk)`, with `v` of degree at most `N` and `b` in the
  span of the left translates of `a`. So `T` lies in this space.

Only finiteness on the right is used, and the products `u * (a · dk)` are finite on both sides.
Hence finiteness on one side can be dropped from the definition of `H(𝔤, K)`.

## Main results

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

variable [IsTopologicalGroup G] [MeasurableSpace K] [BorelSpace K] [I.Boundaryless]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- A distribution supported on `K` and finite under right translation by `K` is a value of the
comparison map `U(𝔤_ℂ) ⊗ 𝓡(K) → H(𝔤, K)`. -/
private theorem archimedeanHeckeAlgebra.exists_ofTensor_eq {T : CompactlySupportedDistribution I G}
    (hT : T ∈ supportedOn (K : Set G))
    (hr : Representation.IsGFinite ((rightTranslation I G).comp K.subtype) T) :
    ∃ z, (archimedeanHeckeAlgebra.ofTensor I K z : CompactlySupportedDistribution I G) = T := by
  obtain ⟨a, ha, haT⟩ := exists_mul_haarDensity_eq_self hr
  obtain ⟨N, hN⟩ := exists_apply_eq_zero_of_convolutionOperator_eq_zero hT
  -- The span `A` of the left translates of `a`.
  let A := Submodule.span ℂ (range fun k : K ↦ a.comp (ContinuousMap.mulLeft k))
  have hA : FiniteDimensional ℂ A := finiteDimensional_span_range_comp_mulLeft ha id
  let W := (UniversalEnvelopingAlgebra.pbwFiltration ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) N).map
    ofEnvelopingAlgebra.toLinearMap * A.map (haarDensity I K)
  have hW : W ≤ (LinearMap.range (archimedeanHeckeAlgebra.ofTensor I K)).map
      (archimedeanHeckeAlgebra I K).toSubmodule.subtype := by
    refine Submodule.mul_le.2 ?_
    rintro _ ⟨v, -, rfl⟩ _ ⟨c, hc, rfl⟩
    have hc' : c ∈ representativeSubmodule ℂ K := by
      refine Submodule.span_le.2 ?_ hc
      rintro _ ⟨k, rfl⟩
      -- The left translates of `a (k * ·)` are left translates of `a`, so they lie in `A`.
      refine mem_representativeSubmodule_iff_finiteDimensional_span_range_comp_mulLeft.2 <|
        Submodule.finiteDimensional_of_le (S₂ := A) (Submodule.span_mono ?_)
      rintro _ ⟨g, rfl⟩
      exact ⟨k * g, by ext; simp [mul_assoc]⟩
    exact ⟨_, ⟨v ⊗ₜ ⟨c, hc'⟩, rfl⟩, by simp⟩
  suffices h : T ∈ W by
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := hW h
    exact ⟨z, hz⟩
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  refine mem_of_forall_apply_eq_zero (((UniversalEnvelopingAlgebra.fg_pbwFiltration _ _ N).map
    _).mul (((Submodule.fg_iff_finiteDimensional A).2 hA).map _)) fun f hf ↦ ?_
  rw [← haT, CompactlySupportedDistribution.mul_apply]
  refine hN _ fun u hu x hx ↦ ?_
  -- The value at `x ∈ K` is that of `δ_x * u * (a · dk)` at `f`, and this distribution lies in `W`.
  have h : delta x * ofEnvelopingAlgebra u * haarDensity I K a ∈ W := by
    rw [delta_mul_ofEnvelopingAlgebra, mul_assoc, delta_mul_haarDensity ⟨x, hx⟩]
    exact Submodule.mul_mem_mul
      (Submodule.mem_map_of_mem (UniversalEnvelopingAlgebra.map_mem_pbwFiltration ℂ _ hu))
      (Submodule.mem_map_of_mem (Submodule.subset_span ⟨_, rfl⟩))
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
