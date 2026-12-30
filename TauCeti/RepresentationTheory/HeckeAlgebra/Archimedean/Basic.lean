/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Distribution.EnvelopingAlgebra
public import TauCeti.Geometry.Lie.Distribution.HaarDensity
public import TauCeti.RepresentationTheory.Continuous.Representative
public import TauCeti.RepresentationTheory.GFinite
import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.RepresentationTheory.BaseChange
import TauCeti.RepresentationTheory.Intertwining.Tprod
import TauCeti.RepresentationTheory.Tensor.GFinite

/-!
# The archimedean Hecke algebra

Let `G` be a real Lie group with Lie algebra `𝔤` and let `K` be a compact subgroup. The Hecke
algebra `H(𝔤, K)` is the algebra, under convolution, of the distributions on `G` which are supported
on `K` and finite under left and under right translation by `K`. The point mass at the identity is
such a distribution only if `K` is finite, so `H(𝔤, K)` is a non-unital subalgebra of the algebra of
compactly supported distributions.

It contains the densities `a · dk` on `K`, where `a` is a representative function of `K` and `dk` is
the normalized Haar measure, and it is stable under multiplication on both sides by the enveloping
algebra of `𝔤`. Hence it contains all the products `u * (a · dk)`, which are the values of a linear
map `U(𝔤_ℂ) ⊗ 𝓡(K) → H(𝔤, K)`.

## Main definitions

* `TauCeti.archimedeanHeckeAlgebra`: the algebra `H(𝔤, K)`.
* `TauCeti.archimedeanHeckeAlgebra.ofTensor`: the linear map `u ⊗ a ↦ u * (a · dk)`.

## Main results

* `TauCeti.ofEnvelopingAlgebra_mul_mem_archimedeanHeckeAlgebra`,
  `TauCeti.mul_ofEnvelopingAlgebra_mem_archimedeanHeckeAlgebra`: stability under `U(𝔤_ℂ)`.
* `TauCeti.haarDensity_mem_archimedeanHeckeAlgebra`: the densities of representative functions
  belong to `H(𝔤, K)`.

## References

* D. Flath, *Decomposition of representations into tensor products*, Proc. Sympos. Pure Math. 33,
  Part 1 (1979), 179–183, §3.
* A. W. Knapp and D. A. Vogan, *Cohomological Induction and Unitary Representations*, Princeton
  University Press (1995), Chapter I.
-/

public section

noncomputable section

open Set
open scoped ContDiff LieGroup Manifold TensorProduct TauCeti.ManifoldWeakWhitney

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [SigmaCompactSpace G]

open CompactlySupportedDistribution

/-! ### The Hecke algebra -/

/-- Multiplying on the right preserves finiteness under left translations. -/
private theorem isGFinite_leftTranslation_mul {K : Subgroup G}
    {S : CompactlySupportedDistribution I G}
    (hS : Representation.IsGFinite ((leftTranslation I G).comp K.subtype) S)
    (T : CompactlySupportedDistribution I G) :
    Representation.IsGFinite ((leftTranslation I G).comp K.subtype) (S * T) := by
  have := (Representation.isGFinite_iff _ S).1 hS
  exact .of_apply_eq (LinearMap.mulRight ℂ T)
    (u := fun k ↦ (leftTranslation I G).comp K.subtype k S) fun k ↦ by simp [mul_assoc]

/-- Multiplying on the left preserves finiteness under right translations. -/
private theorem isGFinite_rightTranslation_mul {K : Subgroup G}
    {T : CompactlySupportedDistribution I G}
    (hT : Representation.IsGFinite ((rightTranslation I G).comp K.subtype) T)
    (S : CompactlySupportedDistribution I G) :
    Representation.IsGFinite ((rightTranslation I G).comp K.subtype) (S * T) := by
  have := (Representation.isGFinite_iff _ T).1 hT
  exact .of_apply_eq (LinearMap.mulLeft ℂ S)
    (u := fun k ↦ (rightTranslation I G).comp K.subtype k T) fun k ↦ by simp [mul_assoc]

variable (I) in
/-- **The archimedean Hecke algebra** `H(𝔤, K)` of a Lie group `G` and a compact subgroup `K`: the
distributions supported on `K` which are finite under left and under right translation by `K`, with
convolution as product. -/
def archimedeanHeckeAlgebra (K : Subgroup G) [CompactSpace K] :
    NonUnitalSubalgebra ℂ (CompactlySupportedDistribution I G) where
  __ := supportedOn (K : Set G) ⊓
    (Representation.gFiniteSubmodule ((leftTranslation I G).comp K.subtype) ⊓
      Representation.gFiniteSubmodule ((rightTranslation I G).comp K.subtype))
  mul_mem' := by
    rintro S T ⟨hS, hSl, -⟩ ⟨hT, -, hTr⟩
    rw [SetLike.mem_coe, Representation.mem_gFiniteSubmodule] at hSl hTr
    exact ⟨mul_mem_supportedOn_subgroup hS hT,
      (Representation.mem_gFiniteSubmodule _).2 (isGFinite_leftTranslation_mul hSl T),
      (Representation.mem_gFiniteSubmodule _).2 (isGFinite_rightTranslation_mul hTr S)⟩

variable {K : Subgroup G} [CompactSpace K]

/-- A distribution belongs to the Hecke algebra when it is supported on `K` and finite under left
and under right translation by `K`. -/
theorem mem_archimedeanHeckeAlgebra_iff {T : CompactlySupportedDistribution I G} :
    T ∈ archimedeanHeckeAlgebra I K ↔ T ∈ supportedOn (K : Set G) ∧
      Representation.IsGFinite ((leftTranslation I G).comp K.subtype) T ∧
      Representation.IsGFinite ((rightTranslation I G).comp K.subtype) T := by
  rw [← Representation.mem_gFiniteSubmodule, ← Representation.mem_gFiniteSubmodule]
  exact Iff.rfl

/-- The Hecke algebra is stable under left translation by `K`. -/
theorem delta_mul_mem_archimedeanHeckeAlgebra {k : G} (hk : k ∈ K)
    {T : CompactlySupportedDistribution I G}
    (hT : T ∈ archimedeanHeckeAlgebra I K) : delta k * T ∈ archimedeanHeckeAlgebra I K := by
  obtain ⟨hs, hl, hr⟩ := mem_archimedeanHeckeAlgebra_iff.1 hT
  exact mem_archimedeanHeckeAlgebra_iff.2
    ⟨mul_mem_supportedOn_subgroup (delta_mem_supportedOn hk) hs, by simpa using hl.apply ⟨k, hk⟩,
      isGFinite_rightTranslation_mul hr _⟩

/-- The Hecke algebra is stable under right translation by `K`. -/
theorem mul_delta_mem_archimedeanHeckeAlgebra {k : G} (hk : k ∈ K)
    {T : CompactlySupportedDistribution I G}
    (hT : T ∈ archimedeanHeckeAlgebra I K) : T * delta k ∈ archimedeanHeckeAlgebra I K := by
  obtain ⟨hs, hl, hr⟩ := mem_archimedeanHeckeAlgebra_iff.1 hT
  exact mem_archimedeanHeckeAlgebra_iff.2
    ⟨mul_mem_supportedOn_subgroup hs (delta_mem_supportedOn hk),
      isGFinite_leftTranslation_mul hl _, by simpa using hr.apply ⟨k⁻¹, inv_mem hk⟩⟩

/-! ### The enveloping algebra -/

section EnvelopingAlgebra

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Let `B x T` be bilinear in `x ∈ ℂ ⊗ 𝔤` and the distribution `T`, and covariant for the adjoint
action of `K` and a representation `ρ` of `K` on the distributions. If `T` is `K`-finite, then so is
`B x T`, because `x ⊗ T` is and `B` intertwines the actions. -/
private theorem isGFinite_apply_of_covariant {K : Subgroup G}
    {ρ : Representation ℂ K (CompactlySupportedDistribution I G)}
    (B : ℂ ⊗[ℝ] GroupLieAlgebra I G →ₗ[ℂ]
      CompactlySupportedDistribution I G →ₗ[ℂ] CompactlySupportedDistribution I G)
    (hB : ∀ (k : K) (c : ℂ) (X : GroupLieAlgebra I G) (T : CompactlySupportedDistribution I G),
      ρ k (B (c ⊗ₜ X) T) =
        B (c ⊗ₜ Lie.adjointContinuousLinearMap (I := I) (k : G) X) (ρ k T))
    {T : CompactlySupportedDistribution I G} (hT : ρ.IsGFinite T) (x : ℂ ⊗[ℝ] GroupLieAlgebra I G) :
    ρ.IsGFinite (B x T) := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  let Ad : Representation ℂ K (ℂ ⊗[ℝ] GroupLieAlgebra I G) :=
    (Representation.baseChange ℂ (Lie.adjointRepresentation ℝ I G)).comp K.subtype
  have hB' (k : K) (x : ℂ ⊗[ℝ] GroupLieAlgebra I G) (S : CompactlySupportedDistribution I G) :
      B (Ad k x) (ρ k S) = ρ k (B x S) := by
    induction x with
    | tmul c X => simp [Ad, hB, -Lie.adjointContinuousLinearMap_apply]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  simpa using ((Representation.IsGFinite.of_finiteDimensional (ρ := Ad) x).tmul hT).map
    (.tprodLift Ad ρ ρ B hB')

omit [CompactSpace K] in
private theorem supportedOn_ofLieAlgebra (X : GroupLieAlgebra I G) :
    ofLieAlgebra X ∈ supportedOn (K : Set G) :=
  supportedOn_mono (singleton_subset_iff.2 K.one_mem) (ofLieAlgebra_mem_supportedOn X)

private theorem ofLieAlgebra_mul_mem (X : GroupLieAlgebra I G)
    {T : CompactlySupportedDistribution I G}
    (hT : T ∈ archimedeanHeckeAlgebra I K) :
    ofLieAlgebra X * T ∈ archimedeanHeckeAlgebra I K := by
  obtain ⟨hs, hl, hr⟩ := mem_archimedeanHeckeAlgebra_iff.1 hT
  refine mem_archimedeanHeckeAlgebra_iff.2
    ⟨mul_mem_supportedOn_subgroup (supportedOn_ofLieAlgebra X) hs, ?_,
      isGFinite_rightTranslation_mul hr _⟩
  -- Left multiplication by `𝔤` is covariant because `δ_k * X = Ad(k) X * δ_k`.
  simpa using isGFinite_apply_of_covariant
    (LinearMap.mul ℂ (CompactlySupportedDistribution I G) ∘ₗ
      (ofLieAlgebra.liftBaseChange ℂ).toLinearMap)
    (fun k c X T ↦ by
      simp [← mul_assoc, delta_mul_ofLieAlgebra, -Lie.adjointContinuousLinearMap_apply]) hl (1 ⊗ₜ X)

private theorem mul_ofLieAlgebra_mem (X : GroupLieAlgebra I G)
    {T : CompactlySupportedDistribution I G}
    (hT : T ∈ archimedeanHeckeAlgebra I K) :
    T * ofLieAlgebra X ∈ archimedeanHeckeAlgebra I K := by
  obtain ⟨hs, hl, hr⟩ := mem_archimedeanHeckeAlgebra_iff.1 hT
  refine mem_archimedeanHeckeAlgebra_iff.2
    ⟨mul_mem_supportedOn_subgroup hs (supportedOn_ofLieAlgebra X),
      isGFinite_leftTranslation_mul hl _, ?_⟩
  -- Right multiplication by `𝔤` is covariant because `X * δ_{k⁻¹} = δ_{k⁻¹} * Ad(k) X`.
  have h (k : K) (X : GroupLieAlgebra I G) : ofLieAlgebra X * delta (k : G)⁻¹ =
      delta (k : G)⁻¹ * ofLieAlgebra (Lie.adjointContinuousLinearMap (I := I) (k : G) X) := by
    rw [delta_mul_ofLieAlgebra, Lie.adjointContinuousLinearMap_inv_adjointContinuousLinearMap]
  simpa using isGFinite_apply_of_covariant
    ((LinearMap.mul ℂ (CompactlySupportedDistribution I G)).flip ∘ₗ
      (ofLieAlgebra.liftBaseChange ℂ).toLinearMap)
    (fun k c X T ↦ by simp [mul_assoc, h, -Lie.adjointContinuousLinearMap_apply]) hr (1 ⊗ₜ X)

/-- The Hecke algebra is stable under multiplication by the enveloping algebra on the left. -/
theorem ofEnvelopingAlgebra_mul_mem_archimedeanHeckeAlgebra
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    {T : CompactlySupportedDistribution I G}
    (hT : T ∈ archimedeanHeckeAlgebra I K) :
    ofEnvelopingAlgebra u * T ∈ archimedeanHeckeAlgebra I K := by
  let A : Subalgebra ℂ (CompactlySupportedDistribution I G) :=
    { carrier := {S | ∀ T ∈ archimedeanHeckeAlgebra I K, S * T ∈ archimedeanHeckeAlgebra I K}
      mul_mem' := fun {R S} hR hS T hT ↦ by rw [mul_assoc]; exact hR _ (hS T hT)
      add_mem' := fun {R S} hR hS T hT ↦ by rw [add_mul]; exact add_mem (hR T hT) (hS T hT)
      algebraMap_mem' := fun c T hT ↦ by rw [← Algebra.smul_def]; exact SMulMemClass.smul_mem c hT }
  exact ofEnvelopingAlgebra_mem (A := A) (fun X _ ↦ ofLieAlgebra_mul_mem X) u T hT

/-- The Hecke algebra is stable under multiplication by the enveloping algebra on the right. -/
theorem mul_ofEnvelopingAlgebra_mem_archimedeanHeckeAlgebra {T : CompactlySupportedDistribution I G}
    (hT : T ∈ archimedeanHeckeAlgebra I K)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    T * ofEnvelopingAlgebra u ∈ archimedeanHeckeAlgebra I K := by
  let A : Subalgebra ℂ (CompactlySupportedDistribution I G) :=
    { carrier := {S | ∀ T ∈ archimedeanHeckeAlgebra I K, T * S ∈ archimedeanHeckeAlgebra I K}
      mul_mem' := fun {R S} hR hS T hT ↦ by rw [← mul_assoc]; exact hS _ (hR T hT)
      add_mem' := fun {R S} hR hS T hT ↦ by rw [mul_add]; exact add_mem (hR T hT) (hS T hT)
      algebraMap_mem' := fun c T hT ↦ by
        rw [← Algebra.commutes, ← Algebra.smul_def]; exact SMulMemClass.smul_mem c hT }
  exact ofEnvelopingAlgebra_mem (A := A) (fun X _ ↦ mul_ofLieAlgebra_mem X) u T hT

end EnvelopingAlgebra

/-! ### Densities of representative functions -/

section HaarDensity

variable [IsTopologicalGroup G] [MeasurableSpace K] [BorelSpace K]

/-- **The density of a representative function belongs to the Hecke algebra.** -/
theorem haarDensity_mem_archimedeanHeckeAlgebra {a : C(K, ℂ)}
    (ha : a ∈ representativeSubmodule ℂ K) : haarDensity I K a ∈ archimedeanHeckeAlgebra I K := by
  have := finiteDimensional_span_range_comp_mulLeft ha fun k : K ↦ k⁻¹
  have := finiteDimensional_span_range_comp_mulRight ha
  refine mem_archimedeanHeckeAlgebra_iff.2 ⟨haarDensity_mem_supportedOn a, ?_, ?_⟩
  · exact .of_apply_eq (haarDensity I K) (u := fun k : K ↦ a.comp (ContinuousMap.mulLeft k⁻¹))
      fun k ↦ by simpa using delta_mul_haarDensity k a
  · refine .of_apply_eq (haarDensity I K) (u := fun k : K ↦ a.comp (ContinuousMap.mulRight k))
      fun k ↦ ?_
    simpa using haarDensity_mul_delta (I := I) a k⁻¹

end HaarDensity

variable (I K) in
/-- The Hecke algebra is not zero: it contains the normalized Haar measure of `K`. -/
theorem archimedeanHeckeAlgebra_ne_bot : archimedeanHeckeAlgebra I K ≠ ⊥ := by
  intro h
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  let _ : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  have h1 : haarDensity I K 1 ∈ archimedeanHeckeAlgebra I K :=
    haarDensity_mem_archimedeanHeckeAlgebra (one_mem_representativeSubmodule ℂ K)
  rw [h, NonUnitalAlgebra.mem_bot] at h1
  have h2 : haarDensity I K 1 (.const 1) = 0 := by simp [h1]
  simp at h2

/-! ### The comparison map -/

section Comparison

variable [IsTopologicalGroup G] [MeasurableSpace K] [BorelSpace K]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable (I K) in
/-- The linear map `U(𝔤_ℂ) ⊗ 𝓡(K) → H(𝔤, K)` which sends `u ⊗ a` to the convolution `u * (a · dk)`.
It is only a linear map. To multiply two values `u * (a · dk)` and `v * (b · dk)` one first moves
`a · dk` past `v` through the adjoint action of `K` on `U(𝔤_ℂ)`; the densities then multiply by
convolution on `K`. -/
def archimedeanHeckeAlgebra.ofTensor :
    UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) ⊗[ℂ] representativeSubmodule ℂ K →ₗ[ℂ]
      archimedeanHeckeAlgebra I K :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ
    (fun u a ↦ ⟨ofEnvelopingAlgebra u * haarDensity I K a,
      ofEnvelopingAlgebra_mul_mem_archimedeanHeckeAlgebra u
        (haarDensity_mem_archimedeanHeckeAlgebra a.property)⟩)
    (fun u v a ↦ Subtype.ext <| by simp [add_mul])
    (fun c u a ↦ Subtype.ext <| by simp)
    (fun u a b ↦ Subtype.ext <| by simp [mul_add])
    (fun c u a ↦ Subtype.ext <| by simp)

/-- The value of the comparison map on `u ⊗ a` is the convolution `u * (a · dk)`. -/
@[simp]
theorem archimedeanHeckeAlgebra.coe_ofTensor_tmul
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (a : representativeSubmodule ℂ K) :
    (ofTensor I K (u ⊗ₜ a) : CompactlySupportedDistribution I G) =
      ofEnvelopingAlgebra u * haarDensity I K a :=
  (rfl)

end Comparison

end TauCeti
