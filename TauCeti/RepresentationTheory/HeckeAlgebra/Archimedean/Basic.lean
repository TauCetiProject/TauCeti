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
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic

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

* `TauCeti.LieDistribution.leftTranslation`, `TauCeti.LieDistribution.rightTranslation`: the two
  actions of `G` on its compactly supported distributions.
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
open scoped ContDiff LieGroup Manifold Pointwise TensorProduct TauCeti.ManifoldWeakWhitney

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [SigmaCompactSpace G]

namespace LieDistribution

/-! ### Translations -/

variable (I G) in
/-- The left translation action of `G` on its compactly supported distributions,
`T ↦ δ_g * T`. -/
def leftTranslation : Representation ℂ G (LieDistribution I G) where
  toFun g := LinearMap.mulLeft ℂ (delta g)
  map_one' := by ext1 T; simp
  map_mul' g h := by ext1 T; simp

variable (I G) in
/-- The right translation action of `G` on its compactly supported distributions,
`T ↦ T * δ_{g⁻¹}`. -/
def rightTranslation : Representation ℂ G (LieDistribution I G) where
  toFun g := LinearMap.mulRight ℂ (delta g⁻¹)
  map_one' := by ext1 T; simp
  map_mul' g h := by ext1 T; simp [mul_assoc]

/-- Left translation by `g` is convolution with the point mass at `g` on the left. -/
@[simp]
theorem leftTranslation_apply (g : G) (T : LieDistribution I G) :
    leftTranslation I G g T = delta g * T :=
  (rfl)

/-- Right translation by `g` is convolution with the point mass at `g⁻¹` on the right. -/
@[simp]
theorem rightTranslation_apply (g : G) (T : LieDistribution I G) :
    rightTranslation I G g T = T * delta g⁻¹ :=
  (rfl)

end LieDistribution

open LieDistribution

/-! ### The Hecke algebra -/

/-- The distributions supported on a compact subgroup are closed under convolution. -/
private theorem mul_mem_supportedOn_subgroup {K : Subgroup G} [CompactSpace K]
    {S T : LieDistribution I G} (hS : S ∈ supportedOn (K : Set G))
    (hT : T ∈ supportedOn (K : Set G)) : S * T ∈ supportedOn (K : Set G) := by
  have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.2 ‹_›
  simpa using mul_mem_supportedOn hK hK hS hT

/-- Multiplying on the right preserves finiteness under left translations. -/
private theorem isGFinite_leftTranslation_mul {K : Subgroup G} {S : LieDistribution I G}
    (hS : Representation.IsGFinite ((leftTranslation I G).comp K.subtype) S)
    (T : LieDistribution I G) :
    Representation.IsGFinite ((leftTranslation I G).comp K.subtype) (S * T) := by
  have := (Representation.isGFinite_iff _ S).1 hS
  exact .of_apply_eq (LinearMap.mulRight ℂ T)
    (u := fun k ↦ (leftTranslation I G).comp K.subtype k S) fun k ↦ by simp [mul_assoc]

/-- Multiplying on the left preserves finiteness under right translations. -/
private theorem isGFinite_rightTranslation_mul {K : Subgroup G} {T : LieDistribution I G}
    (hT : Representation.IsGFinite ((rightTranslation I G).comp K.subtype) T)
    (S : LieDistribution I G) :
    Representation.IsGFinite ((rightTranslation I G).comp K.subtype) (S * T) := by
  have := (Representation.isGFinite_iff _ T).1 hT
  exact .of_apply_eq (LinearMap.mulLeft ℂ S)
    (u := fun k ↦ (rightTranslation I G).comp K.subtype k T) fun k ↦ by simp [mul_assoc]

variable (I) in
/-- **The archimedean Hecke algebra** `H(𝔤, K)` of a Lie group `G` and a compact subgroup `K`: the
distributions supported on `K` which are finite under left and under right translation by `K`, with
convolution as product. -/
def archimedeanHeckeAlgebra (K : Subgroup G) [CompactSpace K] :
    NonUnitalSubalgebra ℂ (LieDistribution I G) where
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
theorem mem_archimedeanHeckeAlgebra_iff {T : LieDistribution I G} :
    T ∈ archimedeanHeckeAlgebra I K ↔ T ∈ supportedOn (K : Set G) ∧
      Representation.IsGFinite ((leftTranslation I G).comp K.subtype) T ∧
      Representation.IsGFinite ((rightTranslation I G).comp K.subtype) T := by
  rw [← Representation.mem_gFiniteSubmodule, ← Representation.mem_gFiniteSubmodule]
  exact Iff.rfl

/-- The Hecke algebra is stable under left translation by `K`. -/
theorem delta_mul_mem_archimedeanHeckeAlgebra {k : G} (hk : k ∈ K) {T : LieDistribution I G}
    (hT : T ∈ archimedeanHeckeAlgebra I K) : delta k * T ∈ archimedeanHeckeAlgebra I K := by
  obtain ⟨hs, hl, hr⟩ := mem_archimedeanHeckeAlgebra_iff.1 hT
  exact mem_archimedeanHeckeAlgebra_iff.2
    ⟨mul_mem_supportedOn_subgroup (delta_mem_supportedOn hk) hs, by simpa using hl.apply ⟨k, hk⟩,
      isGFinite_rightTranslation_mul hr _⟩

/-- The Hecke algebra is stable under right translation by `K`. -/
theorem mul_delta_mem_archimedeanHeckeAlgebra {k : G} (hk : k ∈ K) {T : LieDistribution I G}
    (hT : T ∈ archimedeanHeckeAlgebra I K) : T * delta k ∈ archimedeanHeckeAlgebra I K := by
  obtain ⟨hs, hl, hr⟩ := mem_archimedeanHeckeAlgebra_iff.1 hT
  exact mem_archimedeanHeckeAlgebra_iff.2
    ⟨mul_mem_supportedOn_subgroup hs (delta_mem_supportedOn hk),
      isGFinite_leftTranslation_mul hl _, by simpa using hr.apply ⟨k⁻¹, inv_mem hk⟩⟩

/-! ### The enveloping algebra -/

section EnvelopingAlgebra

variable [CompleteSpace E]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The complex span of the derivatives at the identity, as the range of a linear map on the
finite-dimensional space `ℂ ⊗ 𝔤`. -/
private def lieRange (I : ModelWithCorners ℝ E H) (G : Type*) [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [SigmaCompactSpace G] :
    Submodule ℂ (LieDistribution I G) :=
  LinearMap.range ((ofLieAlgebra (I := I) (G := G)).liftBaseChange ℂ).toLinearMap

private theorem ofLieAlgebra_mem_lieRange (X : GroupLieAlgebra I G) :
    ofLieAlgebra X ∈ lieRange I G :=
  ⟨1 ⊗ₜ X, by simp⟩

private theorem lieRange_fg : (lieRange I G).FG := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  exact Submodule.fg_range _

omit [CompactSpace K] in
private theorem supportedOn_ofLieAlgebra (X : GroupLieAlgebra I G) :
    ofLieAlgebra X ∈ supportedOn (K : Set G) :=
  supportedOn_mono (singleton_subset_iff.2 K.one_mem) (ofLieAlgebra_mem_supportedOn X)

private theorem ofLieAlgebra_mul_mem (X : GroupLieAlgebra I G) {T : LieDistribution I G}
    (hT : T ∈ archimedeanHeckeAlgebra I K) :
    ofLieAlgebra X * T ∈ archimedeanHeckeAlgebra I K := by
  obtain ⟨hs, hl, hr⟩ := mem_archimedeanHeckeAlgebra_iff.1 hT
  refine mem_archimedeanHeckeAlgebra_iff.2
    ⟨mul_mem_supportedOn_subgroup (supportedOn_ofLieAlgebra X) hs, ?_,
      isGFinite_rightTranslation_mul hr _⟩
  -- By `δ_k * X = Ad(k) X * δ_k`, the translates lie in the product of `𝔤` and the span of those
  -- of `T`.
  have : FiniteDimensional ℂ (lieRange I G * Submodule.span ℂ
      (range fun k : K ↦ (leftTranslation I G).comp K.subtype k T) : Submodule ℂ _) :=
    Module.Finite.of_fg (lieRange_fg.mul
      (Module.Finite.iff_fg.1 ((Representation.isGFinite_iff _ T).1 hl)))
  refine .of_forall_apply_mem (W := lieRange I G * Submodule.span ℂ
    (range fun k : K ↦ (leftTranslation I G).comp K.subtype k T)) fun k ↦ ?_
  have h : (leftTranslation I G).comp K.subtype k (ofLieAlgebra X * T) =
      ofLieAlgebra (Lie.adjointContinuousLinearMap (I := I) (k : G) X) *
        (leftTranslation I G).comp K.subtype k T := by
    simp [← mul_assoc, delta_mul_ofLieAlgebra]
  rw [h]
  exact Submodule.mul_mem_mul (ofLieAlgebra_mem_lieRange _) (Submodule.subset_span ⟨k, rfl⟩)

private theorem mul_ofLieAlgebra_mem (X : GroupLieAlgebra I G) {T : LieDistribution I G}
    (hT : T ∈ archimedeanHeckeAlgebra I K) :
    T * ofLieAlgebra X ∈ archimedeanHeckeAlgebra I K := by
  obtain ⟨hs, hl, hr⟩ := mem_archimedeanHeckeAlgebra_iff.1 hT
  refine mem_archimedeanHeckeAlgebra_iff.2
    ⟨mul_mem_supportedOn_subgroup hs (supportedOn_ofLieAlgebra X),
      isGFinite_leftTranslation_mul hl _, ?_⟩
  have : FiniteDimensional ℂ (Submodule.span ℂ
      (range fun k : K ↦ (rightTranslation I G).comp K.subtype k T) * lieRange I G :
        Submodule ℂ _) :=
    Module.Finite.of_fg ((Module.Finite.iff_fg.1
      ((Representation.isGFinite_iff _ T).1 hr)).mul lieRange_fg)
  refine .of_forall_apply_mem (W := Submodule.span ℂ
    (range fun k : K ↦ (rightTranslation I G).comp K.subtype k T) * lieRange I G) fun k ↦ ?_
  have h : (rightTranslation I G).comp K.subtype k (T * ofLieAlgebra X) =
      (rightTranslation I G).comp K.subtype k T *
        ofLieAlgebra (Lie.adjointContinuousLinearMap (I := I) (k : G) X) := by
    have hk : ofLieAlgebra X * delta (k : G)⁻¹ = delta (k : G)⁻¹ *
        ofLieAlgebra (Lie.adjointContinuousLinearMap (I := I) (k : G) X) := by
      rw [delta_mul_ofLieAlgebra, Lie.adjointContinuousLinearMap_inv_adjointContinuousLinearMap]
    simp [mul_assoc, hk]
  rw [h]
  exact Submodule.mul_mem_mul (Submodule.subset_span ⟨k, rfl⟩) (ofLieAlgebra_mem_lieRange _)

/-- The Hecke algebra is stable under multiplication by the enveloping algebra on the left. -/
theorem ofEnvelopingAlgebra_mul_mem_archimedeanHeckeAlgebra
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) {T : LieDistribution I G}
    (hT : T ∈ archimedeanHeckeAlgebra I K) :
    ofEnvelopingAlgebra u * T ∈ archimedeanHeckeAlgebra I K := by
  let A : Subalgebra ℂ (LieDistribution I G) :=
    { carrier := {S | ∀ T ∈ archimedeanHeckeAlgebra I K, S * T ∈ archimedeanHeckeAlgebra I K}
      mul_mem' := fun {R S} hR hS T hT ↦ by rw [mul_assoc]; exact hR _ (hS T hT)
      add_mem' := fun {R S} hR hS T hT ↦ by rw [add_mul]; exact add_mem (hR T hT) (hS T hT)
      algebraMap_mem' := fun c T hT ↦ by rw [← Algebra.smul_def]; exact SMulMemClass.smul_mem c hT }
  exact ofEnvelopingAlgebra_mem (A := A) (fun X _ ↦ ofLieAlgebra_mul_mem X) u T hT

/-- The Hecke algebra is stable under multiplication by the enveloping algebra on the right. -/
theorem mul_ofEnvelopingAlgebra_mem_archimedeanHeckeAlgebra {T : LieDistribution I G}
    (hT : T ∈ archimedeanHeckeAlgebra I K)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    T * ofEnvelopingAlgebra u ∈ archimedeanHeckeAlgebra I K := by
  let A : Subalgebra ℂ (LieDistribution I G) :=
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
  have := finiteDimensional_span_range_comp_mulLeft ha
  have := finiteDimensional_span_range_comp_mulRight ha
  refine mem_archimedeanHeckeAlgebra_iff.2 ⟨haarDensity_mem_supportedOn a, ?_, ?_⟩
  · have : FiniteDimensional ℂ (Submodule.span ℂ
        (range fun k : K ↦ a.comp (ContinuousMap.mulLeft k⁻¹))) :=
      Submodule.finiteDimensional_of_le (Submodule.span_mono (range_comp_subset_range (·⁻¹)
        fun k : K ↦ a.comp (ContinuousMap.mulLeft k)))
    exact .of_apply_eq (haarDensity I K) (u := fun k : K ↦ a.comp (ContinuousMap.mulLeft k⁻¹))
      fun k ↦ delta_mul_haarDensity k a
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

variable [CompleteSpace E] [IsTopologicalGroup G] [MeasurableSpace K] [BorelSpace K]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable (I K) in
/-- The linear map `U(𝔤_ℂ) ⊗ 𝓡(K) → H(𝔤, K)` which sends `u ⊗ a` to the convolution `u * (a · dk)`.
It is not multiplicative for the tensor product multiplication: the product of two values is
governed by the adjoint action of `K` on `U(𝔤_ℂ)`. -/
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
    (ofTensor I K (u ⊗ₜ a) : LieDistribution I G) = ofEnvelopingAlgebra u * haarDensity I K a :=
  (rfl)

end Comparison

end TauCeti
