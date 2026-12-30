/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Projectivization.Realification.StiefelWhitney
public import TauCeti.Topology.VectorBundle.Riemannian.WithFiberMetric
import TauCeti.Topology.VectorBundle.ConstantRank
import TauCeti.Topology.VectorBundle.Subbundle.Orthogonal
import TauCeti.Topology.VectorBundle.TrivialEmbedding
import TauCeti.LinearAlgebra.Complex.Finrank

/-!
# Stiefel–Whitney classes of a complex bundle with a chosen real metric

Let `E` be a complex vector bundle over a compact Hausdorff space, with a continuous Riemannian
metric `g` on its underlying real bundle. The metric need not be Hermitian, and the fibres of `E`
need no norm of their own. Then `w₂(E, g)` is the reduction modulo two of the first Chern class
(`TauCeti.`
`stiefelWhitneyClass_withFiberMetric_two_eq_singularCohomologyRingCoefficientMap_firstChernClass`)
and the odd classes vanish (`TauCeti.stiefelWhitneyClass_withFiberMetric_two_mul_add_one_eq_zero`).

For a bundle with Hermitian fibres these are computations on the projectivization. In general `E`
embeds in a trivial bundle `B × ℂᴺ`, so it is isomorphic to a subbundle with Hermitian fibres, and
both sides only depend on the isomorphism class.

## References

* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press, 1974, Problem 14-B.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Bundle Module Function

namespace TauCeti

attribute [local instance 1100] ModuleCat.instLinear

variable {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [FiniteDimensional ℂ F] [FiniteDimensional ℝ F]
  {E : B → Type} [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, IsScalarTower ℝ ℂ (E x)] [FiberBundle F E] [VectorBundle ℂ F E] [VectorBundle ℝ F E]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [FiniteDimensional ℝ W] [Fact (finrank ℝ W = finrank ℝ F)]

/-- The formulas for `w₂` and for the odd classes hold for `E` as soon as `E` is isomorphic to a
complex bundle with Hermitian fibres. -/
private theorem stiefelWhitneyClass_withFiberMetric_of_hermitian
    (g : ContinuousRiemannianMetric F E) {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℂ F']
    [NormedSpace ℝ F'] (hrank : finrank ℝ F = finrank ℝ F') [FiniteDimensional ℂ F']
    [FiniteDimensional ℝ F']
    {E' : B → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℂ (E' x)]
    [∀ x, InnerProductSpace ℝ (E' x)] [∀ x, IsScalarTower ℝ ℂ (E' x)]
    [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℂ F' E']
    [VectorBundle ℝ F' E'] [ContinuousFiberNorm F' E'] {Φ : ∀ x, E x ≃L[ℂ] E' x}
    (hΦ : Continuous fun p : TotalSpace F E ↦ TotalSpace.mk' F' p.proj (Φ p.proj p.snd)) :
    stiefelWhitneyClass F (WithFiberMetric g) W 2 =
      (TopCat.of B).singularCohomologyRingCoefficientMap (Int.castRingHom (ZMod 2)) 2
        ((TopCat.of B).uliftIntegralCohomologyEquiv 2 (firstChernClass F E)) ∧
    ∀ i, stiefelWhitneyClass F (WithFiberMetric g) W (2 * i + 1) = 0 := by
  let Ψ (x : B) : WithFiberMetric g x ≃L[ℝ] E' x :=
    (WithFiberMetric.toWithFiberMetric g x).symm.trans ((Φ x).restrictScalars' ℝ)
  have hΨ : Continuous fun p : TotalSpace F (WithFiberMetric g) ↦
      TotalSpace.mk' F' p.proj (Ψ p.proj p.snd) := hΦ.congr fun p ↦ by
    simp [Ψ, WithFiberMetric.toWithFiberMetric_symm_apply]
  have : Fact (finrank ℝ W = finrank ℝ F') := ⟨(Fact.out : finrank ℝ W = finrank ℝ F).trans hrank⟩
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [stiefelWhitneyClass_eq_of_continuousLinearEquiv hΨ,
      stiefelWhitneyClass_two_eq_singularCohomologyRingCoefficientMap_firstChernClass,
      firstChernClass_eq_of_fiberwise hΦ]
  · rw [stiefelWhitneyClass_eq_of_continuousLinearEquiv hΨ,
      stiefelWhitneyClass_two_mul_add_one_eq_zero]

/-- The formulas for `w₂` and for the odd classes of a complex bundle, by an embedding in a trivial
bundle `B × ℂᴺ`. -/
private theorem stiefelWhitneyClass_withFiberMetric_aux (g : ContinuousRiemannianMetric F E) :
    stiefelWhitneyClass F (WithFiberMetric g) W 2 =
      (TopCat.of B).singularCohomologyRingCoefficientMap (Int.castRingHom (ZMod 2)) 2
        ((TopCat.of B).uliftIntegralCohomologyEquiv 2 (firstChernClass F E)) ∧
    ∀ i, stiefelWhitneyClass F (WithFiberMetric g) W (2 * i + 1) = 0 := by
  obtain ⟨N, j₀, hj₀, hinj₀⟩ := exists_continuous_injective_fin_of_compactSpace (𝕜 := ℂ) (F := F)
    (E := E)
  -- `E` is isomorphic to the image `S` of an embedding `j` in a trivial Hermitian bundle.
  let T := (EuclideanSpace.equiv (Fin N) ℂ).symm
  let j (x : B) : E x →L[ℂ] Bundle.Trivial B (EuclideanSpace ℂ (Fin N)) x :=
    T.toContinuousLinearMap.comp (j₀ x)
  have hinj (x : B) : Injective (j x) := T.injective.comp (hinj₀ x)
  have hj : Continuous fun p : TotalSpace F E ↦
      TotalSpace.mk' (EuclideanSpace ℂ (Fin N)) p.proj (j p.proj p.snd) :=
    (Bundle.Trivial.homeomorphProd B _).symm.continuous.comp
      ((FiberBundle.continuous_proj F E).prodMk (T.continuous.comp hj₀))
  have hS := hasLocalSubbundleFrames_range_of_injective ((continuous_hom_bundle_iff j).2 hj) hinj
  let S (x : B) := (j x).range
  let := subbundleTopology (EuclideanSpace ℂ (Fin N)) (F' := Fin (finrank ℂ F) → ℂ) S
  let := hS.fiberBundle
  have := hS.vectorBundle
  have := continuousFiberNorm_subbundle (EuclideanSpace ℂ (Fin N)) (Fin (finrank ℂ F) → ℂ) S
  have (x : B) : FiniteDimensional ℂ (E x) := VectorBundle.finiteDimensional ℂ F E x
  have (x : B) : IsTopologicalAddGroup (E x) := VectorBundle.isTopologicalAddGroup ℂ F E x
  have (x : B) : ContinuousSMul ℂ (E x) := VectorBundle.continuousSMul ℂ F E x
  have (x : B) : T2Space (E x) :=
    (VectorBundle.continuousLinearEquivAt ℂ F E x).toHomeomorph.isEmbedding.t2Space
  let Φ (x : B) : E x ≃L[ℂ] S x :=
    (LinearEquiv.ofInjective (j x).toLinearMap (hinj x)).toContinuousLinearEquiv
  have hΦ : Continuous fun p : TotalSpace F E ↦
      TotalSpace.mk' (Fin (finrank ℂ F) → ℂ) (E := fun x ↦ S x) p.proj (Φ p.proj p.snd) :=
    (isEmbedding_totalSpace_subbundle (EuclideanSpace ℂ (Fin N)) (Fin (finrank ℂ F) → ℂ) S
      ).continuous_iff.2 hj
  let (x : B) : InnerProductSpace ℝ (S x) := InnerProductSpace.rclikeToReal ℂ (S x)
  have (x : B) : IsScalarTower ℝ ℂ (S x) := inferInstance
  have : VectorBundle ℝ (Fin (finrank ℂ F) → ℂ) fun x ↦ S x := VectorBundle.restrictScalars ℝ ℂ _ _
  refine stiefelWhitneyClass_withFiberMetric_of_hermitian g ?_ (E' := fun x ↦ S x) (Φ := Φ) hΦ
  rw [finrank_real_eq_two_mul_finrank_complex, finrank_real_eq_two_mul_finrank_complex]
  simp

/-- **The second Stiefel–Whitney class of a complex bundle is `c₁ mod 2`**, for any continuous
Riemannian metric on the underlying real bundle. -/
theorem
    stiefelWhitneyClass_withFiberMetric_two_eq_singularCohomologyRingCoefficientMap_firstChernClass
    (g : ContinuousRiemannianMetric F E) :
    stiefelWhitneyClass F (WithFiberMetric g) W 2 =
      (TopCat.of B).singularCohomologyRingCoefficientMap (Int.castRingHom (ZMod 2)) 2
        ((TopCat.of B).uliftIntegralCohomologyEquiv 2 (firstChernClass F E)) :=
  (stiefelWhitneyClass_withFiberMetric_aux g).1

/-- **The odd Stiefel–Whitney classes of a complex bundle vanish**, for any continuous Riemannian
metric on the underlying real bundle. -/
theorem stiefelWhitneyClass_withFiberMetric_two_mul_add_one_eq_zero
    (g : ContinuousRiemannianMetric F E) (i : ℕ) :
    stiefelWhitneyClass F (WithFiberMetric g) W (2 * i + 1) = 0 :=
  (stiefelWhitneyClass_withFiberMetric_aux g).2 i

end TauCeti
