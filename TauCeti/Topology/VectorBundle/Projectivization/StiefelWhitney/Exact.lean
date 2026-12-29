/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Projectivization.StiefelWhitney.Subbundle
public import TauCeti.Topology.VectorBundle.Riemannian.WithFiberMetric
import TauCeti.Algebra.DirectSum.MulApply
import TauCeti.LinearAlgebra.Exact
import TauCeti.Topology.VectorBundle.ConstantRank

/-!
# Stiefel–Whitney classes in short exact sequences

Let `0 → E' → E → E'' → 0` be a short exact sequence of real vector bundles over a compact space.
Then `w(E) = w(E') w(E'')` (`TauCeti.totalStiefelWhitneyClass_eq_mul_of_exact`): the orthogonal
complement of the image of `E'` in `E` projects isomorphically onto `E''`, so this is the Whitney
product formula for a subbundle and its orthogonal complement. No splitting of the sequence has to
be given.

In degree two the formula reads `w₂(E) = w₂(E') + w₁(E') w₁(E'') + w₂(E'')`. When `w₁(E'') = 0`,
for instance when `E''` underlies a complex bundle, the middle term vanishes and `w₂` is additive
(`TauCeti.stiefelWhitneyClass_two_eq_add_of_exact`). The version
`TauCeti.stiefelWhitneyClass_withFiberMetric_two_eq_add_of_exact` applies to bundles without norms
on their fibres, such as tangent bundles, with any continuous Riemannian metrics.

## References

* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press, 1974, Section 4 and Theorem 3.3.
-/

public section

noncomputable section

open Bundle Module DirectSum Function

namespace TauCeti

variable {B : Type} [TopologicalSpace B] [CompactSpace B]
  {F F' F'' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  [NormedAddCommGroup F''] [NormedSpace ℝ F''] [FiniteDimensional ℝ F'']
  {E E' E'' : B → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E]
  [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  [ContinuousFiberNorm F' E']
  [∀ x, NormedAddCommGroup (E'' x)] [∀ x, InnerProductSpace ℝ (E'' x)]
  [TopologicalSpace (TotalSpace F'' E'')] [FiberBundle F'' E''] [VectorBundle ℝ F'' E'']
  [ContinuousFiberNorm F'' E'']
  {V V' V'' : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  [Fact (finrank ℝ V = finrank ℝ F)]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V'] [FiniteDimensional ℝ V']
  [Fact (finrank ℝ V' = finrank ℝ F')]
  [NormedAddCommGroup V''] [InnerProductSpace ℝ V''] [CompleteSpace V'']
  [FiniteDimensional ℝ V''] [Fact (finrank ℝ V'' = finrank ℝ F'')]

/-- **The Whitney product formula for a short exact sequence** `0 → E' → E → E'' → 0` of vector
bundles: `w(E) = w(E') w(E'')`. -/
theorem totalStiefelWhitneyClass_eq_mul_of_exact {φ : ∀ x, E' x →L[ℝ] E x}
    {ψ : ∀ x, E x →L[ℝ] E'' x}
    (hφ : Continuous fun p : TotalSpace F' E' ↦ TotalSpace.mk' F p.proj (φ p.proj p.snd))
    (hψ : Continuous fun p : TotalSpace F E ↦ TotalSpace.mk' F'' p.proj (ψ p.proj p.snd))
    (hinj : ∀ x, Injective (φ x)) (hsurj : ∀ x, Surjective (ψ x))
    (hex : ∀ x, (φ x).range = (ψ x).ker) :
    totalStiefelWhitneyClass F E V =
      totalStiefelWhitneyClass F' E' V' * totalStiefelWhitneyClass F'' E'' V'' := by
  obtain hB | ⟨⟨x₀⟩⟩ := isEmpty_or_nonempty B
  · have : IsEmpty (TopCat.of B) := hB
    exact Subsingleton.elim _ _
  have (x : B) : FiniteDimensional ℝ (E x) := VectorBundle.finiteDimensional ℝ F E x
  have hW := hasLocalSubbundleFrames_range_of_injective ((continuous_hom_bundle_iff φ).2 hφ) hinj
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (finrank ℝ F'))) = finrank ℝ F') := ⟨by simp⟩
  rw [hW.totalStiefelWhitneyClass_eq_mul_orthogonal,
    hW.totalStiefelWhitneyClass_eq_of_range_eq (φ := fun x ↦ (φ x).toLinearMap) hinj
      (fun _ ↦ rfl) hφ,
    totalStiefelWhitneyClass_modelSpace_eq (V := EuclideanSpace ℝ (Fin (finrank ℝ F')))
      (V' := V')]
  congr 1
  -- The orthogonal complement of the image has the rank of `E''`, which is read at `x₀`.
  have hrank : finrank ℝ F - finrank ℝ F' = finrank ℝ F'' := by
    have h := LinearMap.finrank_eq_finrank_range_add_finrank_range_of_exact (φ x₀).toLinearMap
      (ψ x₀).toLinearMap (LinearMap.exact_iff.2 (hex x₀).symm)
    rw [LinearMap.finrank_range_of_inj (hinj x₀), LinearMap.range_eq_top.2 (hsurj x₀), finrank_top,
      VectorBundle.finrank_eq ℝ F E x₀, VectorBundle.finrank_eq ℝ F' E' x₀,
      VectorBundle.finrank_eq ℝ F'' E'' x₀] at h
    lia
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (finrank ℝ F - finrank ℝ F'))) =
    finrank ℝ F'') := ⟨by simp [hrank]⟩
  rw [hW.orthogonal.totalStiefelWhitneyClass_eq_of_bijective_domRestrict hψ fun x ↦ ?_,
    totalStiefelWhitneyClass_modelSpace_eq
      (V := EuclideanSpace ℝ (Fin (finrank ℝ F - finrank ℝ F'))) (V' := V'')]
  -- The kernel of `ψ x` is complementary to the orthogonal complement of the range of `φ x`.
  have hc : IsCompl (φ x).rangeᗮ (ψ x).ker := by
    rw [← hex x]
    exact (Submodule.isCompl_orthogonal _).symm
  exact ⟨LinearMap.injective_domRestrict_iff.2 hc.disjoint,
    (LinearMap.surjective_domRestrict_iff (hsurj x)).2 hc.codisjoint⟩

/-- **Additivity of `w₂` in a short exact sequence** `0 → E' → E → E'' → 0` with `w₁(E'') = 0`:
`w₂(E) = w₂(E') + w₂(E'')`. -/
theorem stiefelWhitneyClass_two_eq_add_of_exact {φ : ∀ x, E' x →L[ℝ] E x}
    {ψ : ∀ x, E x →L[ℝ] E'' x}
    (hφ : Continuous fun p : TotalSpace F' E' ↦ TotalSpace.mk' F p.proj (φ p.proj p.snd))
    (hψ : Continuous fun p : TotalSpace F E ↦ TotalSpace.mk' F'' p.proj (ψ p.proj p.snd))
    (hinj : ∀ x, Injective (φ x)) (hsurj : ∀ x, Surjective (ψ x))
    (hex : ∀ x, (φ x).range = (ψ x).ker) (h₁ : stiefelWhitneyClass F'' E'' V'' 1 = 0) :
    stiefelWhitneyClass F E V 2 =
      stiefelWhitneyClass F' E' V' 2 + stiefelWhitneyClass F'' E'' V'' 2 := by
  rw [← totalStiefelWhitneyClass_apply, ← totalStiefelWhitneyClass_apply,
    totalStiefelWhitneyClass_eq_mul_of_exact (V' := V') (V'' := V'') hφ hψ hinj hsurj hex,
    mul_apply_eq_sum_antidiagonal]
  simp [Finset.Nat.antidiagonal_succ, totalStiefelWhitneyClass_apply, h₁, stiefelWhitneyClass_zero,
    add_comm]

section WithFiberMetric

variable {E E' E'' : B → Type}
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [TopologicalSpace (TotalSpace F' E')] [∀ x, TopologicalSpace (E' x)] [∀ x, AddCommGroup (E' x)]
  [∀ x, Module ℝ (E' x)] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  [TopologicalSpace (TotalSpace F'' E'')] [∀ x, TopologicalSpace (E'' x)]
  [∀ x, AddCommGroup (E'' x)] [∀ x, Module ℝ (E'' x)] [FiberBundle F'' E'']
  [VectorBundle ℝ F'' E'']

/-- **Additivity of `w₂` in a short exact sequence** `0 → E' → E → E'' → 0` with `w₁(E'') = 0`, for
vector bundles without norms on their fibres. The classes are computed with arbitrary continuous
Riemannian metrics on the three bundles. -/
theorem stiefelWhitneyClass_withFiberMetric_two_eq_add_of_exact
    (g : ContinuousRiemannianMetric F E) (g' : ContinuousRiemannianMetric F' E')
    (g'' : ContinuousRiemannianMetric F'' E'')
    {φ : ∀ x, E' x →L[ℝ] E x} {ψ : ∀ x, E x →L[ℝ] E'' x}
    (hφ : Continuous fun p : TotalSpace F' E' ↦ TotalSpace.mk' F p.proj (φ p.proj p.snd))
    (hψ : Continuous fun p : TotalSpace F E ↦ TotalSpace.mk' F'' p.proj (ψ p.proj p.snd))
    (hinj : ∀ x, Injective (φ x)) (hsurj : ∀ x, Surjective (ψ x))
    (hex : ∀ x, (φ x).range = (ψ x).ker)
    (h₁ : stiefelWhitneyClass F'' (WithFiberMetric g'') V'' 1 = 0) :
    stiefelWhitneyClass F (WithFiberMetric g) V 2 =
      stiefelWhitneyClass F' (WithFiberMetric g') V' 2 +
        stiefelWhitneyClass F'' (WithFiberMetric g'') V'' 2 :=
  -- The fibres carrying a metric are the original ones, with the same total space.
  let φ' (x : B) : WithFiberMetric g' x →L[ℝ] WithFiberMetric g x := φ x
  let ψ' (x : B) : WithFiberMetric g x →L[ℝ] WithFiberMetric g'' x := ψ x
  stiefelWhitneyClass_two_eq_add_of_exact (φ := φ') (ψ := ψ') hφ hψ hinj hsurj hex h₁

end WithFiberMetric

end TauCeti
