/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Projectivization.StiefelWhitney.Total
import TauCeti.Topology.VectorBundle.ConstantRank
public import TauCeti.Topology.VectorBundle.Projectivization.StiefelWhitney.Subbundle
import TauCeti.Topology.VectorBundle.Smul
public import TauCeti.Topology.VectorBundle.Subbundle

/-!
# Stiefel–Whitney classes and nowhere vanishing sections

Let `E'` be a real vector bundle over a compact base with a continuous section `T`, and let `E` be
a bundle of rank one less with a continuous fibrewise injective linear map `φ : E → E'` whose image
misses `T`. Then `E' = ℝ T ⊕ φ E`, and the line `ℝ T` is trivial, so `E` and `E'` have the same
Stiefel–Whitney classes (`TauCeti.totalStiefelWhitneyClass_eq_of_notMem_range`). In particular this
holds when `T` vanishes nowhere and is orthogonal to the image of `φ`
(`TauCeti.stiefelWhitneyClass_eq_of_inner_eq_zero`).

## Main results

* `TauCeti.totalStiefelWhitneyClass_span_singleton_eq_one`: the line of a section has `w = 1`.
* `TauCeti.totalStiefelWhitneyClass_eq_of_notMem_range`,
  `TauCeti.stiefelWhitneyClass_eq_of_notMem_range`: `w(E') = w(E)` when `E'` is the sum of the image
  of `E` and the line of a section, for the total class and for each class.
* `TauCeti.totalStiefelWhitneyClass_eq_of_inner_eq_zero`,
  `TauCeti.stiefelWhitneyClass_eq_of_inner_eq_zero`: the case of a section orthogonal to the image
  of `E`, for the total class and for each class.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §4 (the Whitney product theorem and bundles with a nowhere zero section).
-/

public section

noncomputable section

open Bundle Module Function
open scoped InnerProductSpace

namespace TauCeti

variable {B : Type} [TopologicalSpace B] [CompactSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E]
  {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {E' : B → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  [ContinuousFiberNorm F' E']
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [FiniteDimensional ℝ V] [Fact (finrank ℝ V = finrank ℝ F)]
  {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
  [FiniteDimensional ℝ V'] [Fact (finrank ℝ V' = finrank ℝ F')]
  {T : ∀ x, E' x} {φ : ∀ x, E x →ₗ[ℝ] E' x}

omit [FiniteDimensional ℝ F'] in
/-- **The line subbundle spanned by a continuous nowhere vanishing section** is trivial, so its
total Stiefel–Whitney class is `1`. -/
theorem totalStiefelWhitneyClass_span_singleton_eq_one
    (hT : Continuous fun x ↦ TotalSpace.mk' F' x (T x)) (hT₀ : ∀ x, T x ≠ 0) :
    (hasLocalSubbundleFrames_span_singleton (𝕜 := ℝ) hT hT₀).totalStiefelWhitneyClass = 1 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 1)) = finrank ℝ ℝ) := ⟨by simp⟩
  have hsnd : Continuous fun p : TotalSpace ℝ (Trivial B ℝ) ↦ (p.snd : ℝ) :=
    continuous_snd.comp (Trivial.homeomorphProd B ℝ).continuous
  -- The trivial line maps onto `ℝ T` by `r ↦ r T`.
  rw [HasLocalSubbundleFrames.totalStiefelWhitneyClass_eq_of_range_eq _
      (F' := ℝ) (E' := Trivial B ℝ)
      (φ := fun x ↦ LinearMap.toSpanSingleton ℝ (E' x) (T x))
      (fun x ↦ smul_left_injective ℝ (hT₀ x))
      (fun x ↦ LinearMap.range_toSpanSingleton (T x))
      (hsnd.smul_totalSpace (hT.comp (FiberBundle.continuous_proj ℝ (Trivial B ℝ)))),
    totalStiefelWhitneyClass_eq_one_add_of_finrank_eq_one (finrank_self ℝ),
    stiefelWhitneyClass_trivial_eq_zero B ℝ one_ne_zero, map_zero, add_zero]

/-- **A bundle has the Stiefel–Whitney classes of a complement of a line spanned by a section.**
Let `T` be a continuous section of `E'` and `φ x : E x → E' x` continuous fibrewise injective linear
maps from a bundle of rank one less, with `T x` outside the image of `φ x`. Then `E'` is the sum of
the trivial line `ℝ T` and a copy of `E`, so `w(E') = w(E)`. -/
theorem totalStiefelWhitneyClass_eq_of_notMem_range
    (hT : Continuous fun x ↦ TotalSpace.mk' F' x (T x))
    (hφ : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F' v.proj (φ v.proj v.snd))
    (hinj : ∀ x, Injective (φ x)) (hTφ : ∀ x, T x ∉ (φ x).range)
    (hF : finrank ℝ F' = finrank ℝ F + 1) :
    totalStiefelWhitneyClass F' E' V' = totalStiefelWhitneyClass F E V := by
  have (x : B) : FiniteDimensional ℝ (E x) := VectorBundle.finiteDimensional ℝ F E x
  have (x : B) : FiniteDimensional ℝ (E' x) := VectorBundle.finiteDimensional ℝ F' E' x
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (finrank ℝ F))) = finrank ℝ F) := ⟨by simp⟩
  have hT₀ (x : B) : T x ≠ 0 := fun h ↦ hTφ x (h ▸ Submodule.zero_mem _)
  have hL := hasLocalSubbundleFrames_span_singleton (𝕜 := ℝ) hT hT₀
  -- The images of `φ` form a subbundle of the rank of `E`.
  have hW : HasLocalSubbundleFrames F' (Fin (finrank ℝ F)) fun x ↦ (φ x).range :=
    hasLocalSubbundleFrames_range_of_injective
      (φ := fun x ↦ LinearMap.toContinuousLinearMap (φ x))
      ((continuous_hom_bundle_iff fun x ↦ LinearMap.toContinuousLinearMap (φ x)).2 hφ) hinj
  have hcompl (x : B) : IsCompl (Submodule.span ℝ {T x}) (φ x).range := by
    have hdisj : Disjoint (Submodule.span ℝ {T x}) (φ x).range :=
      (Submodule.disjoint_span_singleton_of_notMem (hTφ x)).symm
    refine ⟨hdisj, codisjoint_iff.2 (Submodule.eq_top_of_disjoint _ _ ?_ hdisj)⟩
    rw [finrank_span_singleton (hT₀ x), hW.finrank_eq x, Fintype.card_fin,
      VectorBundle.finrank_eq ℝ F' E' x, hF, add_comm]
  rw [hL.totalStiefelWhitneyClass_eq_mul_of_isCompl hW hcompl,
    totalStiefelWhitneyClass_span_singleton_eq_one hT hT₀, one_mul,
    hW.totalStiefelWhitneyClass_eq_of_range_eq hinj (fun _ ↦ rfl) hφ]
  exact totalStiefelWhitneyClass_modelSpace_eq

/-- **A bundle has the Stiefel–Whitney classes of a complement of a line spanned by a section**, for
each class: under the hypotheses of `totalStiefelWhitneyClass_eq_of_notMem_range`,
`wᵢ(E') = wᵢ(E)` for every `i`. -/
theorem stiefelWhitneyClass_eq_of_notMem_range
    (hT : Continuous fun x ↦ TotalSpace.mk' F' x (T x))
    (hφ : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F' v.proj (φ v.proj v.snd))
    (hinj : ∀ x, Injective (φ x)) (hTφ : ∀ x, T x ∉ (φ x).range)
    (hF : finrank ℝ F' = finrank ℝ F + 1) (i : ℕ) :
    stiefelWhitneyClass F' E' V' i = stiefelWhitneyClass F E V i := by
  rw [← totalStiefelWhitneyClass_apply, ← totalStiefelWhitneyClass_apply,
    totalStiefelWhitneyClass_eq_of_notMem_range (V := V) hT hφ hinj hTφ hF]

/-- **Splitting off a section keeps the total Stiefel–Whitney class**: if a continuous nowhere
vanishing section `T` of `E'` is orthogonal to the image of a continuous fibrewise injective linear
map from a bundle `E` of rank one less, then `w(E') = w(E)`. -/
theorem totalStiefelWhitneyClass_eq_of_inner_eq_zero
    (hT : Continuous fun x ↦ TotalSpace.mk' F' x (T x)) (hT₀ : ∀ x, T x ≠ 0)
    (hφ : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F' v.proj (φ v.proj v.snd))
    (hinj : ∀ x, Injective (φ x)) (hTφ : ∀ x v, ⟪T x, φ x v⟫_ℝ = 0)
    (hF : finrank ℝ F' = finrank ℝ F + 1) :
    totalStiefelWhitneyClass F' E' V' = totalStiefelWhitneyClass F E V := by
  refine totalStiefelWhitneyClass_eq_of_notMem_range hT hφ hinj (fun x ↦ ?_) hF
  rintro ⟨v, hv⟩
  have h := hTφ x v
  rw [hv] at h
  exact hT₀ x (inner_self_eq_zero.1 h)

/-- **Splitting off a section keeps every Stiefel–Whitney class**: if a continuous nowhere
vanishing section `T` of `E'` is orthogonal to the image of a continuous fibrewise injective linear
map from a bundle `E` of rank one less, then `wᵢ(E') = wᵢ(E)` for every `i`. -/
theorem stiefelWhitneyClass_eq_of_inner_eq_zero
    (hT : Continuous fun x ↦ TotalSpace.mk' F' x (T x)) (hT₀ : ∀ x, T x ≠ 0)
    (hφ : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F' v.proj (φ v.proj v.snd))
    (hinj : ∀ x, Injective (φ x)) (hTφ : ∀ x v, ⟪T x, φ x v⟫_ℝ = 0)
    (hF : finrank ℝ F' = finrank ℝ F + 1) (i : ℕ) :
    stiefelWhitneyClass F' E' V' i = stiefelWhitneyClass F E V i := by
  rw [← totalStiefelWhitneyClass_apply, ← totalStiefelWhitneyClass_apply,
    totalStiefelWhitneyClass_eq_of_inner_eq_zero (V := V) hT hT₀ hφ hinj hTφ hF]

end TauCeti
