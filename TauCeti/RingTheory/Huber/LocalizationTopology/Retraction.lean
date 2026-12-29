/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.LocalizationTopology.BaseChange
public import TauCeti.RingTheory.Huber.StableUniform

import TauCeti.LinearAlgebra.Span.AddMonoidHom
import TauCeti.RingTheory.Localization.Module

/-!
# Stable uniformity descends along split maps

Let `A → B` be a continuous map of Tate rings which has a continuous `A`-linear retraction
`B → A`. If `B` is stably uniform, then so is `A` (Kedlaya–Liu, Remark 2.8.12). The retraction
induces a continuous retraction of each rational localization `A⟨T/s⟩ → B⟨φ(T)/φ(s)⟩`, and
uniformity descends along these.

## Main results

* `TauCeti.Huber.exists_retraction_completionLocMap`: a continuous linear splitting induces a
  continuous `A⟨T/s⟩`-linear splitting on completed rational localizations.
* `TauCeti.Huber.IsStablyUniform.of_retraction`: stable uniformity descends along a continuous
  homomorphism of Tate rings with a continuous linear retraction.

## References

* K. S. Kedlaya, R. Liu, *Relative p-adic Hodge theory: foundations*, Remark 2.8.12.
-/

public section

namespace TauCeti.Huber

open PairOfDefinition UniformSpace TauCeti.Localization
open scoped Topology

variable {A B : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [Algebra A B]

section

omit [IsTopologicalRing A] [IsTopologicalRing B] in
/-- An additive map `r : S' → S` restricting to `σ` on `B` and linear over `S` is continuous
for the localization topologies when `σ` is continuous at zero. -/
private theorem continuous_localized_retraction [SeparatelyContinuousMul A]
    [SeparatelyContinuousMul B] (P : PairOfDefinition A)
    (P' : PairOfDefinition B) (T : Set A) (T' : Set B) (hT' : T' ⊆ algebraMap A B '' T)
    (s : A) (S : Type*) [CommRing S] [Algebra A S]
    [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S) (S' : Type*) [CommRing S']
    [Algebra B S'] [IsLocalization.Away (algebraMap A B s) S']
    (hden' : HasDenominatorPower P' T' (algebraMap A B s) S')
    (σ : B →ₗ[A] A) (hσ : ContinuousAt σ 0) (r : S' →+ S)
    (hrB : ∀ b : B, r (algebraMap B S' b) = algebraMap A S (σ b))
    (hrF : ∀ x : S, ∀ y : S',
      r (IsLocalization.Away.map S S' (algebraMap A B) s x * y) = x * r y) :
    @Continuous S' S (locTopology P' _ _ S' hden') (locTopology P T s S hden) r := by
  let _ := locTopology P T s S hden
  have _ := nonarchimedeanRing_locTopology P T s S hden
  refine continuous_of_forall_exists_pow_mul_locSubring_mem P' _ _ S' hden' r fun W ↦ ?_
  obtain ⟨n, -, hn⟩ := (hasBasis_nhds_zero_locTopology P T s S hden).mem_iff.mp
    (W.isOpen.mem_nhds W.zero_mem)
  have hU : σ ⁻¹' (P.idealImage n : Set A) ∈ 𝓝 0 :=
    hσ.preimage_mem_nhds (by rw [map_zero]; exact P.hasBasis_nhds_zero.mem_of_mem trivial)
  obtain ⟨m, -, hm⟩ := P'.hasBasis_nhds_zero.mem_iff.mp hU
  let N := locIdealImage P T s S n
  refine ⟨m, fun x hx b hb ↦ hn ?_⟩
  rw [mul_comm, ← Algebra.smul_def, ← Subring.smul_def b]
  refine AddMonoidHom.map_smul_mem_of_mem_span r N.toAddSubmonoid (P'.idealOfDefinition ^ m) ?_
    (locSubring_subset_span_image P P' T T' hT' s S S' hx) b hb
  intro z hz i hi
  obtain ⟨a, ha, rfl⟩ := hz
  rw [Subring.smul_def, Algebra.smul_def, mul_comm, hrF, hrB]
  obtain ⟨j, hj, hje⟩ := (P.mem_idealImage _).mp (hm ((P'.mem_idealImage _).mpr ⟨i, hi, rfl⟩))
  rw [← hje]
  rw [mul_comm]
  exact locIdealImage_mul_locSubring_subset P T s S n
    (Set.mul_mem_mul (algebraMap_mem_locIdealImage P T s S hj) ha)

variable [DecidableEq B]

/-- A continuous linear retraction `σ : B → A` induces a continuous `A⟨T/s⟩`-linear retraction
of the completed rational localization map. On coefficients from `B` it agrees with `σ`. -/
theorem exists_retraction_completionLocMap (P : PairOfDefinition A)
    (P' : PairOfDefinition B) (T : Finset A) (s : A) (S : Type*) [CommRing S] [Algebra A S]
    [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S) (S' : Type*) [CommRing S']
    [Algebra B S'] [IsLocalization.Away (algebraMap A B s) S']
    (hden' : HasDenominatorPower P' (T.image (algebraMap A B)) (algebraMap A B s) S')
    (hφ : ContinuousAt (algebraMap A B) 0) (σ : B →ₗ[A] A) (hσ : ContinuousAt σ 0)
    (hσ₁ : σ 1 = 1) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := locUniformSpace P' (T.image (algebraMap A B)) (algebraMap A B s) S' hden'
    letI := isUniformAddGroup_locUniformSpace P' (T.image (algebraMap A B)) (algebraMap A B s)
      S' hden'
    letI := isTopologicalRing_locUniformSpace P' (T.image (algebraMap A B)) (algebraMap A B s)
      S' hden'
    let G := completionLocMap P T s S hden P' (algebraMap A B) hφ
      (T.image (algebraMap A B)) (algebraMap A B s) S' hden' rfl
      (fun _ ht ↦ Finset.mem_image_of_mem _ ht)
    ∃ R : Completion S' →+ Completion S, Continuous R ∧
      (∀ b : B, R (toCompletionLoc P' _ _ S' hden' b) = toCompletionLoc P T s S hden (σ b)) ∧
      (∀ x y, R (G x * y) = x * R y) ∧ Function.LeftInverse R G := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  let _ := locUniformSpace P' (T.image (algebraMap A B)) (algebraMap A B s) S' hden'
  have _ := isUniformAddGroup_locUniformSpace P' (T.image (algebraMap A B)) (algebraMap A B s)
    S' hden'
  have _ := isTopologicalRing_locUniformSpace P' (T.image (algebraMap A B)) (algebraMap A B s)
    S' hden'
  have _ : IsLocalization (Algebra.algebraMapSubmonoid B (.powers s)) S' := by
    rw [Algebra.algebraMapSubmonoid_powers]
    infer_instance
  obtain ⟨r, hrB, hmul⟩ := LinearMap.exists_localizationMap_mul_eq (.powers s) S S' σ
  have hrF (x : S) (y : S') :
      r (IsLocalization.Away.map S S' (algebraMap A B) s x * y) = x * r y := by
    rw [IsLocalization.Away.map_eq_map]
    exact hmul x y
  let F := IsLocalization.Away.map S S' (algebraMap A B) s
  have hrc : Continuous r := by
    have hc := continuous_localized_retraction P P' T (T.image (algebraMap A B))
      (by rw [Finset.coe_image]) s S hden S' hden' σ hσ
      r hrB hrF
    rw [← locUniformSpace_toTopologicalSpace, ← locUniformSpace_toTopologicalSpace] at hc
    exact hc
  have hG := continuous_completionLocMap P T s S hden P' (algebraMap A B) hφ
    (T.image (algebraMap A B)) (algebraMap A B s) S' hden' rfl
    (fun _ ht ↦ Finset.mem_image_of_mem _ ht)
  have hR := AddMonoidHom.continuous_completion _ hrc
  let G := completionLocMap P T s S hden P' (algebraMap A B) hφ
      (T.image (algebraMap A B)) (algebraMap A B s) S' hden' rfl
      (fun _ ht ↦ Finset.mem_image_of_mem _ ht)
  have hGF (z : S) : G (z : Completion S) = (F z : Completion S') := by
    -- Away.map is the specialization of IsLocalization.map to powers of the denominator.
    unfold G F IsLocalization.Away.map
    rw [completionLocMap_coe]
  let R := r.completion hrc
  have hcoeff (b : B) : R (toCompletionLoc P' _ _ S' hden' b) =
      toCompletionLoc P T s S hden (σ b) := by
    unfold R
    rw [toCompletionLoc_apply, toCompletionLoc_apply, AddMonoidHom.completion_coe]
    exact congrArg (fun z : S ↦ (z : Completion S)) (hrB b)
  have hproj (x : Completion S) (y : Completion S') : R (G x * y) = x * R y := by
    unfold R
    refine Completion.induction_on₂ x y ?_ ?_
    · exact isClosed_eq (hR.comp ((hG.comp continuous_fst).mul continuous_snd))
        (continuous_fst.mul (hR.comp continuous_snd))
    intro z w
    rw [hGF, ← Completion.coe_mul, AddMonoidHom.completion_coe,
      AddMonoidHom.completion_coe, ← Completion.coe_mul]
    exact congrArg (fun t : S ↦ (t : Completion S)) (hrF z w)
  have h1 : R 1 = 1 := by simpa only [hσ₁, map_one] using hcoeff 1
  exact ⟨R, hR, hcoeff, hproj, fun x ↦ by simpa [h1] using hproj x 1⟩

end

/-- **Stable uniformity descends along a split map** (Kedlaya–Liu, Remark 2.8.12): let `A → B` be
a continuous homomorphism of Tate rings with a continuous `A`-linear retraction `σ : B → A`. If
`B` is stably uniform, then `A` is stably uniform. -/
theorem IsStablyUniform.of_retraction [IsTateRing A] [IsTateRing B] [IsStablyUniform B]
    (hφ : Continuous (algebraMap A B)) (σ : B →ₗ[A] A) (hσ : Continuous σ) (hσ₁ : σ 1 = 1) :
    IsStablyUniform A := by
  classical
  refine (isStablyUniform_iff A).mpr fun P T s hT ↦ ?_
  intro hden
  let _ := P.locUniformSpace T s (Localization.Away s) hden
  have _ := P.isUniformAddGroup_locUniformSpace T s (Localization.Away s) hden
  have _ := P.isTopologicalRing_locUniformSpace T s (Localization.Away s) hden
  obtain ⟨P'⟩ := IsHuberRing.nonempty_pairOfDefinition (A := B)
  have hT' : IsOpen (Ideal.span (T.image (algebraMap A B) : Set B) : Set B) := by
    rw [Finset.coe_image, ← Ideal.map_span]
    exact IsTateRing.isOpen_map_of_isOpen (algebraMap A B) hT
  have hden' := P'.hasDenominatorPower_of_isOpen_span (T.image (algebraMap A B))
    (algebraMap A B s) (Localization.Away (algebraMap A B s)) hT'
  let _ := P'.locUniformSpace _ _ _ hden'
  have _ := P'.isUniformAddGroup_locUniformSpace _ _ _ hden'
  have _ := P'.isTopologicalRing_locUniformSpace _ _ _ hden'
  have _ := isTateRing_completion_locTopology_of_isTateRing P T s _ hden
  have _ := isTateRing_completion_locTopology_of_isTateRing P' _ _ _ hden'
  have _ := IsStablyUniform.isUniform_rationalLocalization (A := B) P'
    (T.image (algebraMap A B)) (algebraMap A B s) hT'
  obtain ⟨R, hR, -, -, hinv⟩ := exists_retraction_completionLocMap P P' T s _ hden _ hden'
    hφ.continuousAt σ hσ.continuousAt hσ₁
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := Completion (Localization.Away s))
  exact IsUniform.of_isInducing hϖ
    (hinv.isEmbedding hR (continuous_completionLocMap ..)).isInducing

end TauCeti.Huber
