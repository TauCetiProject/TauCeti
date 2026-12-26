/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.LocalizationTopology.BaseChange
public import TauCeti.RingTheory.Huber.StableUniform

import TauCeti.RingTheory.Huber.OpenIdeal

/-!
# Stable uniformity descends along split maps

Let `A → B` be a continuous map of Tate rings which has a continuous `A`-linear retraction
`B → A`. If `B` is stably uniform, then so is `A` (Kedlaya–Liu, Remark 2.8.12). The retraction
induces a continuous retraction of each rational localization `A⟨T/s⟩ → B⟨φ(T)/φ(s)⟩`, and
uniformity descends along these.

## Main results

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

/-- A continuous linear retraction `σ : B → A` induces a continuous retraction of the rational
localization `A⟨T/s⟩ → B⟨φ(T)/φ(s)⟩`, linear over `A⟨T/s⟩`. -/
private theorem exists_retraction_completionLocMap [DecidableEq B] (P : PairOfDefinition A)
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
    ∃ R : Completion S' →+ Completion S, Continuous R ∧ R 1 = 1 ∧
      ∀ x y, R (completionLocMap P T s S hden P' (algebraMap A B) hφ
        (T.image (algebraMap A B)) (algebraMap A B s) S' hden' rfl
        (fun _ ht ↦ Finset.mem_image_of_mem _ ht) x * y) = x * R y := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  let _ := locUniformSpace P' (T.image (algebraMap A B)) (algebraMap A B s) S' hden'
  have _ := isUniformAddGroup_locUniformSpace P' (T.image (algebraMap A B)) (algebraMap A B s)
    S' hden'
  have _ := isTopologicalRing_locUniformSpace P' (T.image (algebraMap A B)) (algebraMap A B s)
    S' hden'
  -- the map `A[1/s] → B[1/φ(s)]` of localizations, and the retraction of it
  have hle : Submonoid.powers s ≤ (Submonoid.powers (algebraMap A B s)).comap (algebraMap A B) :=
    Submonoid.powers_le.mpr (Submonoid.mem_powers _)
  set F : S →+* S' := IsLocalization.map S' (algebraMap A B) hle with hF
  let _ : Algebra S S' := F.toAlgebra
  let _ : Algebra A S' := ((algebraMap B S').comp (algebraMap A B)).toAlgebra
  have _ : IsScalarTower A B S' := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower A S S' := .of_algebraMap_eq fun a ↦ (IsLocalization.map_eq hle a).symm
  have _ : IsLocalization (Algebra.algebraMapSubmonoid B (.powers s)) S' := by
    rw [Algebra.algebraMapSubmonoid_powers]
    infer_instance
  set r : S' →ₗ[S] S := IsLocalizedModule.mapExtendScalars (.powers s)
    (IsScalarTower.toAlgHom A B S').toLinearMap (Algebra.linearMap A S) S σ
  have hrB (b : B) : r (algebraMap B S' b) = algebraMap A S (σ b) :=
    IsLocalizedModule.map_apply (.powers s) (IsScalarTower.toAlgHom A B S').toLinearMap
      (Algebra.linearMap A S) σ b
  have hrF (x : S) (y : S') : r (F x * y) = x * r y := r.map_smul x y
  have hFdiv (t : A) : F (divBy t s) = divBy (algebraMap A B t) (algebraMap A B s) := by
    rw [divBy_def, divBy_def, hF, IsLocalization.map_mk']
  -- `B₀[φ(T)/φ(s)]` is spanned over `B₀` by the images of elements of `A₀[T/s]`
  have hspan : (locSubring P' (T.image (algebraMap A B)) (algebraMap A B s) S' : Set S') ⊆
      Submodule.span P'.ringOfDefinition (F '' locSubring P T s S) := by
    intro z hz
    rw [locSubring_eq_adjoin, Subalgebra.coe_toSubring, ← Subalgebra.coe_toSubmodule,
      Algebra.adjoin_eq_span] at hz
    refine Submodule.span_mono ?_ hz
    change _ ⊆ ((locSubring P T s S).toSubmonoid.map F : Set S')
    refine Submonoid.closure_le.mpr ?_
    rintro _ ⟨⟨t', ht'⟩, rfl⟩
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ht'
    exact ⟨divBy t s, divBy_mem_locSubring P T s S ht, hFdiv t⟩
  have hrc : ContinuousAt r.toAddMonoidHom 0 := by
    rw [ContinuousAt, map_zero]
    have h := (hasBasis_nhds_zero_locTopology P' _ _ S' hden').tendsto_iff
      (hasBasis_nhds_zero_locTopology P T s S hden) (f := r.toAddMonoidHom)
    rw [← locUniformSpace_toTopologicalSpace, ← locUniformSpace_toTopologicalSpace] at h
    refine h.mpr fun n _ ↦ ?_
    have hU : σ ⁻¹' (P.idealImage n : Set A) ∈ 𝓝 0 :=
      hσ.preimage_mem_nhds (by rw [map_zero]; exact P.hasBasis_nhds_zero.mem_of_mem trivial)
    obtain ⟨m, -, hm⟩ := P'.hasBasis_nhds_zero.mem_iff.mp hU
    refine ⟨m, trivial, fun x hx ↦ ?_⟩
    obtain ⟨d, hd, rfl⟩ := (mem_locIdealImage_iff _ _ _ _ _).mp hx
    let N := locIdealImage P T s S n
    have hmul : ∀ a ∈ locSubring P T s S, ∀ y ∈ N, a * y ∈ N := by
      intro a ha y hy
      obtain ⟨e, he, rfl⟩ := (mem_locIdealImage_iff _ _ _ _ _).mp hy
      exact (mem_locIdealImage_iff _ _ _ _ _).mpr ⟨⟨a, ha⟩ * e, Ideal.mul_mem_left _ _ he, rfl⟩
    have key (i : P'.ringOfDefinition) (hi : i ∈ P'.idealOfDefinition ^ m) (z : S')
        (hz : z ∈ Submodule.span P'.ringOfDefinition (F '' locSubring P T s S)) :
        r (algebraMap B S' i * z) ∈ N := by
      induction hz using Submodule.span_induction generalizing i with
      | mem z hz =>
        obtain ⟨a, ha, rfl⟩ := hz
        rw [mul_comm, hrF, hrB]
        obtain ⟨j, hj, hje⟩ := (P.mem_idealImage _).mp (hm ((P'.mem_idealImage _).mpr ⟨i, hi, rfl⟩))
        rw [← hje]
        exact hmul a ha _ (algebraMap_mem_locIdealImage P T s S hj)
      | zero => simp
      | add y z _ _ hy hz =>
        rw [mul_add, map_add]
        exact add_mem (hy i hi) (hz i hi)
      | smul c z _ hz =>
        rw [Algebra.smul_def, ← mul_assoc,
          IsScalarTower.algebraMap_apply P'.ringOfDefinition B S',
          ← map_mul]
        exact hz (i * c) (Ideal.mul_mem_right _ _ hi)
    let M : Ideal (locSubring P' (T.image (algebraMap A B)) (algebraMap A B s) S') :=
      { carrier := {d | ∀ e : locSubring P' (T.image (algebraMap A B)) (algebraMap A B s) S',
          r (d * e : S') ∈ N}
        add_mem' := fun hx hy e ↦ by
          simpa only [Subring.coe_add, add_mul, map_add] using add_mem (hx e) (hy e)
        zero_mem' := fun e ↦ by simp
        smul_mem' := fun c x hx e ↦ by
          simpa only [smul_eq_mul, Subring.coe_mul, mul_comm (c : S'), mul_assoc]
            using hx (c * e) }
    have hJ : locIdeal P' (T.image (algebraMap A B)) (algebraMap A B s) S' ^ m ≤ M := by
      rw [locIdeal_def, ← Ideal.map_pow, Ideal.map_le_iff_le_comap]
      intro i hi e
      rw [toLocSubring_apply]
      exact key i hi e (hspan e.property)
    have h := hJ hd 1
    rwa [Subring.coe_one, mul_one] at h
  have hrc' : Continuous r.toAddMonoidHom := continuous_of_continuousAt_zero _ hrc
  refine ⟨r.toAddMonoidHom.completion hrc', AddMonoidHom.continuous_completion _ _, ?_, ?_⟩
  · rw [← Completion.coe_one, AddMonoidHom.completion_coe, ← Completion.coe_one]
    congr 1
    simpa [hσ₁] using hrB 1
  · intro x y
    induction x, y using Completion.induction_on₂ with
    | hp =>
      have hR := AddMonoidHom.continuous_completion r.toAddMonoidHom hrc'
      have hG := continuous_completionLocMap P T s S hden P' (algebraMap A B) hφ
        (T.image (algebraMap A B)) (algebraMap A B s) S' hden' rfl
        (fun _ ht ↦ Finset.mem_image_of_mem _ ht)
      exact isClosed_eq (hR.comp ((hG.comp continuous_fst).mul continuous_snd))
        (continuous_fst.mul (hR.comp continuous_snd))
    | ih x y =>
      rw [completionLocMap_coe, ← Completion.coe_mul, AddMonoidHom.completion_coe,
        AddMonoidHom.completion_coe, ← Completion.coe_mul]
      exact congrArg _ (hrF x y)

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
    rw [IsTateRing.isOpen_iff_eq_top, Finset.coe_image, ← Ideal.map_span,
      (IsTateRing.isOpen_iff_eq_top _).mp hT, Ideal.map_top]
  have hden' := P'.hasDenominatorPower_of_isOpen_span (T.image (algebraMap A B))
    (algebraMap A B s) (Localization.Away (algebraMap A B s)) hT'
  let _ := P'.locUniformSpace _ _ _ hden'
  have _ := P'.isUniformAddGroup_locUniformSpace _ _ _ hden'
  have _ := P'.isTopologicalRing_locUniformSpace _ _ _ hden'
  have _ := isTateRing_completion_locTopology_of_isTateRing P T s _ hden
  have _ := isTateRing_completion_locTopology_of_isTateRing P' _ _ _ hden'
  have _ := IsStablyUniform.isUniform_rationalLocalization (A := B) P'
    (T.image (algebraMap A B)) (algebraMap A B s) hT'
  obtain ⟨R, hR, hR₁, hRmul⟩ := exists_retraction_completionLocMap P P' T s _ hden _ hden'
    hφ.continuousAt σ hσ.continuousAt hσ₁
  exact IsUniform.of_retraction _ (continuous_completionLocMap ..) R hR hR₁ hRmul

end TauCeti.Huber
