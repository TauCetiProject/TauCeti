/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.LocalizationTopology.BaseChange
public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization

/-!
# Linear retractions of completed rational localizations

Let `f : A → B` be a continuous homomorphism of topological rings with pairs of definition, and let
`σ : B → A` be a continuous additive map which is `A`-linear through `f`. If the numerators `T'`
are the images of the numerators `T`, then `σ` localizes: `b / f(s) ^ n ↦ σ(b) / s ^ n` is
continuous for the localization topologies, and extends to a continuous additive map
`B⟨T'/f(s)⟩ → A⟨T/s⟩` which is `A⟨T/s⟩`-linear through the base change of `f`. In particular, if
`σ` is a retraction of `f`, then the extension is a retraction of the base change
`A⟨T/s⟩ → B⟨T'/f(s)⟩`, which is therefore a closed embedding.

The numerators of `B⟨T'/f(s)⟩` have to come from `A`: the monomials in the fractions `f(t)/f(s)`
are then images of monomials in the `t/s`, and pass through `σ`.

## Main results

* `TauCeti.Huber.PairOfDefinition.exists_continuous_addMonoidHom_completionLocMap_mul`: the
  extension of `σ` to the completed rational localizations.
* `TauCeti.Huber.PairOfDefinition.exists_continuous_leftInverse_completionLocMap`: if `σ` is a
  retraction of `f`, then its extension is a retraction of the base change of `f`.

## References

* K. S. Kedlaya, R. Liu, *Relative p-adic Hodge theory: foundations*, Remark 2.8.12.
* D. Hansen, K. S. Kedlaya, *Sheafiness criteria for Huber rings*, Section 7.
-/

public section

open UniformSpace TauCeti.Localization

namespace TauCeti.Huber.PairOfDefinition

variable {A : Type*} [CommRing A] [TopologicalSpace A] {B : Type*} [CommRing B] [TopologicalSpace B]
  (P : PairOfDefinition A) (T : Finset A) (s : A) (S : Type*) [CommRing S] [Algebra A S]
  [IsLocalization.Away s S] (P' : PairOfDefinition B) (f : A →+* B) (T' : Finset B) (s' : B)
  (S' : Type*) [CommRing S'] [Algebra B S'] [IsLocalization.Away s' S'] (hs : f s = s')
  (σ : B →+ A) (hσ : ∀ a b, σ (f a * b) = a * σ b)

omit [TopologicalSpace A] [TopologicalSpace B] in
include hs hσ in
/-- The localization `b / f(s) ^ n ↦ σ(b) / s ^ n` of an additive map `σ : B → A` which is
`A`-linear through `f`. It is `A[1/s]`-linear through the localization `φ` of `f`. -/
private theorem exists_addMonoidHom_localization (φ : S →+* S')
    (hφ : ∀ a, φ (algebraMap A S a) = algebraMap B S' (f a)) :
    ∃ G : S' →+ S, (∀ b, G (algebraMap B S' b) = algebraMap A S (σ b)) ∧
      ∀ x y, G (φ x * y) = x * G y := by
  subst hs
  let _ : Algebra A B := f.toAlgebra
  let _ : Algebra A S' := ((algebraMap B S').comp f).toAlgebra
  have : IsScalarTower A B S' := .of_algebraMap_eq fun _ ↦ rfl
  have : IsLocalization (Algebra.algebraMapSubmonoid B (.powers s)) S' := by
    rwa [Algebra.algebraMapSubmonoid_powers]
  let g : B →ₗ[A] A := { σ with map_smul' := fun a b ↦ by rw [Algebra.smul_def]; exact hσ a b }
  let G : S' →ₗ[A] S := IsLocalizedModule.map (.powers s)
    (IsScalarTower.toAlgHom A B S').toLinearMap (Algebra.linearMap A S) g
  refine ⟨G, fun b ↦ IsLocalizedModule.map_apply (.powers s)
    (IsScalarTower.toAlgHom A B S').toLinearMap (Algebra.linearMap A S) g b, fun x y ↦ ?_⟩
  obtain ⟨⟨a, m⟩, ha⟩ := IsLocalization.surj (.powers s) x
  refine (IsLocalization.map_units S m).mul_left_cancel ?_
  have h (c : A) (z : S') : G (algebraMap B S' (f c) * z) = algebraMap A S c * G z := by
    rw [← Algebra.smul_def c, ← G.map_smul, Algebra.smul_def]
    rfl
  change algebraMap A S m * G (φ x * y) = algebraMap A S m * (x * G y)
  rw [← h, ← mul_assoc, ← hφ, ← map_mul, mul_comm _ x, ha, hφ, h, ← mul_assoc, mul_comm _ x, ha]

include hs in
/-- If `σ` carries `I'ᵐ` into `Iⁿ`, then its localization carries `D' I'ᵐ` into `Jⁿ`: the ring `D'`
is spanned over the ring of definition by monomials in the fractions `t / f(s)`, which come from
`A[1/s]` and hence pass through the localization of `σ`. -/
private theorem map_mul_algebraMap_mem_locIdealImage (hT : ∀ t ∈ T', ∃ a ∈ T, f a = t)
    (φ : S →+* S') (hφ : ∀ a, φ (algebraMap A S a) = algebraMap B S' (f a)) (G : S' →+ S)
    (hG : ∀ b, G (algebraMap B S' b) = algebraMap A S (σ b)) (hGφ : ∀ x y, G (φ x * y) = x * G y)
    {m n : ℕ} (hmn : ∀ b ∈ P'.idealImage m, σ b ∈ P.idealImage n) {d : S'}
    (hd : d ∈ P'.locSubring T' s' S') :
    ∀ b ∈ P'.idealImage m, G (d * algebraMap B S' b) ∈ P.locIdealImage T s S n := by
  have hmono : Submonoid.closure (Set.range fun t : (T' : Set B) ↦ (divBy (t : B) s' : S')) ≤
      (P.locSubring T s S).toSubmonoid.map (φ : S →* S') := by
    rw [Submonoid.closure_le]
    rintro _ ⟨⟨t, ht⟩, rfl⟩
    obtain ⟨a, ha, rfl⟩ := hT t ht
    refine ⟨divBy a s, P.divBy_mem_locSubring T s S ha, ?_⟩
    subst hs
    refine (IsLocalization.Away.algebraMap_isUnit (S := S') (f s)).mul_left_cancel ?_
    rw [algebraMap_mul_divBy, ← hφ s]
    exact (map_mul φ _ _).symm.trans ((congrArg φ (algebraMap_mul_divBy ..)).trans (hφ a))
  rw [locSubring_eq_adjoin, Subalgebra.mem_toSubring, ← Subalgebra.mem_toSubmodule,
    Algebra.adjoin_eq_span] at hd
  induction hd using Submodule.span_induction with
  | mem d hd =>
    obtain ⟨e, he, rfl⟩ := hmono hd
    intro b hb
    obtain ⟨a, ha, hab⟩ := (P.mem_idealImage n).mp (hmn b hb)
    rw [MonoidHom.coe_ofClass, hGφ, hG, ← hab, mul_comm]
    exact P.locIdealImage_mul_locSubring_subset T s S n
      (Set.mul_mem_mul (P.algebraMap_mem_locIdealImage T s S ha) he)
  | zero => simp
  | add d e _ _ hd he =>
    intro b hb
    simpa [add_mul] using add_mem (hd b hb) (he b hb)
  | smul c d _ hd =>
    intro b hb
    have h := hd _ (P'.mul_mem_idealImage c.property hb)
    rwa [(algebraMap B S').map_mul, mul_left_comm, ← mul_assoc, ← Algebra.smul_def,
      ← Subring.smul_def] at h

include hs in
/-- If `σ` carries `I'ᵐ` into `Iⁿ`, then its localization carries `J'ᵐ` into `Jⁿ`. -/
private theorem map_mem_locIdealImage (hT : ∀ t ∈ T', ∃ a ∈ T, f a = t) (φ : S →+* S')
    (hφ : ∀ a, φ (algebraMap A S a) = algebraMap B S' (f a)) (G : S' →+ S)
    (hG : ∀ b, G (algebraMap B S' b) = algebraMap A S (σ b)) (hGφ : ∀ x y, G (φ x * y) = x * G y)
    {m n : ℕ} (hmn : ∀ b ∈ P'.idealImage m, σ b ∈ P.idealImage n) {x : S'}
    (hx : x ∈ P'.locIdealImage T' s' S' m) : G x ∈ P.locIdealImage T s S n := by
  obtain ⟨d, hd, rfl⟩ := (P'.mem_locIdealImage_iff T' s' S' m).mp hx
  suffices h : ∀ e ∈ P'.locSubring T' s' S', G (e * d) ∈ P.locIdealImage T s S n by
    simpa using h 1 (one_mem _)
  clear hx
  rw [locIdeal_pow_eq_span] at hd
  induction hd using Submodule.span_induction with
  | mem d hd =>
    obtain ⟨b, hb, rfl⟩ := hd
    intro e he
    rw [toLocSubring_apply]
    exact map_mul_algebraMap_mem_locIdealImage P T s S P' f T' s' S' hs σ hT φ hφ G hG hGφ hmn he _
      ((P'.mem_idealImage m).mpr ⟨b, hb, rfl⟩)
  | zero => simp
  | add d d' _ _ hd hd' =>
    intro e he
    simpa [mul_add] using add_mem (hd e he) (hd' e he)
  | smul c d _ hd =>
    intro e he
    simpa [mul_assoc] using hd _ (mul_mem he c.property)

variable [IsTopologicalRing A] [IsTopologicalRing B] (hden : P.HasDenominatorPower T s S)
  (hden' : P'.HasDenominatorPower T' s' S')

include hσ in
/-- **Linear maps extend to completed rational localizations.** Let `f : A → B` be a continuous
ring homomorphism and `σ : B → A` a continuous additive map with `σ (f a * b) = a * σ b`. If the
numerators `T'` are the images of the numerators `T`, then `σ` extends to a continuous additive map
`B⟨T'/f(s)⟩ → A⟨T/s⟩` which is `A⟨T/s⟩`-linear through the base change of `f`. -/
theorem exists_continuous_addMonoidHom_completionLocMap_mul (hf : ContinuousAt f 0)
    (hT : ∀ t ∈ T, f t ∈ T') (hT' : ∀ t ∈ T', ∃ a ∈ T, f a = t) (hσc : Continuous σ) :
    letI := P.locUniformSpace T s S hden
    letI := P.isUniformAddGroup_locUniformSpace T s S hden
    letI := P.isTopologicalRing_locUniformSpace T s S hden
    letI := P'.locUniformSpace T' s' S' hden'
    letI := P'.isUniformAddGroup_locUniformSpace T' s' S' hden'
    letI := P'.isTopologicalRing_locUniformSpace T' s' S' hden'
    ∃ τ : Completion S' →+ Completion S, Continuous τ ∧
      (∀ b, τ (P'.toCompletionLoc T' s' S' hden' b) = P.toCompletionLoc T s S hden (σ b)) ∧
      ∀ x y, τ (P.completionLocMap T s S hden P' f hf T' s' S' hden' hs hT x * y) = x * τ y := by
  let _ := P.locUniformSpace T s S hden
  have _ := P.isUniformAddGroup_locUniformSpace T s S hden
  have _ := P.isTopologicalRing_locUniformSpace T s S hden
  let _ := P'.locUniformSpace T' s' S' hden'
  have _ := P'.isUniformAddGroup_locUniformSpace T' s' S' hden'
  have _ := P'.isTopologicalRing_locUniformSpace T' s' S' hden'
  have hle : Submonoid.powers s ≤ (Submonoid.powers s').comap f :=
    Submonoid.powers_le.mpr (by rw [Submonoid.mem_comap, hs]; exact Submonoid.mem_powers s')
  have hφ (a : A) : IsLocalization.map S' f hle (algebraMap A S a) = algebraMap B S' (f a) :=
    IsLocalization.map_eq hle a
  obtain ⟨G, hG, hGφ⟩ := exists_addMonoidHom_localization s S f s' S' hs σ hσ _ hφ
  have hGc : Continuous G := by
    refine continuous_of_continuousAt_zero G ?_
    rw [ContinuousAt, map_zero, P.locUniformSpace_toTopologicalSpace T s S hden,
      P'.locUniformSpace_toTopologicalSpace T' s' S' hden']
    refine ((P'.hasBasis_nhds_zero_locTopology T' s' S' hden').tendsto_iff
      (P.hasBasis_nhds_zero_locTopology T s S hden)).mpr fun n _ ↦ ?_
    have h := (hσc.tendsto' 0 0 (map_zero σ))
    obtain ⟨m, -, hm⟩ := (P'.hasBasis_nhds_zero.tendsto_iff P.hasBasis_nhds_zero).mp h n trivial
    exact ⟨m, trivial, fun x hx ↦
      map_mem_locIdealImage P T s S P' f T' s' S' hs σ hT' _ hφ G hG hGφ hm hx⟩
  refine ⟨G.completion hGc, G.continuous_completion hGc, fun b ↦ ?_, fun x y ↦ ?_⟩
  · simp [toCompletionLoc_apply, AddMonoidHom.completion_coe, hG]
  · induction x, y using Completion.induction_on₂ with
    | hp =>
      have := P.continuous_completionLocMap T s S hden P' f hf T' s' S' hden' hs hT
      have := G.continuous_completion hGc
      exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih x y =>
      rw [completionLocMap_coe, ← Completion.coe_mul, AddMonoidHom.completion_coe, hGφ,
        AddMonoidHom.completion_coe, Completion.coe_mul]

include hσ in
/-- **Retractions extend to completed rational localizations**: if `σ` is a continuous
retraction of `f`, linear over `A`, then the base change `A⟨T/s⟩ → B⟨T'/f(s)⟩` of `f` has a
continuous retraction which is linear over `A⟨T/s⟩`. -/
theorem exists_continuous_leftInverse_completionLocMap (hf : ContinuousAt f 0)
    (hT : ∀ t ∈ T, f t ∈ T') (hT' : ∀ t ∈ T', ∃ a ∈ T, f a = t) (hσc : Continuous σ)
    (hσf : Function.LeftInverse σ f) :
    letI := P.locUniformSpace T s S hden
    letI := P.isUniformAddGroup_locUniformSpace T s S hden
    letI := P.isTopologicalRing_locUniformSpace T s S hden
    letI := P'.locUniformSpace T' s' S' hden'
    letI := P'.isUniformAddGroup_locUniformSpace T' s' S' hden'
    letI := P'.isTopologicalRing_locUniformSpace T' s' S' hden'
    ∃ τ : Completion S' →+ Completion S, Continuous τ ∧
      (∀ x y, τ (P.completionLocMap T s S hden P' f hf T' s' S' hden' hs hT x * y) = x * τ y) ∧
      Function.LeftInverse τ (P.completionLocMap T s S hden P' f hf T' s' S' hden' hs hT) := by
  let _ := P.locUniformSpace T s S hden
  have _ := P.isUniformAddGroup_locUniformSpace T s S hden
  have _ := P.isTopologicalRing_locUniformSpace T s S hden
  let _ := P'.locUniformSpace T' s' S' hden'
  have _ := P'.isUniformAddGroup_locUniformSpace T' s' S' hden'
  have _ := P'.isTopologicalRing_locUniformSpace T' s' S' hden'
  obtain ⟨τ, hτ, hτσ, hτm⟩ := exists_continuous_addMonoidHom_completionLocMap_mul P T s S P' f T' s'
    S' hs σ hσ hden hden' hf hT hT' hσc
  have hσ1 : σ 1 = 1 := by simpa using hσf 1
  have h1 : τ 1 = 1 := by
    have h := hτσ 1
    rwa [hσ1, (P.toCompletionLoc T s S hden).map_one, (P'.toCompletionLoc T' s' S' hden').map_one]
      at h
  exact ⟨τ, hτ, hτm, fun x ↦ by simpa [h1] using hτm x 1⟩

end TauCeti.Huber.PairOfDefinition
