/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.LocalizationTopology.BaseChange
import TauCeti.RingTheory.Huber.LocalizationTopology.UniversalProperty
import TauCeti.RingTheory.Localization.Away.LinearMap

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
  retraction of `f`, then its extension is a retraction of the base change of `f`. In both, the
  numerators over `B` are the images of the numerators over `A`.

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

/-- If `σ` is continuous, then so is its localization `G` for the localization topologies. The ring
of definition of `B[1/f(s)]` is spanned by monomials in the fractions `t / f(s)`. These come from
the ring of definition of `A[1/s]`, and hence pass through `G`. -/
private theorem continuous_of_map_mul_eq [SeparatelyContinuousMul A] [SeparatelyContinuousMul B]
    [IsLocalization.Away (f s) S'] (hden : P.HasDenominatorPower T s S)
    (hden' : P'.HasDenominatorPower T' (f s) S') (hT : ∀ t ∈ T', ∃ a ∈ T, f a = t)
    (hσc : Continuous σ) (G : S' →+ S) (hG : ∀ b, G (algebraMap B S' b) = algebraMap A S (σ b))
    (hGf : ∀ x y, G (IsLocalization.Away.map S S' f s x * y) = x * G y) :
    @Continuous _ _ (P'.locTopology T' (f s) S' hden') (P.locTopology T s S hden) G := by
  let _ := P.locTopology T s S hden
  have _ := P.nonarchimedeanRing_locTopology T s S hden
  refine P'.continuous_of_forall_exists_pow_mul_locSubring_mem T' (f s) S' hden' G fun W ↦ ?_
  obtain ⟨n, -, hn⟩ := (P.hasBasis_nhds_zero_locTopology T s S hden).mem_iff.mp W.mem_nhds_zero
  obtain ⟨m, -, hm⟩ := (P'.hasBasis_nhds_zero.tendsto_iff P.hasBasis_nhds_zero).mp
    (hσc.tendsto' 0 0 (map_zero σ)) n trivial
  have hmono : Submonoid.closure (Set.range fun t : (T' : Set B) ↦ (divBy (t : B) (f s) : S')) ≤
      (P.locSubring T s S).toSubmonoid.map (IsLocalization.Away.map S S' f s : S →* S') := by
    rw [Submonoid.closure_le]
    rintro _ ⟨⟨t, ht⟩, rfl⟩
    obtain ⟨a, ha, rfl⟩ := hT t ht
    exact ⟨divBy a s, P.divBy_mem_locSubring T s S ha, f.awayMap_divBy s a⟩
  refine ⟨m, fun x hx b hb ↦ hn (P'.map_mul_algebraMap_mem_of_mem_locSubring T' (f s) S' G
    (P.locIdealImage T s S n) (fun μ hμ b hb ↦ ?_) hx b hb)⟩
  obtain ⟨e, he, rfl⟩ := hmono hμ
  obtain ⟨a, ha, hab⟩ := (P.mem_idealImage n).mp (hm b ((P'.mem_idealImage m).mpr ⟨b, hb, rfl⟩))
  rw [MonoidHom.coe_ofClass, hGf, hG, ← hab, mul_comm]
  exact P.locIdealImage_mul_locSubring_subset T s S n
    (Set.mul_mem_mul (P.algebraMap_mem_locIdealImage T s S ha) he)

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
  subst hs
  let _ := P.locUniformSpace T s S hden
  have _ := P.isUniformAddGroup_locUniformSpace T s S hden
  have _ := P.isTopologicalRing_locUniformSpace T s S hden
  let _ := P'.locUniformSpace T' (f s) S' hden'
  have _ := P'.isUniformAddGroup_locUniformSpace T' (f s) S' hden'
  have _ := P'.isTopologicalRing_locUniformSpace T' (f s) S' hden'
  obtain ⟨G, hG, hGf⟩ := f.exists_addMonoidHom_awayMap_mul s S S' σ hσ
  have hGc : Continuous G := by
    rw [P.locUniformSpace_toTopologicalSpace T s S hden,
      P'.locUniformSpace_toTopologicalSpace T' (f s) S' hden']
    exact continuous_of_map_mul_eq P T s S P' f T' S' σ hden hden' hT' hσc G hG hGf
  refine ⟨G.completion hGc, G.continuous_completion hGc, fun b ↦ ?_, fun x y ↦ ?_⟩
  · simp [toCompletionLoc_apply, AddMonoidHom.completion_coe, hG]
  · induction x, y using Completion.induction_on₂ with
    | hp =>
      have := P.continuous_completionLocMap T s S hden P' f hf T' (f s) S' hden' rfl hT
      have := G.continuous_completion hGc
      exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih x y =>
      simp only [IsLocalization.Away.map] at hGf
      rw [completionLocMap_coe, ← Completion.coe_mul, AddMonoidHom.completion_coe, hGf,
        AddMonoidHom.completion_coe, Completion.coe_mul]

include hσ in
/-- **Retractions extend to completed rational localizations.** Let `f : A → B` be a continuous ring
homomorphism and `σ` a continuous retraction of `f`, linear over `A`. If the numerators `T'` are the
images of the numerators `T`, then `σ` extends to a continuous retraction of the base change
`A⟨T/s⟩ → B⟨T'/f(s)⟩` of `f` which is linear over `A⟨T/s⟩`. -/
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
      (∀ b, τ (P'.toCompletionLoc T' s' S' hden' b) = P.toCompletionLoc T s S hden (σ b)) ∧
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
  exact ⟨τ, hτ, hτσ, hτm, fun x ↦ by simpa [h1] using hτm x 1⟩

end TauCeti.Huber.PairOfDefinition
