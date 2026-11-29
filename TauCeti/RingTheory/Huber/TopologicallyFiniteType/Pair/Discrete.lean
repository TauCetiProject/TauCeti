/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Discrete
public import TauCeti.RingTheory.Huber.TopologicallyFiniteType.PlusWeak

import TauCeti.Topology.Maps.OpenQuotient

/-!
# Pair-level topological finite type over a discrete ring

Over a discrete nonarchimedean ring `A`, ring-level topological finite type collapses to target
discreteness and algebraic finite type
(`TauCeti.RingTheory.Huber.TopologicallyFiniteType.Discrete`). This module lifts that comparison
to morphisms of Huber pairs `f : S → U`:

* Over a discrete base, `f.IsTopologicallyFiniteType ↔ f.IsPlusWeaklyFiniteType`.
* When `S.plus = ⊤` and `U.plus = ⊤` (in particular for `Pair.discrete`), this reduces to
  `DiscreteTopology B ∧ f.toRingHom.FiniteType`.

## Main results

In `TauCeti.Huber.Pair.Hom`:

* `isTopologicallyFiniteType_iff_isPlusWeaklyFiniteType_of_discreteTopology`
* `isTopologicallyFiniteType_iff_discreteTopology_and_finiteType_of_plus_eq_top`
* `isTopologicallyFiniteType_iff_finiteType_of_plus_eq_top`
* `isTopologicallyFiniteType_iff_finiteType_discrete`

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Remark and Definition 5.48,
  Proposition and Definition 6.29, Example 6.32(1), and Definition 8.42.
* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces* (1996), §1.2.
-/

public section

open UniformSpace

namespace TauCeti.Huber.Pair.Hom

section PlusWeak

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [DiscreteTopology A]
  {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  {S : Pair A} {U : Pair B}

/-- Given a continuous ring homomorphism `π : Â⟨X⟩_T →+* B` sending constants to `f(a)` and the
designated `1 * X_{k + j}` variables to the generators `E`, the integral closure of `π(Â⟨X⟩_T⁺)`
coincides with `U.plus` when `U.plus` is the plus-closure of `f(S.plus) ∪ E`. -/
private theorem integralClosure_map_weighted_plus_eq [DiscreteTopology B]
    {k : ℕ} {E : Finset B} (eE : Fin E.card ≃ E) {f : Hom S U}
    (hE : U.plus = plusClosure (f.toRingHom '' S.plus ∪ (E : Set B)))
    {T : Fin (k + E.card) → Set A} (hT : IsWeightFamily T)
    (hT_left : ∀ i : Fin k, T (Fin.castAdd E.card i) = ∅)
    (hT_right : ∀ j : Fin E.card, T (Fin.natAdd k j) = {1})
    {π : Completion (weightedRestrictedSubring T hT) →+* B} (hπc : Continuous π)
    (hπC : ∀ a : A, π (algebraMap A _ a) = f.toRingHom a)
    (hπ_right : ∀ j : Fin E.card, π ((weightedC T hT 1 * weightedX T hT (Fin.natAdd k j) :
        weightedRestrictedSubring T hT) : Completion (weightedRestrictedSubring T hT)) =
      (eE j : B)) :
    U.plus = (integralClosure ((S.weighted hT).completion.plus.map π) B).toSubring := by
  let I := integralClosure ((S.weighted hT).completion.plus.map π) B
  refine le_antisymm ?_ ?_
  · rw [hE]; refine plusClosure_le (isOpen_discrete _) (Set.union_subset ?_ ?_)
    · rintro _ ⟨a, ha, rfl⟩
      refine I.algebraMap_mem ⟨f.toRingHom a, Subring.mem_map.mpr
        ⟨(weightedC T hT a : _), S.weightedC_mem_weighted_completion_plus hT ha, ?_⟩⟩
      rw [← algebraMap_completion_weightedRestrictedSubring_apply, hπC]
    · intro b hb; let j : Fin E.card := eE.symm ⟨b, hb⟩
      refine I.algebraMap_mem ⟨b, Subring.mem_map.mpr
        ⟨((weightedC T hT 1 * weightedX T hT (Fin.natAdd k j) : weightedRestrictedSubring T hT) :
            Completion (weightedRestrictedSubring T hT)),
          S.weightedC_mul_weightedX_mem_weighted_completion_plus hT (hT_right j ▸ rfl),
          (hπ_right j).trans (congrArg Subtype.val (eE.apply_symm_apply ⟨b, hb⟩))⟩⟩
  · have := U.isRingOfIntegralElements.isIntegrallyClosedIn
    rw [Subring.integralClosure_subring_le_iff]
    refine Subring.map_le_iff_le_comap.mpr <| S.weighted_completion_plus_le_comap hT U hπc
      (fun a ha ↦ ?_) (Fin.addCases (fun i _ ht ↦ (Set.notMem_empty _ (hT_left i ▸ ht)).elim)
        fun j _ ht ↦ ?_)
    · rw [← algebraMap_completion_weightedRestrictedSubring_apply, hπC]; exact f.map_mem_plus a ha
    · rw [hT_right, Set.mem_singleton_iff] at ht; subst ht; rw [hπ_right]
      exact hE ▸ subset_plusClosure _ (Or.inr (eE j).property)

/-- **Over a discrete base, pair-level topological finite type coincides with `+`-weakly finite
type**: over a discrete base, `f.IsTopologicallyFiniteType ↔ f.IsPlusWeaklyFiniteType`. -/
theorem isTopologicallyFiniteType_iff_isPlusWeaklyFiniteType_of_discreteTopology {f : Hom S U} :
    f.IsTopologicallyFiniteType ↔ f.IsPlusWeaklyFiniteType := by
  refine ⟨IsTopologicallyFiniteType.isPlusWeaklyFiniteType, fun hf ↦ ?_⟩
  -- Given a finite set `E ⊆ U.plus` such that `U.plus` is the plus-closure of `f(S.plus) ∪ E`,
  -- adjoin a finite polynomial generating set for `B` over `A` with weight `∅` and `E` with
  -- weight `{1}`, yielding a weighted quotient presentation of `f`.
  classical
  obtain ⟨hft, E, hE⟩ := isPlusWeaklyFiniteType_iff.mp hf
  have : DiscreteTopology B := hft.discreteTopology
  let _ : Algebra A B := f.toRingHom.toAlgebra
  obtain ⟨k, ψ₀, hψ₀⟩ :=
    Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (hft.finiteType : Algebra.FiniteType A B)
  let eE := E.equivFin.symm
  let T : Fin (k + E.card) → Set A :=
    Fin.append (fun _ : Fin k ↦ (∅ : Set A)) (fun _ : Fin E.card ↦ ({1} : Set A))
  have hT : IsWeightFamily T := isWeightFamily_of_discreteTopology T
  let ev : MvPolynomial (Fin (k + E.card)) A →ₐ[A] B :=
    MvPolynomial.aeval (Fin.append (fun i ↦ ψ₀ (MvPolynomial.X i)) (fun j ↦ (eE j : B)))
  have hev_surj : Function.Surjective ev := fun b ↦ by
    obtain ⟨p, rfl⟩ := hψ₀ b
    exact ⟨MvPolynomial.rename (Fin.castAdd E.card) p, by
      simpa [ev, Function.comp_def, MvPolynomial.aeval_comp_rename, ← AlgHom.comp_apply] using
        AlgHom.congr_fun (MvPolynomial.aeval_unique ψ₀).symm p⟩
  let eW := weightedPolynomialCompletionEquivOfDiscrete T hT
  let π : Completion (weightedRestrictedSubring T hT) →+* B := ev.toRingHom.comp eW.symm.toRingHom
  have hπ : IsOpenQuotientMap π := by
    have : DiscreteUniformity (weightedRestrictedSubring T hT) :=
      IsRightUniformAddGroup.discreteUniformity
    exact ⟨hev_surj.comp eW.symm.surjective, continuous_of_discreteTopology,
      fun _ _ ↦ isOpen_discrete _⟩
  have hπC (a : A) : π (algebraMap A _ a) = f.toRingHom a := by
    simp only [π, eW, ← weightedPolynomialCompletionEquivOfDiscrete_C (T := T) (hT := hT),
      RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.symm_apply_apply, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      RingHom.algebraMap_toAlgebra]
  have hπX (i : Fin (k + E.card)) :
      π (weightedX T hT i : Completion (weightedRestrictedSubring T hT)) =
        ev (MvPolynomial.X i) := by
    simp only [π, eW, ← weightedPolynomialCompletionEquivOfDiscrete_X (T := T) (hT := hT),
      RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.symm_apply_apply]
  have hπ_right (j : Fin E.card) :
      π ((weightedC T hT 1 * weightedX T hT (Fin.natAdd k j) : weightedRestrictedSubring T hT) :
        Completion (weightedRestrictedSubring T hT)) = (eE j : B) := by
    rw [Completion.coe_mul, map_mul, ← algebraMap_completion_weightedRestrictedSubring_apply, hπC,
      map_one, one_mul, hπX]
    simp [ev]
  exact isTopologicallyFiniteType_iff_exists_isOpenQuotientMap.mpr
    ⟨k + E.card, T, Fin.addCases (fun _ ↦ by simp [T]) (fun _ ↦ by simp [T]), hT, π, hπ,
      RingHom.ext hπC, integralClosure_map_weighted_plus_eq eE hE hT (fun _ ↦ by simp [T])
        (fun _ ↦ by simp [T]) hπ.continuous hπC hπ_right⟩

/-- Over a discrete base `A`, a morphism `f : S → U` of Huber pairs whose plus rings are both the
entire ring (`S.plus = ⊤`, `U.plus = ⊤`) is topologically of finite type if and only if `B` is
discrete and `f.toRingHom` is algebraically of finite type. -/
theorem isTopologicallyFiniteType_iff_discreteTopology_and_finiteType_of_plus_eq_top
    (hS : S.plus = ⊤) (hU : U.plus = ⊤) {f : Hom S U} :
    f.IsTopologicallyFiniteType ↔ DiscreteTopology B ∧ f.toRingHom.FiniteType := by
  refine ⟨fun hf ↦ ⟨hf.isTopologicallyFiniteType_toRingHom.discreteTopology,
    hf.isTopologicallyFiniteType_toRingHom.finiteType⟩, fun ⟨_, hft⟩ ↦ ?_⟩
  classical
  rw [isTopologicallyFiniteType_iff_isPlusWeaklyFiniteType_of_discreteTopology]
  let _ : Algebra A B := f.toRingHom.toAlgebra; obtain ⟨E, hE⟩ := hft.out
  refine isPlusWeaklyFiniteType_of_plus_le (.of_finiteType hft) E
    (fun _ _ ↦ hU ▸ Subring.mem_top _) ?_
  let P : Subalgebra A B :=
    { (plusClosure (f.toRingHom '' S.plus ∪ E)).toSubsemiring with
      algebraMap_mem' := fun a ↦ subset_plusClosure _ (Or.inl ⟨a, hS ▸ Subring.mem_top a, rfl⟩) }
  exact fun _ _ ↦ (hE ▸ Algebra.adjoin_le fun _ hx ↦ subset_plusClosure _ (Or.inr hx) :
    (⊤ : Subalgebra A B) ≤ P) Algebra.mem_top

/-- Between discrete Huber rings `A` and `B`, a morphism `f : S → U` of Huber pairs with
`S.plus = ⊤` and `U.plus = ⊤` is topologically of finite type if and only if `f.toRingHom` is
algebraically of finite type. -/
theorem isTopologicallyFiniteType_iff_finiteType_of_plus_eq_top [DiscreteTopology B]
    (hS : S.plus = ⊤) (hU : U.plus = ⊤) {f : Hom S U} :
    f.IsTopologicallyFiniteType ↔ f.toRingHom.FiniteType := by
  rw [isTopologicallyFiniteType_iff_discreteTopology_and_finiteType_of_plus_eq_top hS hU]
  exact and_iff_right inferInstance

/-- A morphism `f : Pair.discrete A → Pair.discrete B` between discrete Huber pairs is topologically
of finite type if and only if its underlying ring homomorphism is algebraically of finite type. -/
theorem isTopologicallyFiniteType_iff_finiteType_discrete [DiscreteTopology B]
    {f : Hom (Pair.discrete A) (Pair.discrete B)} :
    f.IsTopologicallyFiniteType ↔ f.toRingHom.FiniteType :=
  isTopologicallyFiniteType_iff_finiteType_of_plus_eq_top Pair.discrete_plus Pair.discrete_plus

end PlusWeak

end TauCeti.Huber.Pair.Hom
