/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.LocalizationTopology.Completion
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Basic

import TauCeti.RingTheory.Huber.WeightedEval.Quotient
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Complete
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.PairOfDefinition
import TauCeti.RingTheory.Ideal.Operations

/-!
# A rational localisation as a quotient of `A⟨X₁, …, Xₖ⟩`

Wedhorn's Example 6.38 presents the coordinate ring of a rational subset as a quotient of a
restricted power series ring. For a presentation `(T, s)` whose numerators other than `s` are
listed by `t : Fin k → A`, this file constructs the identification

```text
A⟨X₁, …, Xₖ⟩ ⧸ (t₁ - s X₁, …, tₖ - s Xₖ)  ≃  A⟨T/s⟩,      Xᵢ ↦ tᵢ/s,
```

as an isomorphism of topological rings compatible with the structure maps from `A`. It asks `A`
to be a complete Huber ring, the relation ideal to be closed, every `tᵢ` to lie in `T`, every
element of `T` to be `s` or some `tᵢ`, and `T` together with `s` to generate the unit ideal.

The denominator need not be listed even when it is a numerator: `({f, 1}, 1)` with `t = (f)`,
`({1}, f)` with `t = (1)`, and `({f², f, 1}, f)` with `t = (f², 1)` all satisfy the hypotheses.

## Main definitions

* `TauCeti.Huber.rationalRelationIdeal`: the ideal `(t₁ - s X₁, …, tₖ - s Xₖ)` of
  `A⟨X₁, …, Xₖ⟩`.
* `TauCeti.Huber.PairOfDefinition.rationalQuotientRingEquiv`: the identification of the quotient
  with `A⟨T/s⟩`.
* `TauCeti.Huber.PairOfDefinition.rationalQuotientHom`: the identification precomposed with the
  quotient map, presenting `A⟨T/s⟩` directly as a quotient of `A⟨X₁, …, Xₖ⟩`.

## Main results

* `TauCeti.Huber.rationalRelationIdeal_quotientMk_weightedC_mul_weightedX`: in the quotient the
  classes of `s` and `Xᵢ` multiply to the class of `tᵢ`.
* `TauCeti.Huber.isUnit_rationalRelationIdeal_quotientMk_weightedC`: the class of `s` is a unit
  when `s` and the `tᵢ` generate the unit ideal.
* `TauCeti.Huber.PairOfDefinition.rationalQuotientRingEquiv_quotientMk_weightedC`,
  `TauCeti.Huber.PairOfDefinition.rationalQuotientRingEquiv_quotientMk_weightedX`,
  `TauCeti.Huber.PairOfDefinition.rationalQuotientRingEquiv_symm_toCompletionLoc` and
  `TauCeti.Huber.PairOfDefinition.rationalQuotientRingEquiv_symm_coe_divBy`: the identification and
  its inverse on constants and on the variables.
* `TauCeti.Huber.PairOfDefinition.rationalQuotientRingEquiv_algebraMap`: the identification is
  compatible with the structure maps from `A`.
* `TauCeti.Huber.PairOfDefinition.continuous_rationalQuotientRingEquiv` and its `symm` form: the
  identification is one of topological rings.
* `TauCeti.Huber.PairOfDefinition.rationalQuotientHom_surjective`,
  `TauCeti.Huber.PairOfDefinition.continuous_rationalQuotientHom`,
  `TauCeti.Huber.PairOfDefinition.rationalQuotientHom_weightedC`,
  `TauCeti.Huber.PairOfDefinition.rationalQuotientHom_weightedX` and
  `TauCeti.Huber.PairOfDefinition.rationalQuotientHom_weightedC_mul_weightedX`: the presentation
  map is a continuous surjection, and its values on constants and on the relations.
* `TauCeti.Huber.PairOfDefinition.rationalQuotientHom_eq_zero_iff_mem`: the kernel of the
  presentation map is the relation ideal, as an iff usable in both directions. Together with the
  bullet above these characterise a map out of `A⟨T/s⟩` without mentioning the quotient.
* `TauCeti.Huber.PairOfDefinition.isOpenQuotientMap_of_map_weightedC_of_map_weightedX` and
  `TauCeti.Huber.PairOfDefinition.ker_eq_closure_rationalRelationIdeal`: without the closedness
  hypothesis, a continuous homomorphism with the values of the presentation map is an open
  quotient map, and its kernel is the closure of the relation ideal.

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Example 6.38.

## Provenance

AINTLIB (`github.com/CBirkbeck/AINTLIB`, branch `dev/adic-spaces`, commit `37bbdaeb9`, Apache-2.0),
`projects/AdicSpaces/Adic spaces/Example638.lean`, proves the two one-variable cases as
`example638Plus_equiv`, `B⟨X⟩ ⧸ (b - X) ≃+* presheafValue (trivialPlusDatum P b)`, and
`example638Minus_equiv`, `B⟨X⟩ ⧸ (1 - b X) ≃+* presheafValue (trivialMinusDatum P b)`, over its own
`TateAlgebra` and `presheafValue`. This file states the identification for `k` variables and an
arbitrary presentation, against this repository's `weightedRestrictedSubring` and
`toCompletionLoc`; no AINTLIB code is copied.
-/

public section

namespace TauCeti.Huber

open TauCeti.Localization

section RelationIdeal

variable {A : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A] {k : ℕ}

/-- **The relation ideal `(t₁ - s X₁, …, tₖ - s Xₖ)`** of `A⟨X₁, …, Xₖ⟩`, the ring of restricted
power series in `k` variables (the weighted restricted series with weight `{1}`). In the quotient
the class of `s` times the class of `Xᵢ` is the class of `tᵢ`
(`rationalRelationIdeal_quotientMk_weightedC_mul_weightedX`).
`PairOfDefinition.rationalQuotientRingEquiv` identifies the quotient with `A⟨T/s⟩`.

Compare `TauCeti.Huber.PairOfDefinition.laurentRelationIdeal`, the ideal `(t/s - X)` of
`A⟨T/s⟩⟨X⟩`: its quotient adjoins one more fraction to `A⟨T/s⟩`, whereas the quotient by this
ideal builds `A⟨T/s⟩` from `A`. -/
noncomputable def rationalRelationIdeal (t : Fin k → A) (s : A) : Ideal (weightedRestrictedSubring
    (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight) :=
  Ideal.span (Set.range fun i ↦ weightedC _ isWeightFamily_one_weight (t i) -
    weightedC _ isWeightFamily_one_weight s * weightedX _ isWeightFamily_one_weight i)

/-- `rationalRelationIdeal t s` is the span of the `tᵢ - s Xᵢ`. The definition's body is not
exposed across module boundaries, so rewrite with this lemma to reach the generators; for computing
in the quotient, `rationalRelationIdeal_quotientMk_weightedC_mul_weightedX` is usually more
direct. -/
theorem rationalRelationIdeal_def (t : Fin k → A) (s : A) : rationalRelationIdeal t s = Ideal.span
    (Set.range fun i ↦ weightedC _ isWeightFamily_one_weight (t i) -
      weightedC _ isWeightFamily_one_weight s * weightedX _ isWeightFamily_one_weight i) := (rfl)

/-- **The relations the ideal imposes**: in `A⟨X₁, …, Xₖ⟩ ⧸ (tᵢ - s Xᵢ)` the class of the constant
`s` times the class of the variable `Xᵢ` is the class of the constant `tᵢ`. `simp` rewrites this
product only with the class of `s` on the left; for the other order, rewrite with `mul_comm` first.
When the class of `s` is a unit (`isUnit_rationalRelationIdeal_quotientMk_weightedC`), this
identifies the class of `Xᵢ` with the class of `tᵢ` times the inverse of the class of `s`. -/
@[simp]
theorem rationalRelationIdeal_quotientMk_weightedC_mul_weightedX (t : Fin k → A) (s : A)
    (i : Fin k) :
    Ideal.Quotient.mk (rationalRelationIdeal t s) (weightedC _ isWeightFamily_one_weight s) *
        Ideal.Quotient.mk (rationalRelationIdeal t s) (weightedX _ isWeightFamily_one_weight i) =
      Ideal.Quotient.mk (rationalRelationIdeal t s) (weightedC _ isWeightFamily_one_weight (t i)) :=
  -- `tᵢ - s Xᵢ` is a generator of the ideal
  Eq.symm <| Ideal.Quotient.eq.2 <| Ideal.subset_span ⟨i, rfl⟩

/-- **`s` becomes a unit in `A⟨X₁, …, Xₖ⟩ ⧸ (tᵢ - s Xᵢ)`** when `s` and the numerators `tᵢ` generate
the unit ideal of `A`. -/
theorem isUnit_rationalRelationIdeal_quotientMk_weightedC {t : Fin k → A} {s : A}
    (hspan : Ideal.span (insert s (Set.range t)) = ⊤) : IsUnit (Ideal.Quotient.mk
      (rationalRelationIdeal t s) (weightedC _ isWeightFamily_one_weight s)) := by
  -- the pullback of `([s])` to `A` contains `s` and each `tᵢ`, as `[tᵢ] = [s] [Xᵢ]`, so it is `⊤`
  rw [← Ideal.span_singleton_eq_top, ← Ideal.comap_eq_top_iff (f := (Ideal.Quotient.mk _).comp
    (weightedC _ isWeightFamily_one_weight)), ← top_le_iff, ← hspan, Ideal.span_le,
    Set.insert_subset_iff, Set.range_subset_iff]
  exact ⟨Ideal.mem_span_singleton_self _, fun i ↦ Ideal.mem_span_singleton.2 <| Dvd.intro _ <|
    rationalRelationIdeal_quotientMk_weightedC_mul_weightedX t s i⟩

-- The relations hold modulo every ideal `I` that contains the relation ideal.
private theorem quotientMk_weightedC_mul_weightedX_of_le {t : Fin k → A} {s : A}
    {I : Ideal (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
      isWeightFamily_one_weight)} (hI : rationalRelationIdeal t s ≤ I) (i : Fin k) :
    Ideal.Quotient.mk I (weightedC _ isWeightFamily_one_weight s) *
        Ideal.Quotient.mk I (weightedX _ isWeightFamily_one_weight i) =
      Ideal.Quotient.mk I (weightedC _ isWeightFamily_one_weight (t i)) := by
  simpa only [map_mul, Ideal.Quotient.factor_mk] using congrArg (Ideal.Quotient.factor hI)
    (rationalRelationIdeal_quotientMk_weightedC_mul_weightedX t s i)

private theorem isUnit_quotientMk_weightedC_of_le {t : Fin k → A} {s : A}
    {I : Ideal (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
      isWeightFamily_one_weight)} (hI : rationalRelationIdeal t s ≤ I)
    (hspan : Ideal.span (insert s (Set.range t)) = ⊤) :
    IsUnit (Ideal.Quotient.mk I (weightedC _ isWeightFamily_one_weight s)) := by
  simpa only [Ideal.Quotient.factor_mk] using
    (isUnit_rationalRelationIdeal_quotientMk_weightedC hspan).map (Ideal.Quotient.factor hI)

-- In the quotient, `u/s` for `u = s` or `u = tᵢ` is `1` or the class of a variable, so it is
-- power-bounded.
private theorem isPowerBounded_quotientMk_weightedC_mul_unit_inv {t : Fin k → A} {s : A}
    {I : Ideal (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
      isWeightFamily_one_weight)} (hI : rationalRelationIdeal t s ≤ I)
    (hunit : IsUnit ((Ideal.Quotient.mk I).comp (weightedC _ isWeightFamily_one_weight) s)) {u : A}
    (hu : u = s ∨ u ∈ Set.range t) : IsPowerBounded
      ((Ideal.Quotient.mk I).comp (weightedC _ isWeightFamily_one_weight) u * ↑hunit.unit⁻¹) := by
  rcases hu with rfl | ⟨i, rfl⟩
  · simp
  -- `tᵢ/s` is the class of `Xᵢ`
  · convert (isPowerBounded_weightedX_one_weight i).quotientMk I using 1
    exact (Units.mul_inv_eq_iff_eq_mul _).2 <|
      (quotientMk_weightedC_mul_weightedX_of_le hI i).symm.trans (mul_comm _ _)

private theorem rationalRelationIdeal_eq_closure {t : Fin k → A} {s : A}
    (hcl : IsClosed (rationalRelationIdeal t s : Set (weightedRestrictedSubring
      (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight))) :
    rationalRelationIdeal t s = (rationalRelationIdeal t s).closure :=
  (Ideal.closure_eq_of_isClosed _ hcl).symm

end RelationIdeal

namespace PairOfDefinition

section ToCompletion

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  (P : PairOfDefinition A) (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S]
  [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S) {k : ℕ} (t : Fin k → A)
  (ht : ∀ i, t i ∈ T) {I : Ideal (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
    isWeightFamily_one_weight)} (hI : I = (rationalRelationIdeal t s).closure)

include ht hI

-- The private maps below are between `A⟨T/s⟩` and the quotient by the closure `I` of the relation
-- ideal. The public identification is the case in which the relation ideal is closed.

-- The map out of the quotient: constants go through the structure map, and `Xᵢ` goes to `tᵢ/s`.
private theorem existsUnique_continuous_ringHom_rationalQuotient_toCompletion :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ∃! ψ : (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight ⧸
        I) →+* UniformSpace.Completion S, Continuous ψ ∧
      (∀ a, ψ (Ideal.Quotient.mk _ (weightedC _ isWeightFamily_one_weight a)) =
        toCompletionLoc P T s S hden a) ∧
      ∀ i, ψ (Ideal.Quotient.mk _ (weightedX _ isWeightFamily_one_weight i)) =
        ((divBy (t i) s : S) : UniformSpace.Completion S) := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  have _ := isHuberRing_locUniformSpace P T s S hden
  -- each `Xᵢ` goes to the fraction `tᵢ/s`, which is power-bounded because `tᵢ ∈ T`
  refine existsUnique_continuous_ringHom_quotient_weightedRestrictedSubring
    isWeightFamily_one_weight (continuous_toCompletionLoc P T s S hden).continuousAt
    ((isWeightBounded_one_weight_iff_forall_isPowerBounded _ _).2 fun i ↦
      isPowerBounded_completion_coe_of_isPowerBounded
        (isPowerBounded_divBy_locUniformSpace P T s S hden (ht i))) ?_
  -- the evaluation is continuous and kills each `tᵢ - s Xᵢ`, so the closure of the relation ideal
  -- lies in its kernel
  rw [hI]
  refine Ideal.closure_le_ker_of_continuous (continuous_weightedEvalHom _ _ _) ?_
  simp [rationalRelationIdeal_def, Ideal.span_le, Set.range_subset_iff, -coe_weightedEvalHom,
    weightedEvalHom_weightedC, weightedEvalHom_weightedX, ← UniformSpace.Completion.coe_mul]

-- The map `A⟨X₁, …, Xₖ⟩ ⧸ I → A⟨T/s⟩` out of the quotient, where `I` is the closure of
-- `(tᵢ - s Xᵢ)`.
private noncomputable def rationalQuotientToCompletion :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight ⧸
      I) →+* UniformSpace.Completion S :=
  (existsUnique_continuous_ringHom_rationalQuotient_toCompletion P T s S hden t ht hI).choose

private theorem continuous_rationalQuotientToCompletion :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    Continuous (rationalQuotientToCompletion P T s S hden t ht hI) :=
  (existsUnique_continuous_ringHom_rationalQuotient_toCompletion P T s S hden t ht
    hI).choose_spec.1.1

private theorem rationalQuotientToCompletion_quotientMk_weightedC (a : A) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    rationalQuotientToCompletion P T s S hden t ht hI
        (Ideal.Quotient.mk _ (weightedC _ isWeightFamily_one_weight a)) =
      toCompletionLoc P T s S hden a :=
  (existsUnique_continuous_ringHom_rationalQuotient_toCompletion P T s S hden t
    ht hI).choose_spec.1.2.1 a

private theorem rationalQuotientToCompletion_quotientMk_weightedX (i : Fin k) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    rationalQuotientToCompletion P T s S hden t ht hI
        (Ideal.Quotient.mk _ (weightedX _ isWeightFamily_one_weight i)) =
      ((divBy (t i) s : S) : UniformSpace.Completion S) :=
  (existsUnique_continuous_ringHom_rationalQuotient_toCompletion P T s S hden t
    ht hI).choose_spec.1.2.2 i

-- A continuous homomorphism with the values of the presentation map factors through the quotient.
private theorem eq_rationalQuotientToCompletion_comp :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ∀ φ : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight →+*
      UniformSpace.Completion S, Continuous φ →
      (∀ a, φ (weightedC _ isWeightFamily_one_weight a) = toCompletionLoc P T s S hden a) →
      (∀ i, φ (weightedX _ isWeightFamily_one_weight i) =
        ((divBy (t i) s : S) : UniformSpace.Completion S)) →
      φ = (rationalQuotientToCompletion P T s S hden t ht hI).comp (Ideal.Quotient.mk I) := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  intro φ hφ hC hX
  refine weightedRestrictedSubring_ringHom_ext_of_continuous isWeightFamily_one_weight hφ
    ((continuous_rationalQuotientToCompletion P T s S hden t ht hI).comp continuous_quot_mk)
    (fun a ↦ ?_) fun i ↦ ?_
  · rw [hC, RingHom.comp_apply, rationalQuotientToCompletion_quotientMk_weightedC]
  · rw [hX, RingHom.comp_apply, rationalQuotientToCompletion_quotientMk_weightedX]

end ToCompletion

section Closure

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsHuberRing A] [CompleteSpace A] (P : PairOfDefinition A) (T : Set A) (s : A) (S : Type*)
  [CommRing S] [Algebra A S] [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S)
  {k : ℕ} (t : Fin k → A) (ht : ∀ i, t i ∈ T) (hsplit : ∀ u ∈ T, u = s ∨ u ∈ Set.range t)
  (hspan : Ideal.span (insert s T) = ⊤)
  {I : Ideal (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight)}
  (hI : I = (rationalRelationIdeal t s).closure)

include hsplit hspan hI

-- The map into the quotient, from the universal property of `A⟨T/s⟩`: in the quotient `s` is a
-- unit and each `u/s` for `u ∈ T` is power-bounded.
private theorem existsUnique_continuous_ringHom_completion_rationalQuotient :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ∃! g : UniformSpace.Completion S →+* (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
        isWeightFamily_one_weight ⧸ I), Continuous g ∧
      g.comp (toCompletionLoc P T s S hden) = (Ideal.Quotient.mk I).comp
        (weightedC _ isWeightFamily_one_weight) := by
  have hle : rationalRelationIdeal t s ≤ I := hI ▸ subset_closure
  have hcl : IsClosed (I : Set (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
      isWeightFamily_one_weight)) := hI ▸ isClosed_closure
  -- the quotient is complete, and separated because the ideal is closed, as the universal
  -- property asks of its target
  let _ : UniformSpace (_ ⧸ I) := IsTopologicalAddGroup.rightUniformSpace _
  have _ : IsUniformAddGroup (_ ⧸ I) := isUniformAddGroup_of_addCommGroup
  have _ : CompleteSpace (_ ⧸ I) := QuotientAddGroup.completeSpace_right _ _
  -- `T` is finite, as it lies in `{s} ∪ range t`
  have hT : T.Finite := ((Set.finite_range t).insert s).subset fun u hu ↦ hsplit u hu
  exact existsUnique_continuous_ringHom_completion_locTopology_of_isBounded_submonoidClosure P T
    s S hden
    (continuous_quot_mk.comp (continuous_weightedC isWeightFamily_one_weight)).continuousAt
    (isUnit_quotientMk_weightedC_of_le hle <| Ideal.span_insert_eq_top_of_subset
      (fun u hu ↦ Set.mem_insert_iff.mpr (hsplit u hu)) hspan)
    (isBounded_submonoidClosure (hT.image _) fun _ ⟨u, hu, h⟩ ↦
      h ▸ isPowerBounded_quotientMk_weightedC_mul_unit_inv hle _ (hsplit u hu))

-- The map `A⟨T/s⟩ → A⟨X₁, …, Xₖ⟩ ⧸ I` into the quotient, where `I` is the closure of
-- `(tᵢ - s Xᵢ)`.
private noncomputable def completionToRationalQuotient :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    UniformSpace.Completion S →+* (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
      isWeightFamily_one_weight ⧸ I) :=
  (existsUnique_continuous_ringHom_completion_rationalQuotient P T s S hden t hsplit hspan
    hI).choose

private theorem continuous_completionToRationalQuotient :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    Continuous (completionToRationalQuotient P T s S hden t hsplit hspan hI) :=
  (existsUnique_continuous_ringHom_completion_rationalQuotient P T s S hden t hsplit hspan
    hI).choose_spec.1.1

private theorem completionToRationalQuotient_toCompletionLoc (a : A) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    completionToRationalQuotient P T s S hden t hsplit hspan hI (toCompletionLoc P T s S hden a) =
      Ideal.Quotient.mk _ (weightedC _ isWeightFamily_one_weight a) :=
  DFunLike.congr_fun (existsUnique_continuous_ringHom_completion_rationalQuotient P T s S hden t
    hsplit hspan hI).choose_spec.1.2 a

include ht

-- Into the quotient and back out again is the identity of `A⟨T/s⟩`.
private theorem rationalQuotientToCompletion_comp_completionToRationalQuotient :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    (rationalQuotientToCompletion P T s S hden t ht hI).comp
      (completionToRationalQuotient P T s S hden t hsplit hspan hI) = RingHom.id _ := by
  -- a continuous map out of `A⟨T/s⟩` is determined on `A`
  refine eq_id_of_comp_toCompletionLoc_eq_self P T s S hden _
    ((continuous_rationalQuotientToCompletion P T s S hden t ht hI).comp
      (continuous_completionToRationalQuotient P T s S hden t hsplit hspan hI)) <|
    RingHom.ext fun a ↦ ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, completionToRationalQuotient_toCompletionLoc,
    rationalQuotientToCompletion_quotientMk_weightedC]

-- Out of the quotient and back in again is the identity of the quotient.
private theorem completionToRationalQuotient_comp_rationalQuotientToCompletion :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    (completionToRationalQuotient P T s S hden t hsplit hspan hI).comp
      (rationalQuotientToCompletion P T s S hden t ht hI) = RingHom.id _ := by
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  have hle : rationalRelationIdeal t s ≤ I := hI ▸ subset_closure
  have hcl : IsClosed (I : Set (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
      isWeightFamily_one_weight)) := hI ▸ isClosed_closure
  have hC := completionToRationalQuotient_toCompletionLoc P T s S hden t hsplit hspan hI
  -- a continuous map out of the quotient is determined on constants and on the variables; on `Xᵢ`
  -- it is the image of `tᵢ/s`, and it and the class of `Xᵢ` solve `[s] x = [tᵢ]` with `[s]` a unit
  refine Ideal.Quotient.ringHom_ext <| weightedRestrictedSubring_ringHom_ext_of_continuous
    isWeightFamily_one_weight (((continuous_completionToRationalQuotient P T s S hden t hsplit
      hspan hI).comp (continuous_rationalQuotientToCompletion P T s S hden t ht hI)).comp
      continuous_quot_mk) continuous_quot_mk (fun a ↦ ?_) fun i ↦ ?_
  · rw [RingHom.comp_apply, RingHom.comp_apply, rationalQuotientToCompletion_quotientMk_weightedC,
      hC, RingHom.id_comp]
  · refine (isUnit_quotientMk_weightedC_of_le hle
      (Ideal.span_insert_eq_top_of_subset
        (fun u hu ↦ Set.mem_insert_iff.mpr (hsplit u hu)) hspan)).mul_left_cancel ?_
    rw [RingHom.id_comp, quotientMk_weightedC_mul_weightedX_of_le hle, ← hC, ← hC]
    simp [rationalQuotientToCompletion_quotientMk_weightedX, ← map_mul,
      ← UniformSpace.Completion.coe_mul]

end Closure

section Identification

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsHuberRing A] [CompleteSpace A] (P : PairOfDefinition A) (T : Set A) (s : A) (S : Type*)
  [CommRing S] [Algebra A S] [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S)
  {k : ℕ} (t : Fin k → A) (ht : ∀ i, t i ∈ T) (hsplit : ∀ u ∈ T, u = s ∨ u ∈ Set.range t)
  (hspan : Ideal.span (insert s T) = ⊤)

include ht hsplit hspan

/-- **`A⟨T/s⟩` as a quotient of `A⟨X₁, …, Xₖ⟩`, without a closedness hypothesis**: a continuous
ring homomorphism `A⟨X₁, …, Xₖ⟩ → A⟨T/s⟩` that is the structure map on constants and sends `Xᵢ` to
`tᵢ/s` is an open quotient map. Its kernel is given by
`ker_eq_closure_rationalRelationIdeal`. -/
theorem isOpenQuotientMap_of_map_weightedC_of_map_weightedX :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ∀ φ : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight →+*
      UniformSpace.Completion S, Continuous φ →
      (∀ a, φ (weightedC _ isWeightFamily_one_weight a) = toCompletionLoc P T s S hden a) →
      (∀ i, φ (weightedX _ isWeightFamily_one_weight i) =
        ((divBy (t i) s : S) : UniformSpace.Completion S)) → IsOpenQuotientMap φ := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  intro φ hφ hC hX
  let e : (_ ⧸ (rationalRelationIdeal t s).closure) ≃ₜ UniformSpace.Completion S :=
    { toFun := rationalQuotientToCompletion P T s S hden t ht rfl
      invFun := completionToRationalQuotient P T s S hden t hsplit hspan rfl
      left_inv := RingHom.congr_fun
        (completionToRationalQuotient_comp_rationalQuotientToCompletion P T s S hden t ht hsplit
          hspan rfl)
      right_inv := RingHom.congr_fun
        (rationalQuotientToCompletion_comp_completionToRationalQuotient P T s S hden t ht hsplit
          hspan rfl)
      continuous_toFun := continuous_rationalQuotientToCompletion P T s S hden t ht rfl
      continuous_invFun := continuous_completionToRationalQuotient P T s S hden t hsplit hspan rfl }
  rw [eq_rationalQuotientToCompletion_comp P T s S hden t ht rfl φ hφ hC hX, RingHom.coe_comp]
  exact e.isOpenQuotientMap.comp (QuotientRing.isOpenQuotientMap_mk _)

/-- **The kernel of the presentation of `A⟨T/s⟩`**, without a closedness hypothesis: a continuous
ring homomorphism `A⟨X₁, …, Xₖ⟩ → A⟨T/s⟩` that is the structure map on constants and sends `Xᵢ` to
`tᵢ/s` has the closure of `(t₁ - s X₁, …, tₖ - s Xₖ)` as its kernel. -/
theorem ker_eq_closure_rationalRelationIdeal :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ∀ φ : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight →+*
      UniformSpace.Completion S, Continuous φ →
      (∀ a, φ (weightedC _ isWeightFamily_one_weight a) = toCompletionLoc P T s S hden a) →
      (∀ i, φ (weightedX _ isWeightFamily_one_weight i) =
        ((divBy (t i) s : S) : UniformSpace.Completion S)) →
      RingHom.ker φ = (rationalRelationIdeal t s).closure := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  intro φ hφ hC hX
  have hinj : Function.Injective (rationalQuotientToCompletion P T s S hden t ht rfl) :=
    Function.LeftInverse.injective (RingHom.congr_fun
      (completionToRationalQuotient_comp_rationalQuotientToCompletion P T s S hden t ht hsplit
        hspan rfl))
  rw [eq_rationalQuotientToCompletion_comp P T s S hden t ht rfl φ hφ hC hX,
    RingHom.ker_comp_of_injective _ hinj, Ideal.mk_ker]

variable (hcl : IsClosed (rationalRelationIdeal t s : Set (weightedRestrictedSubring
  (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight)))

include hcl

/-- **Wedhorn's Example 6.38**: over a complete Huber ring `A`, for a presentation `(T, s)` and a
listing `t : Fin k → A` of numerators, the ring isomorphism

```text
A⟨X₁, …, Xₖ⟩ ⧸ (t₁ - s X₁, …, tₖ - s Xₖ)  ≃  A⟨T/s⟩
```

that is the structure map from `A` on constants and sends `Xᵢ` to `tᵢ/s`. The hypotheses: every
`tᵢ` lies in `T` (`ht`), every element of `T` is `s` or some `tᵢ` (`hsplit`), `T` and `s`
generate the unit ideal (`hspan`), and the relation ideal is closed (`hcl`). For instance, `hcl`
holds when `A` is a separated strongly noetherian Tate ring, by
`TauCeti.Huber.isClosed_of_isNoetherian`. -/
noncomputable def rationalQuotientRingEquiv :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight ⧸
      rationalRelationIdeal t s) ≃+* UniformSpace.Completion S :=
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  -- the two maps are mutually inverse, so they assemble into the identification
  RingEquiv.ofRingHom
    (rationalQuotientToCompletion P T s S hden t ht (rationalRelationIdeal_eq_closure hcl))
    (completionToRationalQuotient P T s S hden t hsplit hspan
      (rationalRelationIdeal_eq_closure hcl))
    (rationalQuotientToCompletion_comp_completionToRationalQuotient P T s S hden t ht hsplit hspan
      (rationalRelationIdeal_eq_closure hcl))
    (completionToRationalQuotient_comp_rationalQuotientToCompletion P T s S hden t ht hsplit hspan
      (rationalRelationIdeal_eq_closure hcl))

/-- **On constants the identification is the structure map** `A → A⟨T/s⟩`. The values on the
variables are given by `rationalQuotientRingEquiv_quotientMk_weightedX`, and
`rationalQuotientRingEquiv_symm_toCompletionLoc` is the same fact read through the inverse. -/
@[simp]
theorem rationalQuotientRingEquiv_quotientMk_weightedC (a : A) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    rationalQuotientRingEquiv P T s S hden t ht hsplit hspan hcl
        (Ideal.Quotient.mk _ (weightedC _ isWeightFamily_one_weight a)) =
      toCompletionLoc P T s S hden a :=
  rationalQuotientToCompletion_quotientMk_weightedC P T s S hden t ht
      (rationalRelationIdeal_eq_closure hcl) a

/-- **The identification is compatible with the structure maps from `A`**: it sends the image of
`a` under `algebraMap A (A⟨X₁, …, Xₖ⟩ ⧸ (tᵢ - s Xᵢ))` to the image of `a` in `A⟨T/s⟩`. This is
`rationalQuotientRingEquiv_quotientMk_weightedC` stated through the `A`-algebra structure of the
quotient, which is the form that composes with `algebraMap`, for instance under `RingHom.ext`. -/
@[simp]
theorem rationalQuotientRingEquiv_algebraMap (a : A) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    rationalQuotientRingEquiv P T s S hden t ht hsplit hspan hcl (algebraMap A _ a) =
      toCompletionLoc P T s S hden a :=
  rationalQuotientRingEquiv_quotientMk_weightedC P T s S hden t ht hsplit hspan hcl a

/-- **The identification sends `Xᵢ` to `tᵢ/s`**: the class of the variable goes to the image in
`A⟨T/s⟩` of the fraction `divBy (t i) s`. The inverse form is
`rationalQuotientRingEquiv_symm_coe_divBy`. -/
@[simp]
theorem rationalQuotientRingEquiv_quotientMk_weightedX (i : Fin k) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    rationalQuotientRingEquiv P T s S hden t ht hsplit hspan hcl
        (Ideal.Quotient.mk _ (weightedX _ isWeightFamily_one_weight i)) =
      ((divBy (t i) s : S) : UniformSpace.Completion S) :=
  rationalQuotientToCompletion_quotientMk_weightedX P T s S hden t ht
      (rationalRelationIdeal_eq_closure hcl) i

/-- **The inverse identification on `A`**: it sends the image of `a` in `A⟨T/s⟩` to the class of
the constant `a`. Use it with `rw`: `simp` first rewrites `toCompletionLoc` by
`toCompletionLoc_apply`, so the left-hand side is not in simp normal form. -/
theorem rationalQuotientRingEquiv_symm_toCompletionLoc (a : A) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    (rationalQuotientRingEquiv P T s S hden t ht hsplit hspan hcl).symm
        (toCompletionLoc P T s S hden a) =
      Ideal.Quotient.mk _ (weightedC _ isWeightFamily_one_weight a) :=
  completionToRationalQuotient_toCompletionLoc P T s S hden t hsplit hspan
      (rationalRelationIdeal_eq_closure hcl) a

/-- **The inverse identification sends `tᵢ/s` to `Xᵢ`**: the image in `A⟨T/s⟩` of the fraction
`divBy (t i) s` goes to the class of the variable. `simp` and `rw` find it only while the numerator
is still of the form `t i`; for a concrete listing such as `![f, g]`, whose entries `simp` evaluates
first, `simp [RingEquiv.symm_apply_eq]` reaches the class of the variable through
`rationalQuotientRingEquiv_quotientMk_weightedX` instead. -/
@[simp]
theorem rationalQuotientRingEquiv_symm_coe_divBy (i : Fin k) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    (rationalQuotientRingEquiv P T s S hden t ht hsplit hspan hcl).symm
        ((divBy (t i) s : S) : UniformSpace.Completion S) =
      Ideal.Quotient.mk _ (weightedX _ isWeightFamily_one_weight i) := by
  simp [RingEquiv.symm_apply_eq]

/-- The identification `A⟨X₁, …, Xₖ⟩ ⧸ (tᵢ - s Xᵢ) ≃+* A⟨T/s⟩` is continuous. With
`continuous_rationalQuotientRingEquiv_symm` this makes it an isomorphism of topological rings. -/
theorem continuous_rationalQuotientRingEquiv :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    Continuous (rationalQuotientRingEquiv P T s S hden t ht hsplit hspan hcl) :=
  continuous_rationalQuotientToCompletion P T s S hden t ht (rationalRelationIdeal_eq_closure hcl)

/-- The inverse of the identification `A⟨X₁, …, Xₖ⟩ ⧸ (tᵢ - s Xᵢ) ≃+* A⟨T/s⟩` is continuous. With
`continuous_rationalQuotientRingEquiv` this makes it an isomorphism of topological rings. -/
theorem continuous_rationalQuotientRingEquiv_symm :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    Continuous (rationalQuotientRingEquiv P T s S hden t ht hsplit hspan hcl).symm :=
  continuous_completionToRationalQuotient P T s S hden t hsplit hspan
      (rationalRelationIdeal_eq_closure hcl)

/-- **The presentation map `A⟨X₁, …, Xₖ⟩ → A⟨T/s⟩`**: the quotient map by the relation ideal
`(tᵢ - s Xᵢ)` followed by `rationalQuotientRingEquiv`. It exhibits the completed rational
localisation as a quotient of a restricted power-series ring in one stroke, which is what a
caller wanting generators and relations for `A⟨T/s⟩` needs: it is surjective
(`rationalQuotientHom_surjective`) and continuous (`continuous_rationalQuotientHom`), sends a
constant to its image under the structure map (`rationalQuotientHom_weightedC`), takes the
relations to zero (`rationalQuotientHom_weightedC_mul_weightedX`), and has the relation ideal for
its kernel (`rationalQuotientHom_eq_zero_iff_mem`). Its hypotheses are those of
`rationalQuotientRingEquiv`. -/
noncomputable def rationalQuotientHom :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight →+*
      UniformSpace.Completion S :=
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  (rationalQuotientRingEquiv P T s S hden t ht hsplit hspan hcl).toRingHom.comp
    (Ideal.Quotient.mk _)

/-- **The presentation map is surjective**: every element of `A⟨T/s⟩` is the image of a restricted
power series. This is what lets a statement about `A⟨T/s⟩` be checked on restricted power series,
as the Laurent-cover chase does. -/
theorem rationalQuotientHom_surjective :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    Function.Surjective (rationalQuotientHom P T s S hden t ht hsplit hspan hcl) := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  rw [rationalQuotientHom]
  dsimp only
  rw [RingEquiv.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe]
  exact (RingEquiv.surjective _).comp Ideal.Quotient.mk_surjective

/-- **The presentation map is continuous.** With `rationalQuotientHom_surjective` this is what
makes it usable as a presentation of the topological ring `A⟨T/s⟩`: a continuous map out of
`A⟨T/s⟩` may be tested after composing with it, by
`TauCeti.Huber.weightedRestrictedSubring_ringHom_ext_of_continuous`. -/
theorem continuous_rationalQuotientHom :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    Continuous (rationalQuotientHom P T s S hden t ht hsplit hspan hcl) :=
  (continuous_rationalQuotientRingEquiv P T s S hden t ht hsplit hspan hcl).comp continuous_quot_mk

/-- **The presentation map on constants** is the structure map `A → A⟨T/s⟩`. -/
@[simp]
theorem rationalQuotientHom_weightedC (a : A) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    rationalQuotientHom P T s S hden t ht hsplit hspan hcl
        (weightedC _ isWeightFamily_one_weight a) =
      toCompletionLoc P T s S hden a :=
  rationalQuotientRingEquiv_quotientMk_weightedC P T s S hden t ht hsplit hspan hcl a

/-- **The presentation map sends `Xᵢ` to `tᵢ/s`.** -/
@[simp]
theorem rationalQuotientHom_weightedX (i : Fin k) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    rationalQuotientHom P T s S hden t ht hsplit hspan hcl
        (weightedX _ isWeightFamily_one_weight i) =
      ((divBy (t i) s : S) : UniformSpace.Completion S) :=
  rationalQuotientRingEquiv_quotientMk_weightedX P T s S hden t ht hsplit hspan hcl i

/-- **The presentation map takes the relations to zero**: the images of the constant `s` and of
the variable `Xᵢ` multiply to the image of the constant `tᵢ`. This is the relation `tᵢ - s Xᵢ`
read in `A⟨T/s⟩`, and it is stated this way rather than as `Xᵢ ↦ tᵢ/s` so that it can be used
without naming the fraction; where `s` is invertible in `A⟨T/s⟩` it determines the image of
`Xᵢ`. Unlike the neighbouring normal-form rules this one is not `@[simp]`, and cannot be: `simp`
rewrites the left factor by `rationalQuotientHom_weightedC` and then by `toCompletionLoc_apply`,
so this left-hand side is not in simp normal form. Use it with `rw`, or state the goal with the
left factor already rewritten. -/
theorem rationalQuotientHom_weightedC_mul_weightedX (i : Fin k) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    rationalQuotientHom P T s S hden t ht hsplit hspan hcl
          (weightedC _ isWeightFamily_one_weight s) *
        rationalQuotientHom P T s S hden t ht hsplit hspan hcl
          (weightedX _ isWeightFamily_one_weight i) =
      rationalQuotientHom P T s S hden t ht hsplit hspan hcl
        (weightedC _ isWeightFamily_one_weight (t i)) := by
  rw [rationalQuotientHom, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, ← map_mul,
    rationalRelationIdeal_quotientMk_weightedC_mul_weightedX]

/-- **The kernel of the presentation map is the relation ideal**: a restricted power series is
taken to zero exactly when it lies in `(t₁ - s X₁, …, tₖ - s Xₖ)`. Read left to right this turns
a vanishing statement in `A⟨T/s⟩` back into a membership in `A⟨X₁, …, Xₖ⟩`; read right to left it
is `rationalRelationIdeal`'s defining property carried through the quotient map, so a caller can
also use it to show that a value of the presentation map vanishes. Together with
`rationalQuotientHom_surjective`, `rationalQuotientHom_weightedC` and
`rationalQuotientHom_weightedC_mul_weightedX` it presents `A⟨T/s⟩` by generators and relations
without mentioning the quotient. -/
@[simp]
theorem rationalQuotientHom_eq_zero_iff_mem
    {u : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight} :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    rationalQuotientHom P T s S hden t ht hsplit hspan hcl u = 0 ↔
      u ∈ rationalRelationIdeal t s := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  rw [rationalQuotientHom]
  dsimp only
  rw [RingEquiv.toRingHom_eq_coe, RingHom.comp_apply, RingHom.coe_coe,
    map_eq_zero_iff _ (RingEquiv.injective _), Ideal.Quotient.eq_zero_iff_mem]

end Identification

end PairOfDefinition

end TauCeti.Huber

end
