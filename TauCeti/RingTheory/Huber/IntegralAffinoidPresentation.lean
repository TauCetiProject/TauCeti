/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.Analysis.Normed.Ring.Ultra
public import TauCeti.RingTheory.Huber.Restricted.Adic
import TauCeti.RingTheory.Huber.Normed
import TauCeti.RingTheory.Huber.WeightedEval.Completion

/-!
# Integral presentations of affinoid algebras

Let `K` be a nonarchimedean field with valuation ring `V = {a | ‖a‖ ≤ 1}`, and let `A₀` be an open
bounded subring of a commutative `K`-algebra `A` with a topology. An integral affinoid presentation
of `A₀` is a continuous surjection `V⟨X₁, …, Xₙ⟩ → A₀` which on constants is the scalar map
`K → A`. This is the situation in which Kiehl studies submodules of finitely generated
`A₀`-modules; there `A` is an affinoid algebra, but the definition asks for no compatibility of the
topology of `A` with its algebra operations.

If `V` is noetherian, for instance a discrete valuation ring, then so is `A₀`, and every submodule
of a finitely generated `A₀`-module is finitely generated.

## Main definitions

* `TauCeti.Huber.IntegralAffinoidPresentation`: an integral presentation of `A₀ ⊆ A` over `V ⊆ K`.
* `TauCeti.Huber.IntegralAffinoidPresentation.self`: for complete `K`, the presentation in zero
  variables of the unit ball of `K` over itself.

## Main results

* `TauCeti.Huber.IntegralAffinoidPresentation.isNoetherianRing`: if `V` is noetherian,
  then `A₀` is noetherian.
* `TauCeti.Huber.IntegralAffinoidPresentation.fg_of_discrete`: if `V` is a discrete
  valuation ring, then every submodule of a finitely generated `A₀`-module is finitely generated.

## References

* R. Kiehl, *Der Endlichkeitssatz für eigentliche Abbildungen in der nichtarchimedischen
  Funktionentheorie*, Invent. Math. 2 (1967), §5 (Anhang), Satz 5.1.
* S. Bosch, *Lectures on Formal and Rigid Geometry*, §6.4.
-/

public section

namespace TauCeti.Huber

open UniformSpace

/-- An **integral affinoid presentation** of a subring `A₀` of a commutative `K`-algebra `A`
equipped with a topology, over the valuation ring `V` of the nonarchimedean field `K`: the subring
`A₀` is open and bounded, and it is the image of a continuous homomorphism `V⟨X₁, …, Xₙ⟩ → A₀` which
on constants is the scalar map `K → A`. The topology need not be compatible with the algebra
operations of `A`. -/
structure IntegralAffinoidPresentation (K A : Type*) [NormedField K] [IsUltrametricDist K]
    [CommRing A] [TopologicalSpace A] [Algebra K A] (V : Subring K) (A₀ : Subring A) where
  /-- The coefficient ring `V` is the closed unit ball of `K`. -/
  mem_coeff_iff : ∀ a : K, a ∈ V ↔ ‖a‖ ≤ 1
  /-- The subring `A₀` is open in `A`. -/
  isOpen : IsOpen (A₀ : Set A)
  /-- The subring `A₀` is bounded in `A`. -/
  isBounded : IsBounded (A₀ : Set A)
  /-- The number of variables. -/
  numVars : ℕ
  /-- The coefficient homomorphism `V → A₀`. -/
  coeffHom : V →+* A₀
  /-- The coefficient homomorphism is the restriction of the scalar map `K → A`. -/
  coe_coeffHom : ∀ a : V, (coeffHom a : A) = algebraMap K A a
  /-- The presentation homomorphism `V⟨X₁, …, Xₙ⟩ → A₀`. -/
  toRingHom : restrictedMvPowerSeriesCompletion numVars V →+* A₀
  /-- The presentation homomorphism is continuous. -/
  continuous_toRingHom : Continuous toRingHom
  /-- The presentation homomorphism is surjective. -/
  toRingHom_surjective : Function.Surjective toRingHom
  /-- On constants the presentation homomorphism is the coefficient homomorphism. -/
  toRingHom_algebraMap : ∀ a : V, toRingHom (algebraMap V _ a) = coeffHom a

namespace IntegralAffinoidPresentation

attribute [simp] coe_coeffHom

section

variable {K A : Type*} [NormedField K] [IsUltrametricDist K] [CommRing A]
  [TopologicalSpace A] [Algebra K A] {V : Subring K} {A₀ : Subring A}

/-- The presentation homomorphism on constants, in the simp normal form of the structure map: `simp`
rewrites `algebraMap V _ a` to the constant series `weightedC _ _ a`. -/
@[simp]
theorem toRingHom_coe_weightedC (P : IntegralAffinoidPresentation K A V A₀) (a : V) :
    P.toRingHom ((weightedC (fun _ : Fin P.numVars ↦ ({1} : Set V)) isWeightFamily_one_weight a :
      weightedRestrictedSubring (fun _ : Fin P.numVars ↦ ({1} : Set V)) isWeightFamily_one_weight) :
        Completion (weightedRestrictedSubring _ _)) = P.coeffHom a :=
  (congrArg P.toRingHom
    (algebraMap_completion_weightedRestrictedSubring_apply _ _ _ a).symm).trans
      (P.toRingHom_algebraMap a)

/-- **A subring with an integral affinoid presentation over a noetherian valuation ring is
noetherian.** -/
theorem isNoetherianRing (P : IntegralAffinoidPresentation K A V A₀) [IsNoetherianRing V] :
    IsNoetherianRing A₀ := by
  obtain ⟨I, hI⟩ : ∃ I : Ideal V, IsAdic I := by
    obtain _ | ⟨⟨_, rfl⟩⟩ := NormedField.discreteTopology_or_nontriviallyNormedField K
    · exact ⟨⊥, is_bot_adic_iff.mpr inferInstance⟩
    have hV : (V : Set K) = Metric.closedBall 0 1 := by
      ext a
      simp [P.mem_coeff_iff]
    obtain ⟨ϖ, hϖ₀, hϖ₁⟩ := NormedField.exists_norm_lt_one K
    exact ⟨_, V.isAdic_span_singleton_of_isOpen_of_isBounded
      (hV ▸ IsUltrametricDist.isOpen_closedBall 0 one_ne_zero)
      (hV ▸ isBounded_closedBall_zero 1)
      (isPseudoUniformizer_iff_norm_lt_one.mpr ⟨norm_pos_iff.mp hϖ₀, hϖ₁⟩)
      ((P.mem_coeff_iff ϖ).mpr hϖ₁.le)⟩
  have := isNoetherianRing_restrictedMvPowerSeriesCompletion_of_isAdic P.numVars hI
  exact isNoetherianRing_of_surjective _ _ P.toRingHom P.toRingHom_surjective

/-- **Kiehl's finiteness of integral submodules, for a discrete valuation.** Let `A₀` have an
integral affinoid presentation over the valuation ring `V` of `K`. If `V` is a discrete valuation
ring, then every `A₀`-submodule of a finitely generated `A₀`-module is finitely generated. -/
theorem fg_of_discrete (P : IntegralAffinoidPresentation K A V A₀) [IsDiscreteValuationRing V]
    {M : Type*} [AddCommGroup M] [Module A₀ M] [Module.Finite A₀ M] (N : Submodule A₀ M) :
    N.FG :=
  have := P.isNoetherianRing
  IsNoetherian.noetherian N

end

section Self

variable (K : Type*) [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- The closed unit ball of a complete nonarchimedean field has the presentation in zero variables
over itself, with the identity as coefficient homomorphism. -/
noncomputable def self :
    IntegralAffinoidPresentation K K (Subring.unitClosedBall K) (Subring.unitClosedBall K) where
  mem_coeff_iff _ := Subring.mem_unitClosedBall
  isOpen := Subring.isOpen_unitClosedBall K
  isBounded := Subring.coe_unitClosedBall (R := K) ▸ isBounded_closedBall_zero 1
  numVars := 0
  coeffHom := RingHom.id _
  coe_coeffHom _ := rfl
  toRingHom := weightedEvalHomCompletion (φ := RingHom.id _) (b := ![]) isWeightFamily_one_weight
    continuousAt_id (isWeightBounded_of_isWeightedVarPowerBounded
      ((isWeightedVarPowerBounded_iff _ _ _).mpr finZeroElim))
  continuous_toRingHom := continuous_weightedEvalHomCompletion _ _ _
  toRingHom_surjective a := ⟨algebraMap _ _ a, by
    rw [algebraMap_completion_weightedRestrictedSubring_apply, weightedEvalHomCompletion_coe,
      weightedEvalHom_weightedC, RingHom.id_apply]⟩
  toRingHom_algebraMap a := by
    rw [algebraMap_completion_weightedRestrictedSubring_apply, weightedEvalHomCompletion_coe,
      weightedEvalHom_weightedC]

/-- The presentation of the unit ball over itself has no variables. -/
@[simp]
theorem self_numVars : (self K).numVars = 0 := (rfl)

/-- The coefficient homomorphism of the presentation of the unit ball over itself is the
identity. -/
@[simp]
theorem self_coeffHom : (self K).coeffHom = RingHom.id _ := (rfl)

end Self

end IntegralAffinoidPresentation

end TauCeti.Huber
