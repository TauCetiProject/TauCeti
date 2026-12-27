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

/-!
# Integral presentations of affinoid algebras

Let `K` be a nonarchimedean field with valuation ring `V = {a | ‖a‖ ≤ 1}`, and let `A₀` be an open
bounded subring of a topological `K`-algebra `A`. An integral affinoid presentation of `A₀` is a
continuous surjection `V⟨X₁, …, Xₙ⟩ → A₀` which on constants is the scalar map `K → A`. This is the
situation in which Kiehl studies submodules of finitely generated `A₀`-modules.

If `V` is noetherian, for instance a discrete valuation ring, then so is `A₀`, and every submodule
of a finitely generated `A₀`-module is finitely generated.

## Main definitions

* `TauCeti.Huber.IntegralAffinoidPresentation`: an integral presentation of `A₀ ⊆ A` over `V ⊆ K`.
* `TauCeti.Huber.IntegralAffinoidPresentation.self`: for complete `K`, the presentation in zero
  variables of the unit ball of `K` over itself.

## Main results

* `TauCeti.Huber.IntegralAffinoidPresentation.isNoetherianRing`: if the absolute value of `K` is
  nontrivial and `V` is noetherian, then `A₀` is noetherian.
* `TauCeti.Huber.IntegralAffinoidPresentation.fg_of_discrete`: if the absolute value of `K` is
  nontrivial and `V` is a discrete valuation ring, then every submodule of a finitely generated
  `A₀`-module is finitely generated.

## References

* R. Kiehl, *Der Endlichkeitssatz für eigentliche Abbildungen in der nichtarchimedischen
  Funktionentheorie*, Invent. Math. 2 (1967), §5 (Anhang), Satz 5.1.
* S. Bosch, *Lectures on Formal and Rigid Geometry*, §6.4.
-/

public section

namespace TauCeti.Huber

open UniformSpace

/-- An **integral affinoid presentation** of a subring `A₀` of a topological `K`-algebra `A`, over
the valuation ring `V` of the nonarchimedean field `K`: the subring `A₀` is open and bounded, and it
is the image of a continuous homomorphism `V⟨X₁, …, Xₙ⟩ → A₀` which on constants is the scalar map
`K → A`. -/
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
  surjective_toRingHom : Function.Surjective toRingHom
  /-- On constants the presentation homomorphism is the coefficient homomorphism. -/
  toRingHom_algebraMap : ∀ a : V, toRingHom (algebraMap V _ a) = coeffHom a

namespace IntegralAffinoidPresentation

attribute [simp] coe_coeffHom

section Noetherian

variable {K A : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CommRing A]
  [TopologicalSpace A] [Algebra K A] {V : Subring K} {A₀ : Subring A}

/-- **A subring with an integral affinoid presentation over a noetherian valuation ring is
noetherian**, when the absolute value of `K` is nontrivial. -/
theorem isNoetherianRing (P : IntegralAffinoidPresentation K A V A₀) [IsNoetherianRing V] :
    IsNoetherianRing A₀ := by
  have hV : (V : Set K) = Metric.closedBall 0 1 := by
    ext a
    simp [P.mem_coeff_iff]
  obtain ⟨ϖ, hϖ₀, hϖ₁⟩ := NormedField.exists_norm_lt_one K
  have hϖ : IsPseudoUniformizer ϖ :=
    isPseudoUniformizer_iff.mpr
      ⟨(norm_pos_iff.mp hϖ₀).isUnit, tendsto_pow_atTop_nhds_zero_of_norm_lt_one hϖ₁⟩
  have hI := V.isAdic_span_singleton_of_isOpen_of_isBounded
    (hV ▸ IsUltrametricDist.isOpen_closedBall 0 one_ne_zero)
    (hV ▸ isBounded_closedBall_zero 1) hϖ ((P.mem_coeff_iff ϖ).mpr hϖ₁.le)
  have := isNoetherianRing_restrictedMvPowerSeriesCompletion_of_isAdic P.numVars hI
  exact isNoetherianRing_of_surjective _ _ P.toRingHom P.surjective_toRingHom

/-- **Kiehl's finiteness of integral submodules, for a discrete valuation.** Let `A₀` have an
integral affinoid presentation over the valuation ring `V` of `K`. If the absolute value of `K` is
nontrivial and `V` is a discrete valuation ring, then every `A₀`-submodule of a finitely generated
`A₀`-module is finitely generated. -/
theorem fg_of_discrete (P : IntegralAffinoidPresentation K A V A₀) [IsDiscreteValuationRing V]
    {M : Type*} [AddCommGroup M] [Module A₀ M] [Module.Finite A₀ M] (N : Submodule A₀ M) :
    N.FG :=
  have := P.isNoetherianRing
  IsNoetherian.noetherian N

end Noetherian

section Self

/-- For a complete Hausdorff ring `R`, the evaluation `R⟨⟩ → R` of restricted series in zero
variables. -/
private noncomputable def zeroVariablesHom (R : Type*) [CommRing R] [TopologicalSpace R]
    [NonarchimedeanRing R] [T0Space R]
    (_h : @CompleteSpace R (IsTopologicalAddGroup.rightUniformSpace R)) :
    restrictedMvPowerSeriesCompletion 0 R →+* R :=
  letI := IsTopologicalAddGroup.rightUniformSpace R
  haveI := isUniformAddGroup_of_addCommGroup (G := R)
  (Completion.extensionHom (RingHom.id R) continuous_id).comp
    (restrictedMvPowerSeriesCompletionFinZeroEquiv (A := R)).toRingHom

private theorem continuous_zeroVariablesHom (R : Type*) [CommRing R] [TopologicalSpace R]
    [NonarchimedeanRing R] [T0Space R]
    (_h : @CompleteSpace R (IsTopologicalAddGroup.rightUniformSpace R)) :
    Continuous (zeroVariablesHom R _h) := by
  let _ := IsTopologicalAddGroup.rightUniformSpace R
  have _ := isUniformAddGroup_of_addCommGroup (G := R)
  exact (Completion.continuous_extension (f := RingHom.id R)).comp
    (continuous_restrictedMvPowerSeriesCompletionFinZeroEquiv (A := R))

private theorem zeroVariablesHom_algebraMap (R : Type*) [CommRing R] [TopologicalSpace R]
    [NonarchimedeanRing R] [T0Space R]
    (_h : @CompleteSpace R (IsTopologicalAddGroup.rightUniformSpace R)) (a : R) :
    zeroVariablesHom R _h (algebraMap R _ a) = a := by
  let _ := IsTopologicalAddGroup.rightUniformSpace R
  have _ := isUniformAddGroup_of_addCommGroup (G := R)
  have ha : algebraMap R (restrictedMvPowerSeriesCompletion 0 R) a =
      restrictedMvPowerSeriesCompletionFinZeroEquiv.symm (a : Completion R) := by
    rw [restrictedMvPowerSeriesCompletionFinZeroEquiv_symm_coe, Completion.algebraMap_def]
    congr 1
    rw [RingEquiv.eq_symm_apply]
    simp
  rw [ha, zeroVariablesHom, RingHom.comp_apply]
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply]
  exact Completion.extensionHom_coe (RingHom.id R) continuous_id a

variable (K : Type*) [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

private theorem completeSpace_unitClosedBall :
    @CompleteSpace (Subring.unitClosedBall K)
      (IsTopologicalAddGroup.rightUniformSpace (Subring.unitClosedBall K)) := by
  have hc : IsClosed (Subring.unitClosedBall K : Set K) := by
    rw [Subring.coe_unitClosedBall]
    exact Metric.isClosed_closedBall
  have : CompleteSpace (Subring.unitClosedBall K) := hc.completeSpace_coe
  rwa [IsUniformAddGroup.rightUniformSpace_eq]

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
  toRingHom := zeroVariablesHom _ (completeSpace_unitClosedBall K)
  continuous_toRingHom := continuous_zeroVariablesHom _ _
  surjective_toRingHom a := ⟨algebraMap _ _ a, zeroVariablesHom_algebraMap _ _ a⟩
  toRingHom_algebraMap := zeroVariablesHom_algebraMap _ _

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
