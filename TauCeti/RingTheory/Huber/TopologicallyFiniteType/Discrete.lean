/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Basic

import TauCeti.Topology.Maps.OpenQuotient

/-!
# Topological finite type over a discrete ring

Over a discrete nonarchimedean ring `A`, `Â⟨X₁, …, Xₖ⟩_T ≃+* A[X₁, …, Xₖ]`, so ring-level
topological finite type collapses to algebraic finite type together with target discreteness:
`IsTopologicallyFiniteType φ ↔ DiscreteTopology B ∧ φ.FiniteType`, and finite-type homomorphisms
between discrete rings are strictly topologically of finite type.

For the pair-level comparisons (`Pair.Hom.IsTopologicallyFiniteType` over a discrete base and
`Pair.discrete`), see `TauCeti.RingTheory.Huber.TopologicallyFiniteType.Pair.Discrete`.

## Main results

* `TauCeti.Huber.weightedCompletionQuotientHom`,
  `TauCeti.Huber.isOpenQuotientMap_weightedCompletionQuotientHom`,
  `TauCeti.Huber.weightedCompletionQuotientHom_algebraMap`,
  `TauCeti.Huber.weightedCompletionQuotientHom_weightedX`,
* `TauCeti.Huber.IsTopologicallyFiniteType.discreteTopology`,
  `TauCeti.Huber.IsTopologicallyFiniteType.finiteType`,
  `TauCeti.Huber.IsStrictlyTopologicallyFiniteType.of_finiteType`,
  `TauCeti.Huber.IsTopologicallyFiniteType.of_finiteType`,
  `TauCeti.Huber.isTopologicallyFiniteType_iff_discreteTopology_and_finiteType`.

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Remark and Definition 5.48,
  Proposition and Definition 6.29, Example 6.32(1), and Definition 8.42.
* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces* (1996), §1.2.
-/

public section

open UniformSpace

namespace TauCeti.Huber

/-- **Discrete topology ascends along homomorphisms topologically of finite type**: over a discrete
ring `A`, every weighted restricted power-series ring `A⟨X⟩_T` and its completion are discrete, so
any open quotient `B` is discrete as well. -/
theorem IsTopologicallyFiniteType.discreteTopology {A : Type*} [CommRing A] [TopologicalSpace A]
    [NonarchimedeanRing A] {B : Type*} [CommRing B] [TopologicalSpace B] {φ : A →+* B}
    [DiscreteTopology A] (hφ : IsTopologicallyFiniteType φ) : DiscreteTopology B := by
  obtain ⟨k, T, _, hT, π, hπ, -⟩ := isTopologicallyFiniteType_iff.mp hφ
  have : DiscreteUniformity (weightedRestrictedSubring T hT) :=
    IsRightUniformAddGroup.discreteUniformity
  exact hπ.discreteTopology

section Helpers

variable {A : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A] [DiscreteTopology A]
  {B : Type*} [CommRing B]

/-- Transport `ψ : A[X] →ₐ[A] B` along `(weightedPolynomialCompletionEquivOfDiscrete T hT).symm`. -/
noncomputable def weightedCompletionQuotientHom {k : ℕ} (T : Fin k → Set A)
    (hT : IsWeightFamily T) {φ : A →+* B}
    (ψ : letI : Algebra A B := φ.toAlgebra; MvPolynomial (Fin k) A →ₐ[A] B) :
    Completion (weightedRestrictedSubring T hT) →+* B :=
  letI : Algebra A B := φ.toAlgebra
  ψ.toRingHom.comp (weightedPolynomialCompletionEquivOfDiscrete T hT).symm.toRingHom

/-- Between discrete rings, a surjective `A[X₁, …, Xₖ] →ₐ[A] B` gives an open quotient map. -/
theorem isOpenQuotientMap_weightedCompletionQuotientHom [TopologicalSpace B]
    [DiscreteTopology B] {k : ℕ} (T : Fin k → Set A) (hT : IsWeightFamily T) {φ : A →+* B}
    (ψ : letI : Algebra A B := φ.toAlgebra; MvPolynomial (Fin k) A →ₐ[A] B)
    (hψ : Function.Surjective ψ) :
    IsOpenQuotientMap (weightedCompletionQuotientHom T hT ψ) := by
  let _ : Algebra A B := φ.toAlgebra
  have : DiscreteUniformity (weightedRestrictedSubring T hT) :=
    IsRightUniformAddGroup.discreteUniformity
  exact ⟨hψ.comp (weightedPolynomialCompletionEquivOfDiscrete T hT).symm.surjective,
    continuous_of_discreteTopology, fun _ _ ↦ isOpen_discrete _⟩

/-- `weightedCompletionQuotientHom` restricts to `φ` on scalars. -/
theorem weightedCompletionQuotientHom_algebraMap {k : ℕ} (T : Fin k → Set A)
    (hT : IsWeightFamily T) {φ : A →+* B}
    (ψ : letI : Algebra A B := φ.toAlgebra; MvPolynomial (Fin k) A →ₐ[A] B) (a : A) :
    weightedCompletionQuotientHom T hT ψ
      (algebraMap A (Completion (weightedRestrictedSubring T hT)) a) = φ a := by
  let _ : Algebra A B := φ.toAlgebra
  simp only [weightedCompletionQuotientHom,
    ← weightedPolynomialCompletionEquivOfDiscrete_C (T := T) (hT := hT),
    RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.symm_apply_apply, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    RingHom.algebraMap_toAlgebra]

/-- `weightedCompletionQuotientHom` sends the `i`-th restricted variable `weightedX T hT i` to
`ψ (MvPolynomial.X i)`. -/
theorem weightedCompletionQuotientHom_weightedX {k : ℕ} (T : Fin k → Set A)
    (hT : IsWeightFamily T) {φ : A →+* B}
    (ψ : letI : Algebra A B := φ.toAlgebra; MvPolynomial (Fin k) A →ₐ[A] B) (i : Fin k) :
    weightedCompletionQuotientHom T hT ψ
      (weightedX T hT i : Completion (weightedRestrictedSubring T hT)) =
      ψ (MvPolynomial.X i) := by
  let _ : Algebra A B := φ.toAlgebra
  simp only [weightedCompletionQuotientHom,
    ← weightedPolynomialCompletionEquivOfDiscrete_X (T := T) (hT := hT),
    RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.symm_apply_apply]

end Helpers

section Ring

variable {A : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A] [DiscreteTopology A]
  {B : Type*} [CommRing B] [TopologicalSpace B] {φ : A →+* B}

/-- Over a discrete nonarchimedean ring `A`, every ring homomorphism `φ : A →+* B` topologically of
finite type is algebraically of finite type (`RingHom.FiniteType`), because `B` is a quotient of
`Â⟨X₁, …, Xₖ⟩_T ≃+* A[X₁, …, Xₖ]`. -/
theorem IsTopologicallyFiniteType.finiteType (hφ : IsTopologicallyFiniteType φ) :
    φ.FiniteType := by
  obtain ⟨k, T, _, hT, π, hπ, rfl⟩ := isTopologicallyFiniteType_iff.mp hφ
  let e := weightedPolynomialCompletionEquivOfDiscrete T hT
  have hcomp : (π.comp e.toRingHom).comp (algebraMap A (MvPolynomial (Fin k) A)) =
      π.comp (algebraMap A (Completion (weightedRestrictedSubring T hT))) := by
    ext a; simp [e, MvPolynomial.algebraMap_eq]
  rw [← hcomp]
  exact (RingHom.finiteType_algebraMap.mpr inferInstance).comp_surjective
    (hπ.surjective.comp e.surjective)

/-- Between discrete rings (`A` nonarchimedean), an algebraically finite-type homomorphism
`φ : A →+* B` is strictly topologically of finite type: any polynomial presentation
`A[X₁, …, Xₖ] ↠ B` transports along `A[X₁, …, Xₖ] ≃+* Â⟨X₁, …, Xₖ⟩` to an open quotient map. -/
theorem IsStrictlyTopologicallyFiniteType.of_finiteType [DiscreteTopology B] (hφ : φ.FiniteType) :
    IsStrictlyTopologicallyFiniteType φ := by
  let _ : Algebra A B := φ.toAlgebra
  obtain ⟨k, ψ, hψ⟩ :=
    Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (hφ : Algebra.FiniteType A B)
  exact isStrictlyTopologicallyFiniteType_iff.mpr
    ⟨k, weightedCompletionQuotientHom _ isWeightFamily_one_weight ψ,
      isOpenQuotientMap_weightedCompletionQuotientHom _ isWeightFamily_one_weight ψ hψ,
      RingHom.ext (weightedCompletionQuotientHom_algebraMap _ isWeightFamily_one_weight ψ)⟩

/-- Between discrete rings (`A` nonarchimedean), an algebraically finite-type homomorphism
`φ : A →+* B` is topologically of finite type. -/
theorem IsTopologicallyFiniteType.of_finiteType [DiscreteTopology B] (hφ : φ.FiniteType) :
    IsTopologicallyFiniteType φ :=
  (IsStrictlyTopologicallyFiniteType.of_finiteType hφ).isTopologicallyFiniteType

/-- **Characterization of topological finite type over a discrete base**: for a discrete
nonarchimedean ring `A` and an arbitrary topological ring `B`, a ring homomorphism `φ : A →+* B`
is topologically of finite type if and only if `B` is discrete and `φ` is algebraically of finite
type. -/
theorem isTopologicallyFiniteType_iff_discreteTopology_and_finiteType :
    IsTopologicallyFiniteType φ ↔ DiscreteTopology B ∧ φ.FiniteType :=
  ⟨fun h ↦ ⟨h.discreteTopology, h.finiteType⟩, fun ⟨_, h⟩ ↦ .of_finiteType h⟩

end Ring

end TauCeti.Huber
