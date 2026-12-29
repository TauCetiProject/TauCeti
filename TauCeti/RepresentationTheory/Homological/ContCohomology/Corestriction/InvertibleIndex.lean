/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.Semilinear
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.CoprimeDescent
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree.Module

/-!
# Continuous first cohomology and an invertible subgroup index

The general restriction–corestriction criterion of `CoprimeDescent` gives bijectivity of
restriction onto the conjugation invariants for an open normal subgroup of finite index when
index multiplication is invertible. Here the index is assumed to act by a unit of the coefficient
semiring, including continuous vector-space coefficients over a characteristic-zero field.
No discreteness or bounded exponent assumption is required. For a finite quotient specified by
a surjective homomorphism, the restriction bijection gives a linear equivalence onto the
invariant submodule of its conjugation representation.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., §1.5–1.6,
  for restriction and corestriction.
-/

public section

namespace TauCeti.ContCohomology

universe uG uM

variable {G : Type uG} {M : Type uM} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- Restriction onto the conjugation invariants for continuous module coefficients when the
subgroup index acts by a unit of the coefficient semiring. -/
theorem explicitResConj1_bijective_of_isUnit (R : Type*) [Semiring R] [Module R M]
    [SMulCommClass G R M] [ContinuousConstSMul R M]
    (N : Subgroup G) [N.Normal] [N.FiniteIndex] (hN : IsOpen (N : Set G))
    (hR : IsUnit (N.index : R)) : Function.Bijective (explicitResConj1 G M N) := by
  have hbij (A : Type (max uG uM)) [AddCommMonoid A] [Module R A] :
      Function.Bijective (N.index • · : A → A) := by
    simpa only [Nat.cast_smul_eq_nsmul] using hR.smul_bijective (β := A)
  exact N.explicitResConj1_bijective_of_index_nsmul hN (hbij (H1 G M)) (hbij (H1 N M)).injective

/-- Restriction onto the conjugation invariants for continuous vector-space coefficients over
a characteristic-zero field. -/
theorem explicitResConj1_bijective_of_charZero (R : Type*) [Field R] [CharZero R] [Module R M]
    [SMulCommClass G R M] [ContinuousConstSMul R M]
    (N : Subgroup G) [N.Normal] [N.FiniteIndex] (hN : IsOpen (N : Set G)) :
    Function.Bijective (explicitResConj1 G M N) :=
  explicitResConj1_bijective_of_isUnit R N hN
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Subgroup.FiniteIndex.index_ne_zero))

section QuotientInvariants

variable {k Γ : Type*} [CommRing k] [Group Γ] [Module k M]
  [SMulCommClass G k M] [ContinuousConstSMul k M]
  (U : Subgroup G) [U.Normal]
  (γ : G →* Γ) (hγ : Function.Surjective γ) (hker : U = γ.ker)

/-- The invariant carrier of the transported conjugation representation is exactly the
conjugation-invariant subgroup of first cohomology. -/
theorem _root_.Subgroup.quotientConjRepresentation_invariants :
    ((U.quotientConjRepresentation (k := k) (M := M) γ hγ hker).invariants : Set (H1 U M)) =
      H1ConjInvariants G M U := by
  ext x
  simp only [SetLike.mem_coe, Representation.mem_invariants, mem_H1ConjInvariants_iff]
  rw [hγ.forall]
  simp only [Subgroup.quotientConjRepresentation_apply]

variable [U.FiniteIndex] (hU : IsOpen (U : Set G)) (hindex : IsUnit (U.index : k))

/-- When the index of the open normal subgroup is invertible in the coefficient ring,
restriction is a linear equivalence onto the invariant submodule of its finite quotient
conjugation representation. -/
noncomputable def _root_.Subgroup.restrictionInvariantEquiv :
    H1 G M ≃ₗ[k] (U.quotientConjRepresentation (k := k) (M := M) γ hγ hker).invariants := by
  let ρ := U.quotientConjRepresentation (k := k) (M := M) γ hγ hker
  have hinv := U.quotientConjRepresentation_invariants (k := k) (M := M) γ hγ hker
  have hres (x : H1 G M) : U.explicitRes1Linear (k := k) x ∈ ρ.invariants := by
    rw [← SetLike.mem_coe, hinv, Subgroup.explicitRes1Linear_apply]
    exact explicitRes1_mem_conjInvariants G M U x
  let f := (U.explicitRes1Linear (k := k) (M := M)).codRestrict ρ.invariants hres
  let e : H1ConjInvariants G M U ≃ ρ.invariants := Set.equivOfEq hinv.symm
  have hf : (f : H1 G M → ρ.invariants) = e ∘ explicitResConj1 G M U := by
    funext x
    apply Subtype.ext
    simp only [f, Function.comp_apply, LinearMap.codRestrict_apply,
      Subgroup.explicitRes1Linear_apply]
    calc
      explicitRes1 G M U x = (explicitResConj1 G M U x : H1 U M) :=
        (coe_explicitResConj1 G M U x).symm
      _ = (e (explicitResConj1 G M U x) : H1 U M) :=
        (congrArg Subtype.val (Set.equivOfEq_apply hinv.symm (explicitResConj1 G M U x))).symm
  have hbij : Function.Bijective f := by
    rw [hf]
    exact e.bijective.comp (explicitResConj1_bijective_of_isUnit (M := M) k U hU hindex)
  exact LinearEquiv.ofBijective f hbij

/-- The linear equivalence sends a class to its usual restriction, viewed in the invariant
submodule. -/
@[simp]
theorem _root_.Subgroup.restrictionInvariantEquiv_apply (x : H1 G M) :
    (U.restrictionInvariantEquiv (k := k) γ hγ hker hU hindex x : H1 U M) =
      explicitRes1 G M U x := by
  simp only [Subgroup.restrictionInvariantEquiv, LinearEquiv.ofBijective_apply,
    LinearMap.codRestrict_apply, Subgroup.explicitRes1Linear_apply]

end QuotientInvariants

end TauCeti.ContCohomology
