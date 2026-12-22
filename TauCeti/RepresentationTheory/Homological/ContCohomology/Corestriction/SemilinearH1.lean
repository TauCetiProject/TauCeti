/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.InvertibleIndex
public import TauCeti.RepresentationTheory.GaloisDescent.Finite
public import Mathlib.LinearAlgebra.TensorProduct.Lift

/-!
# Finite Galois descent for continuous first cohomology

Suppose a finite Galois group `Γ` acts on a field extension `L/k`, and an open normal
subgroup `U` of `G` is the kernel of a surjective homomorphism to `Γ`. The index of `U`
must be invertible in `k`. When the ambient group acts `k`-linearly and semilinearly over
`L` through that quotient, and `U` acts `L`-linearly, restriction identifies the first
cohomology over `U` with scalar extension of the first cohomology over `G`.

The construction uses restriction and corestriction, followed by ordinary finite Galois
descent on the conjugation-invariant classes.

## References

* O. Brinon and B. Conrad, *CMI Summer School Notes on p-adic Hodge Theory*, §14.3,
  Proposition 14.3.3 and Theorem 14.3.4, pp. 253–254.
* J. S. Milne, *Algebraic Groups* (2017), Appendix A.64 (Galois descent).
-/

open TauCeti ContCohomology

public section

namespace TauCeti.ContCohomology

variable {G M : Type*} [Group G] [TopologicalSpace G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

section FiniteGaloisDescentEquivalence

open scoped TensorProduct

variable [IsTopologicalGroup G]
variable {k L Γ : Type*} [Field k] [Field L] [Algebra k L]
  [Group Γ] [MulSemiringAction Γ L] [IsGaloisGroup Γ k L] [Finite Γ]
  [Module k M] [Module L M] [IsScalarTower k L M]
  [SMulCommClass G k M] [ContinuousConstSMul k M] [ContinuousConstSMul L M]
  (U : Subgroup G) [SMulCommClass U L M]
  (γ : G →* Γ) (hγ : Function.Surjective γ) (hker : U = γ.ker)

variable (hU : IsOpen (U : Set G)) (hindex : IsUnit (U.index : k))
  (hsemi : ∀ (g : G) (a : L) (m : M), g • (a • m) = (γ g • a) • (g • m))

/-- For a finite Galois group acting on `L/k`, a surjection from `G` onto that group with open
kernel `U` of index invertible in `k`, and coefficients on which `G` acts `k`-linearly and
semilinearly over `L` and `U` acts `L`-linearly, restriction and scalar extension identify
first cohomology over `U` with scalar extension of first cohomology over `G`. -/
noncomputable def _root_.Subgroup.h1FiniteGaloisDescentEquiv : L ⊗[k] H1 G M ≃ₗ[L] H1 U M := by
  letI : U.Normal := hker.symm ▸ (inferInstance : γ.ker.Normal)
  letI : U.FiniteIndex := hker.symm ▸ (inferInstance : γ.ker.FiniteIndex)
  let ρ := U.quotientConjRepresentation (k := k) (M := M) γ hγ hker
  have hsem (σ : Γ) (a : L) (x : H1 U M) : ρ σ (a • x) = (σ • a) • ρ σ x := by
    obtain ⟨g, rfl⟩ := hγ σ
    simp only [ρ, Subgroup.quotientConjRepresentation_apply]
    exact U.explicitConj1_smul_of_semilinear g a (γ g • a) (hsemi g a) x
  let einv := U.restrictionInvariantEquiv (k := k) (M := M) γ hγ hker hU hindex
  let et := LinearEquiv.ofBijective (ρ.invariants.subtype.liftBaseChange L)
    (TauCeti.GaloisDescent.liftBaseChange_invariants_bijective_of_isGaloisGroup hsem)
  exact (einv.baseChange k L _ _).trans et

/-- The descent equivalence is induced by scalar multiplication of restricted classes. -/
@[simp]
theorem _root_.Subgroup.h1FiniteGaloisDescentEquiv_tmul (a : L) (x : H1 G M) :
    U.h1FiniteGaloisDescentEquiv γ hγ hker hU hindex hsemi (a ⊗ₜ x) =
      a • explicitRes1 G M U x := by
  simp only [Subgroup.h1FiniteGaloisDescentEquiv, LinearEquiv.trans_apply,
    LinearEquiv.baseChange_tmul, LinearEquiv.ofBijective_apply, LinearMap.liftBaseChange_tmul,
    Submodule.subtype_apply, Subgroup.restrictionInvariantEquiv_apply]

end FiniteGaloisDescentEquivalence

end TauCeti.ContCohomology
