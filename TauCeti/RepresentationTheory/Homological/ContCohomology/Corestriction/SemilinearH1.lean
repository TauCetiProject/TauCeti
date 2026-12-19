/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.InvertibleIndex
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.Semilinear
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

section QuotientConjugation

variable [IsTopologicalGroup G]
variable {k Γ : Type*} [CommRing k] [Group Γ] [Module k M]
  [SMulCommClass G k M] [ContinuousConstSMul k M]
  (U : Subgroup G) [U.Normal]
  (γ : G →* Γ) (hγ : Function.Surjective γ) (hker : U = γ.ker)

private noncomputable def quotientConjRepresentation : Representation k Γ (H1 U M) :=
  (h1ConjRepresentation (k := k) (M := M) (N := U)).comp
    (QuotientGroup.liftEquiv U hγ hker).symm.toMonoidHom

private theorem quotientConjRepresentation_apply (g : G) (x : H1 U M) :
    quotientConjRepresentation (k := k) U γ hγ hker (γ g) x = explicitConj1 U g x := by
  have he : (QuotientGroup.liftEquiv U hγ hker).symm (γ g) = (g : G ⧸ U) := by
    apply (QuotientGroup.liftEquiv U hγ hker).injective
    rw [MulEquiv.apply_symm_apply, QuotientGroup.liftEquiv_mk]
  rw [quotientConjRepresentation, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, he,
    h1ConjRepresentation_quotient_mk_apply]

private theorem quotientConjRepresentation_invariants :
    ((quotientConjRepresentation (k := k) (M := M) U γ hγ hker).invariants : Set (H1 U M)) =
      H1ConjInvariants G M U := by
  ext x
  simp only [SetLike.mem_coe, Representation.mem_invariants, mem_H1ConjInvariants_iff]
  constructor
  · intro hx g
    rw [← quotientConjRepresentation_apply (k := k) U γ hγ hker g x]
    exact hx (γ g)
  · intro hx σ
    obtain ⟨g, rfl⟩ := hγ σ
    rw [quotientConjRepresentation_apply]
    exact hx g

variable [U.FiniteIndex] (hU : IsOpen (U : Set G)) (hindex : IsUnit (U.index : k))

private noncomputable def restrictionInvariantEquiv :
    H1 G M ≃ₗ[k] (quotientConjRepresentation (k := k) (M := M) U γ hγ hker).invariants := by
  let ρ := quotientConjRepresentation (k := k) (M := M) U γ hγ hker
  have hinv := quotientConjRepresentation_invariants (k := k) (M := M) U γ hγ hker
  have hres (x : H1 G M) : explicitRes1Linear (k := k) U x ∈ ρ.invariants := by
    rw [← SetLike.mem_coe, hinv, explicitRes1Linear_apply]
    exact explicitRes1_mem_conjInvariants G M U x
  let f := (explicitRes1Linear (k := k) (M := M) U).codRestrict ρ.invariants hres
  let e : H1ConjInvariants G M U ≃ ρ.invariants := Set.equivOfEq hinv.symm
  have hf : (f : H1 G M → ρ.invariants) = e ∘ explicitResConj1 G M U := by
    funext x
    apply Subtype.ext
    simp only [f, Function.comp_apply, LinearMap.codRestrict_apply, explicitRes1Linear_apply]
    calc
      explicitRes1 G M U x = (explicitResConj1 G M U x : H1 U M) :=
        (coe_explicitResConj1 G M U x).symm
      _ = (e (explicitResConj1 G M U x) : H1 U M) :=
        (congrArg Subtype.val (Set.equivOfEq_apply hinv.symm (explicitResConj1 G M U x))).symm
  have hbij : Function.Bijective f := by
    rw [hf]
    exact e.bijective.comp (explicitResConj1_bijective_of_isUnit (M := M) k U hU hindex)
  exact LinearEquiv.ofBijective f hbij

private theorem restrictionInvariantEquiv_apply (x : H1 G M) :
    (restrictionInvariantEquiv (k := k) U γ hγ hker hU hindex x : H1 U M) =
      explicitRes1 G M U x := by
  simp only [restrictionInvariantEquiv, LinearEquiv.ofBijective_apply, LinearMap.codRestrict_apply,
    explicitRes1Linear_apply]

end QuotientConjugation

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
noncomputable def h1FiniteGaloisDescentEquiv : L ⊗[k] H1 G M ≃ₗ[L] H1 U M := by
  letI : U.Normal := hker.symm ▸ (inferInstance : γ.ker.Normal)
  letI : U.FiniteIndex := hker.symm ▸ (inferInstance : γ.ker.FiniteIndex)
  let ρ := quotientConjRepresentation (k := k) (M := M) U γ hγ hker
  have hsem (σ : Γ) (a : L) (x : H1 U M) : ρ σ (a • x) = (σ • a) • ρ σ x := by
    obtain ⟨g, rfl⟩ := hγ σ
    simp only [ρ, quotientConjRepresentation_apply]
    exact explicitConj1_smul_of_semilinear U g a (γ g • a) (hsemi g a) x
  let einv := restrictionInvariantEquiv (k := k) (M := M) U γ hγ hker hU hindex
  let et := LinearEquiv.ofBijective (ρ.invariants.subtype.liftBaseChange L)
    (TauCeti.GaloisDescent.liftBaseChange_invariants_bijective_of_isGaloisGroup hsem)
  exact (einv.baseChange k L _ _).trans et

/-- The descent equivalence is induced by scalar multiplication of restricted classes. -/
@[simp]
theorem h1FiniteGaloisDescentEquiv_tmul (a : L) (x : H1 G M) :
    h1FiniteGaloisDescentEquiv U γ hγ hker hU hindex hsemi (a ⊗ₜ x) =
      a • explicitRes1 G M U x := by
  simp only [h1FiniteGaloisDescentEquiv, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    LinearEquiv.ofBijective_apply, LinearMap.liftBaseChange_tmul, Submodule.subtype_apply,
    restrictionInvariantEquiv_apply]

end FiniteGaloisDescentEquivalence

end TauCeti.ContCohomology
