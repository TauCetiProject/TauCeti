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

Suppose an open normal subgroup is the kernel of a surjective homomorphism to a finite
Galois group. When the whole group acts semilinearly on the coefficient vector space
and the subgroup acts linearly, restriction identifies the first cohomology over the
subgroup with scalar extension of the first cohomology over the whole group.

The construction uses restriction and corestriction, followed by ordinary finite Galois
descent on the conjugation-invariant classes.
-/

open TauCeti ContCohomology

public section

namespace TauCeti.ContCohomology

variable {G M : Type*} [Group G] [TopologicalSpace G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

section FiniteGaloisDescent

open scoped TensorProduct

variable [IsTopologicalGroup G]
variable {k L : Type*} [Field k] [CharZero k] [Field L] [Algebra k L]
  [FiniteDimensional k L] [IsGalois k L]
  [Module k M] [Module L M] [IsScalarTower k L M]
  [SMulCommClass G k M] [ContinuousConstSMul k M] [ContinuousConstSMul L M]
  (U : Subgroup G) [U.Normal] [U.FiniteIndex] [SMulCommClass U L M]

private noncomputable def conjRepresentation : Representation k G (H1 U M) where
  toFun g :=
    { toFun := explicitConj1 U g
      map_add' := map_add (explicitConj1 U g)
      map_smul' := fun a x ↦ explicitConj1_smul_of_semilinear U g a a
        (fun m ↦ smul_comm g a m) x }
  map_one' := LinearMap.ext fun x ↦ DFunLike.congr_fun (explicitConj1_one (M := M) U) x
  map_mul' g h := LinearMap.ext fun x ↦ DFunLike.congr_fun (explicitConj1_mul (M := M) U g h) x

omit [CharZero k] [U.FiniteIndex] in
private theorem conjRepresentation_ker : U ≤ (conjRepresentation (k := k) (M := M) U).ker := by
  intro g hg
  apply MonoidHom.mem_ker.mpr
  apply LinearMap.ext
  intro x
  exact DFunLike.congr_fun (explicitConj1_eq_id_of_mem (M := M) U ⟨g, hg⟩) x

variable (γ : G →* (L ≃ₐ[k] L)) (hγ : Function.Surjective γ) (hker : U = γ.ker)

private noncomputable def quotientConjRepresentation : Representation k (L ≃ₐ[k] L) (H1 U M) :=
  (QuotientGroup.lift U (conjRepresentation (k := k) (M := M) U)
    (conjRepresentation_ker (k := k) (M := M) U)).comp
      (QuotientGroup.liftEquiv U hγ hker).symm.toMonoidHom

omit [CharZero k] [FiniteDimensional k L] [IsGalois k L] [Module L M]
  [IsScalarTower k L M] [ContinuousConstSMul L M] [U.FiniteIndex] [SMulCommClass U L M] in
private theorem quotientConjRepresentation_apply (g : G) (x : H1 U M) :
    quotientConjRepresentation (M := M) U γ hγ hker (γ g) x = explicitConj1 U g x := by
  let e := QuotientGroup.liftEquiv U hγ hker
  have he : e.symm (γ g) = (g : G ⧸ U) := by
    apply e.injective
    rw [MulEquiv.apply_symm_apply]
    exact (QuotientGroup.liftEquiv_mk U hγ hker g).symm
  unfold quotientConjRepresentation
  rw [MonoidHom.comp_apply]
  change (QuotientGroup.lift U (conjRepresentation (k := k) (M := M) U)
    (conjRepresentation_ker (k := k) (M := M) U)) (e.symm (γ g)) x = _
  rw [he, QuotientGroup.lift_mk]
  rfl

private noncomputable def explicitRes1Linear : H1 G M →ₗ[k] H1 U M where
  toFun := explicitRes1 G M U
  map_add' := map_add (explicitRes1 G M U)
  map_smul' := explicitRes1_smul U

end FiniteGaloisDescent

section FiniteGaloisDescentEquivalence

open scoped TensorProduct

variable [IsTopologicalGroup G]
variable {k L : Type*} [Field k] [CharZero k] [Field L] [Algebra k L]
  [FiniteDimensional k L] [IsGalois k L]
  [Module k M] [Module L M] [IsScalarTower k L M]
  [SMulCommClass G k M] [ContinuousConstSMul k M] [ContinuousConstSMul L M]
  (U : Subgroup G) [SMulCommClass U L M]
  (γ : G →* (L ≃ₐ[k] L)) (hγ : Function.Surjective γ) (hker : U = γ.ker)

variable (hU : IsOpen (U : Set G))
  (hsemi : ∀ (g : G) (a : L) (m : M), g • (a • m) = (γ g a) • (g • m))

/-- For a finite Galois quotient, with the coefficient scalars transforming under that quotient,
restriction and scalar extension identify the first cohomology over the subgroup with the scalar
extension of the first cohomology over the whole group. -/
noncomputable def h1FiniteGaloisDescentEquiv : L ⊗[k] H1 G M ≃ₗ[L] H1 U M := by
  letI : U.Normal := hker.symm ▸ (inferInstance : γ.ker.Normal)
  letI : U.FiniteIndex := hker.symm ▸ (inferInstance : γ.ker.FiniteIndex)
  have : IsScalarTower k L (H1 U M) := H1.isScalarTower
  let ρ := quotientConjRepresentation (M := M) U γ hγ hker
  have hρ (g : G) (x : H1 U M) : ρ (γ g) x = explicitConj1 U g x :=
    quotientConjRepresentation_apply U γ hγ hker g x
  have hsem (σ : L ≃ₐ[k] L) (a : L) (x : H1 U M) : ρ σ (a • x) = (σ • a) • ρ σ x := by
    obtain ⟨g, rfl⟩ := hγ σ
    rw [hρ, hρ]
    exact explicitConj1_smul_of_semilinear U g a (γ g a) (hsemi g a) x
  let res := explicitRes1Linear (k := k) (M := M) U
  have hres (x : H1 G M) : res x ∈ ρ.invariants := by
    change ∀ σ, ρ σ (res x) = res x
    intro σ
    obtain ⟨g, rfl⟩ := hγ σ
    rw [hρ]
    exact (mem_H1ConjInvariants_iff G M U).1 (explicitRes1_mem_conjInvariants G M U x) g
  let f := res.codRestrict ρ.invariants hres
  have hb := explicitResConj1_bijective_of_charZero (M := M) k U hU
  have hbij : Function.Bijective f := by
    constructor
    · intro x y heq
      apply hb.injective
      apply Subtype.ext
      rw [coe_explicitResConj1, coe_explicitResConj1]
      exact congrArg (fun z : ρ.invariants ↦ (z : H1 U M)) heq
    · intro y
      have hy : y.val ∈ H1ConjInvariants G M U := by
        apply (mem_H1ConjInvariants_iff G M U).2
        intro g
        have hy' := (Representation.mem_invariants ρ y.val).mp y.property (γ g)
        rwa [hρ] at hy'
      obtain ⟨x, hx⟩ := hb.surjective ⟨y.val, hy⟩
      refine ⟨x, Subtype.ext ?_⟩
      have hx' := congrArg (fun z : H1ConjInvariants G M U ↦ (z : H1 U M)) hx
      rw [coe_explicitResConj1] at hx'
      exact hx'
  let einv := LinearEquiv.ofBijective f hbij
  let et := LinearEquiv.ofBijective (ρ.invariants.subtype.liftBaseChange L)
    (TauCeti.GaloisDescent.liftBaseChange_invariants_bijective_of_isGaloisGroup hsem)
  exact (einv.baseChange k L _ _).trans et

/-- The descent equivalence is induced by scalar multiplication of restricted classes. -/
theorem h1FiniteGaloisDescentEquiv_tmul (a : L) (x : H1 G M) :
    h1FiniteGaloisDescentEquiv U γ hγ hker hU hsemi (a ⊗ₜ x) =
      a • explicitRes1 G M U x := by
  unfold h1FiniteGaloisDescentEquiv
  simp only [LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    LinearEquiv.ofBijective_apply, LinearMap.liftBaseChange_tmul]
  rfl

end FiniteGaloisDescentEquivalence

end TauCeti.ContCohomology
