/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.BaseChange
public import TauCeti.RingTheory.Derivation.DifferentialOperator.PrincipalParts
public import TauCeti.RingTheory.Derivation.DifferentialOperator.Localization

/-!
# Localization of modules of principal parts

The extension and uniqueness of finite-order differential operators on localized modules imply
that principal parts commute with localization. For a localization `B` of `A` at `S` and a module
localization `fM : M →ₗ[A] M_S`, the map `PrincipalParts.mapAlgebra R B fM m` exhibits
`PrincipalParts R B M_S m` as the localization of `PrincipalParts R A M m`.

The construction of `PrincipalParts.tensorLocalizationEquiv` and its inverse is adapted from
Tau Ceti PR #43231 by mo271, revision e185939, using the extension API on localized modules.

## References

* A. Grothendieck, *Éléments de géométrie algébrique IV*, Quatrième partie, §§16.7–16.8.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti
namespace PrincipalParts

section Localization

private def jetIntoTensor (R B : Type*) {A M : Type*} [CommSemiring R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] (m : ℕ) :
    differentialOperators R A M (B ⊗[A] PrincipalParts R A M m) m :=
  ⟨(TensorProduct.mk A B (PrincipalParts R A M m) 1).restrictScalars R ∘ₗ
      jet R A M m,
    by
      simpa using comp_mem_differentialOperators
        (LinearMap.restrictScalars_mem_differentialOperators_zero
          (TensorProduct.mk A B (PrincipalParts R A M m) 1)) (jet_mem_differentialOperators m)⟩

/-- Modules of principal parts commute with localization: for a localization `B` of `A` at `S` and
`fM : M →ₗ[A] M_S` a localization of `M` at `S`, `B ⊗[A] PrincipalParts R A M m` is canonically
`B`-linearly isomorphic to `PrincipalParts R B M_S m`. -/
def tensorLocalizationEquiv (R : Type*) {A M M_S : Type*}
    [CommSemiring R] [CommRing A] [Algebra R A]
    (S : Submonoid A) (B : Type*) [CommRing B] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
    [IsLocalization S B]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommGroup M_S] [Module R M_S] [Module A M_S] [Module B M_S]
    [IsScalarTower A B M_S] [IsScalarTower R B M_S]
    (fM : M →ₗ[A] M_S) [IsLocalizedModule S fM] (m : ℕ) :
    B ⊗[A] PrincipalParts R A M m ≃ₗ[B] PrincipalParts R B M_S m :=
  LinearEquiv.ofLinearMap
    ((mapAlgebra R B fM m).liftBaseChange B)
    (lift (differentialOperators.extendOfIsLocalization S B fM (jetIntoTensor R B m)))
    (hom_ext fun y ↦ by
      let lhs : M_S →ₗ[R] PrincipalParts R B M_S m :=
        (((mapAlgebra R B fM m).liftBaseChange B).restrictScalars R) ∘ₗ
          ((lift (differentialOperators.extendOfIsLocalization S B fM
            (jetIntoTensor R B m))).restrictScalars R) ∘ₗ jet R B M_S m
      have hinner := comp_mem_differentialOperators
        ((lift (differentialOperators.extendOfIsLocalization S B fM
          (jetIntoTensor R B m))).restrictScalars_mem_differentialOperators_zero (R := R))
        (jet_mem_differentialOperators (R := R) (A := B) (M := M_S) m)
      have hlhs : lhs ∈ differentialOperators R B M_S (PrincipalParts R B M_S m) m := by
        simpa [lhs] using comp_mem_differentialOperators
          (((mapAlgebra R B fM m).liftBaseChange B).restrictScalars_mem_differentialOperators_zero
            (R := R)) hinner
      have heq : lhs = jet R B M_S m := by
        refine differentialOperators.eq_of_isLocalizedModule S fM hlhs
          (jet_mem_differentialOperators m) fun x ↦ ?_
        simp [lhs, jetIntoTensor]
      exact congr($heq y))
    (TensorProduct.AlgebraTensorModule.ext fun b z ↦ by
      rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, map_smul]
      congr 1
      let inv := lift (differentialOperators.extendOfIsLocalization S B fM (jetIntoTensor R B m))
      let lhs : PrincipalParts R A M m →ₗ[A] B ⊗[A] PrincipalParts R A M m :=
        inv.restrictScalars A ∘ₗ mapAlgebra R B fM m
      have heq : lhs = TensorProduct.mk A B (PrincipalParts R A M m) 1 :=
        hom_ext fun x ↦ by simp [lhs, inv, jetIntoTensor]
      simpa [lhs, inv] using congr($heq z))

section

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
  (S : Submonoid A) (B : Type*) [CommRing B] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
  [IsLocalization S B]
  {M M_S : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommGroup M_S] [Module R M_S] [Module A M_S] [Module B M_S]
  [IsScalarTower A B M_S] [IsScalarTower R B M_S]
  (fM : M →ₗ[A] M_S) [IsLocalizedModule S fM]

@[simp]
theorem tensorLocalizationEquiv_tmul (m : ℕ) (b : B) (z : PrincipalParts R A M m) :
    tensorLocalizationEquiv R S B fM m (b ⊗ₜ[A] z) = b • mapAlgebra R B fM m z := by
  simp [tensorLocalizationEquiv]

theorem tensorLocalizationEquiv_tmul_jet (m : ℕ) (b : B) (x : M) :
    tensorLocalizationEquiv R S B fM m (b ⊗ₜ[A] jet R A M m x) =
      b • jet R B M_S m (fM x) := by
  simp

@[simp]
theorem tensorLocalizationEquiv_symm_jet (m : ℕ) (x : M) :
    (tensorLocalizationEquiv R S B fM m).symm (jet R B M_S m (fM x)) =
      (1 : B) ⊗ₜ[A] jet R A M m x := by
  apply (tensorLocalizationEquiv R S B fM m).injective
  simp

include S in
variable (R) in
/-- `PrincipalParts R B M_S m` is the base change of `PrincipalParts R A M m` along a localization
`A → B`. -/
theorem isBaseChange_mapAlgebra (m : ℕ) :
    IsBaseChange B (mapAlgebra R B fM m) :=
  IsBaseChange.of_equiv (tensorLocalizationEquiv R S B fM m) fun z ↦ by simp

variable (R) in
/-- `PrincipalParts R B M_S m` is the localization of `PrincipalParts R A M m` at `S`. -/
theorem isLocalizedModule_mapAlgebra (m : ℕ) :
    IsLocalizedModule S (mapAlgebra R B fM m) :=
  (isLocalizedModule_iff_isBaseChange S B _).2 (isBaseChange_mapAlgebra R S B fM m)

end

end Localization

end PrincipalParts

end TauCeti
