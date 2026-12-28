/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars
public import TauCeti.Algebra.Module.LinearMap.CompHom
public import TauCeti.RingTheory.Grassmannian.Basic
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-!
# Grassmannian functors and base change

Let `Q → M` be a base change of modules along a ring map `R → R'`. For an `R'`-algebra `A` the map
`a ⊗ q ↦ a ⊗ ψ q` identifies `A ⊗[R] Q` with `A ⊗[R'] M`, so the Grassmannian functors of `Q` and
of `M` agree on `R'`-algebras (`IsBaseChange.grassmannianFunctorIso`).

A case of this is a surjection `ψ : Q → M`, semilinear over a surjective ring map `σ : R → R'`, with
kernel `ker σ • Q`. It is stated separately (`TauCeti.Grassmannian.restrictScalarsFunctorIso`), since
for semilinear `ψ` neither `R'` as an `R`-algebra nor `M` as an `R`-module enters the statements.

## Main declarations

* `TauCeti.Grassmannian.restrictScalarsTensorMap ψ A`: the map `A ⊗[R] Q → A ⊗[R'] M`.
* `IsBaseChange.grassmannianFunctorIso`: the isomorphism of Grassmannian functors of a base change.
* `IsBaseChange.mem_grassmannianFunctorIso_hom_iff`,
  `IsBaseChange.mem_grassmannianFunctorIso_inv_iff`: its description by kernels.
* `TauCeti.Grassmannian.restrictScalarsFunctorIso`: the isomorphism for a semilinear surjection.
* `TauCeti.Grassmannian.mem_restrictScalarsFunctorIso_hom_iff`,
  `TauCeti.Grassmannian.mem_restrictScalarsFunctorIso_inv_iff`: its description by kernels.
-/

public section

open CategoryTheory TensorProduct Module Module.Grassmannian

universe w u v

namespace TauCeti.Grassmannian

variable {R R' : Type u} [CommRing R] [CommRing R'] {σ : R →+* R'} {Q M : Type v} [AddCommGroup Q]
  [Module R Q] [AddCommGroup M] [Module R' M] {ψ : Q →ₛₗ[σ] M}

variable (ψ) in
/-- For an `R'`-algebra `A` and a map `ψ : Q → M` semilinear over `σ : R → R'`, the map
`A ⊗[R] Q → A ⊗[R'] M` sending `a ⊗ q` to `a ⊗ ψ q`. -/
noncomputable def restrictScalarsTensorMap (A : CommAlgCat.{w} R') :
    (CommAlgCat.restrictScalars σ).obj A ⊗[R] Q →ₛₗ[σ] A ⊗[R'] M :=
  -- By definition `(CommAlgCat.restrictScalars σ).obj A` is `A`, with `R` acting through `σ`.
  TensorProduct.map
    { toFun a := a
      map_add' _ _ := rfl
      map_smul' _ _ := rfl } ψ

/-- The map `restrictScalarsTensorMap ψ A` sends `a ⊗ q` to `a ⊗ ψ q`. -/
@[simp]
theorem restrictScalarsTensorMap_tmul (A : CommAlgCat.{w} R') (a : A) (q : Q) :
    restrictScalarsTensorMap ψ A (a ⊗ₜ[R] q) = a ⊗ₜ[R'] ψ q :=
  (rfl)

/-! ### The Grassmannian functor of a base change -/

section IsBaseChange

variable [Algebra R R'] [Module R M] [IsScalarTower R R' M] {f : Q →ₗ[R] M}

/-- **The Grassmannian functor of a base change.** If `f : Q → M` is a base change along `R → R'`,
then the Grassmannian functors of `Q` and of `M` agree on `R'`-algebras. On points over `A` this is
the bijection `IsBaseChange.grassmannianEquiv`. -/
noncomputable def _root_.IsBaseChange.grassmannianFunctorIso (hf : IsBaseChange R' f) (k : ℕ) :
    CommAlgCat.restrictScalars.{w} (algebraMap R R') ⋙ functor (R := R) (M := Q) k ≅
      functor (R := R') (M := M) k :=
  NatIso.ofComponents (fun A ↦
    letI : Algebra R A := Algebra.compHom A (algebraMap R R')
    haveI : IsScalarTower R R' A := .of_algebraMap_eq' rfl
    (hf.grassmannianEquiv A).symm.toIso) fun {A B} φ ↦ by
      let : Algebra R A := Algebra.compHom A (algebraMap R R')
      let : Algebra R B := Algebra.compHom B (algebraMap R R')
      have : IsScalarTower R R' A := .of_algebraMap_eq' rfl
      have : IsScalarTower R R' B := .of_algebraMap_eq' rfl
      apply ConcreteCategory.hom_ext
      intro N
      -- By definition both functors send `φ` to `Module.Grassmannian.map φ.hom`.
      refine (Equiv.symm_apply_eq _).mpr (.trans ?_ (hf.grassmannianEquiv_map φ.hom _).symm)
      exact congrArg _ ((hf.grassmannianEquiv A).apply_symm_apply N).symm

/-- The isomorphism `IsBaseChange.grassmannianFunctorIso` in terms of kernels: the kernel in
`A ⊗[R] Q` of a point is the preimage of the kernel in `A ⊗[R'] M` of the corresponding point. -/
theorem _root_.IsBaseChange.mem_grassmannianFunctorIso_hom_iff (hf : IsBaseChange R' f)
    {k : ℕ} {A : CommAlgCat.{w} R'}
    {g : (CommAlgCat.restrictScalars.{w} (algebraMap R R') ⋙ functor (R := R) (M := Q) k).obj A}
    {z : (CommAlgCat.restrictScalars (algebraMap R R')).obj A ⊗[R] Q} :
    restrictScalarsTensorMap
        (f.toSemilinearMapOfCompHom fun a m ↦ (algebraMap_smul R' a m).symm) A z ∈
        ((hf.grassmannianFunctorIso k).hom.app A g).toSubmodule ↔ z ∈ g.toSubmodule := by
  let : Algebra R A := Algebra.compHom A (algebraMap R R')
  have : IsScalarTower R R' A := .of_algebraMap_eq' rfl
  -- By definition `(CommAlgCat.restrictScalars _).obj A` is `A` with the action of `R` above.
  have hz : hf.cancelBaseChange A A (restrictScalarsTensorMap
      (f.toSemilinearMapOfCompHom fun a m ↦ (algebraMap_smul R' a m).symm) A z) = z := by
    induction z using TensorProduct.inductionOn with
    | tmul a q =>
      rw [restrictScalarsTensorMap_tmul, LinearMap.coe_toSemilinearMapOfCompHom]
      exact hf.cancelBaseChange_tmul A (P := A) a q
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  obtain ⟨N, rfl⟩ := (hf.grassmannianEquiv A).surjective g
  -- By definition the isomorphism on points over `A` is the inverse of `hf.grassmannianEquiv A`.
  have hN : (hf.grassmannianFunctorIso k).hom.app A (hf.grassmannianEquiv A N) = N :=
    (hf.grassmannianEquiv A).symm_apply_apply N
  rw [hN, hf.toSubmodule_grassmannianEquiv]
  nth_rw 2 [← hz]
  exact (hf.cancelBaseChange A A).injective.mem_set_image.symm

/-- The inverse of `IsBaseChange.grassmannianFunctorIso` in terms of kernels: a point of the
Grassmannian of `M` goes to the preimage of its kernel under `A ⊗[R] Q → A ⊗[R'] M`. -/
theorem _root_.IsBaseChange.mem_grassmannianFunctorIso_inv_iff (hf : IsBaseChange R' f)
    {k : ℕ} {A : CommAlgCat.{w} R'} {g : (functor (R := R') (M := M) k).obj A}
    {z : (CommAlgCat.restrictScalars (algebraMap R R')).obj A ⊗[R] Q} :
    z ∈ ((hf.grassmannianFunctorIso k).inv.app A g).toSubmodule ↔
      restrictScalarsTensorMap
        (f.toSemilinearMapOfCompHom fun a m ↦ (algebraMap_smul R' a m).symm) A z ∈
          g.toSubmodule := by
  rw [← hf.mem_grassmannianFunctorIso_hom_iff, Iso.inv_hom_id_app_apply]

end IsBaseChange

/-! ### Semilinear surjections -/

variable (hσ : Function.Surjective σ) (hψ : Function.Surjective ψ)
  (hker : LinearMap.ker ψ = RingHom.ker σ • ⊤)

/-- **The Grassmannian functor of a base change along a surjection.** If `ψ : Q → M` is a
surjection, semilinear over a surjection `σ : R → R'`, with kernel `ker σ • Q`, then the
Grassmannian functors of `Q` and of `M` agree on `R'`-algebras. -/
noncomputable def restrictScalarsFunctorIso (k : ℕ) :
    CommAlgCat.restrictScalars.{w} σ ⋙ functor (R := R) (M := Q) k ≅ functor (R := R') (M := M) k :=
  letI : Algebra R R' := σ.toAlgebra
  letI : Module R M := Module.compHom M σ
  haveI : IsScalarTower R R' M := .of_compHom R R' M
  (LinearMap.isBaseChange_toLinearMapOfCompHom (f := ψ) hσ hψ hker.le).grassmannianFunctorIso k

/-- The inverse of `restrictScalarsFunctorIso` in terms of kernels: a point of the Grassmannian of
`M` goes to the preimage of its kernel under `A ⊗[R] Q → A ⊗[R'] M`. -/
theorem mem_restrictScalarsFunctorIso_inv_iff {k : ℕ} {A : CommAlgCat.{w} R'}
    {g : (functor (R := R') (M := M) k).obj A}
    {z : (CommAlgCat.restrictScalars σ).obj A ⊗[R] Q} :
    z ∈ ((restrictScalarsFunctorIso hσ hψ hker k).inv.app A g).toSubmodule ↔
      restrictScalarsTensorMap ψ A z ∈ g.toSubmodule := by
  -- The instances are those in the definition of `restrictScalarsFunctorIso`.
  let : Algebra R R' := σ.toAlgebra
  let : Module R M := Module.compHom M σ
  have : IsScalarTower R R' M := .of_compHom R R' M
  have h := IsBaseChange.mem_grassmannianFunctorIso_inv_iff (g := g) (z := z)
    (LinearMap.isBaseChange_toLinearMapOfCompHom (f := ψ) hσ hψ hker.le)
  rwa [LinearMap.toSemilinearMapOfCompHom_toLinearMapOfCompHom] at h

/-- The isomorphism `restrictScalarsFunctorIso` in terms of kernels: the kernel in `A ⊗[R] Q` of a
point is the preimage of the kernel in `A ⊗[R'] M` of the corresponding point. -/
theorem mem_restrictScalarsFunctorIso_hom_iff {k : ℕ} {A : CommAlgCat.{w} R'}
    {g : (CommAlgCat.restrictScalars.{w} σ ⋙ functor (R := R) (M := Q) k).obj A}
    {z : (CommAlgCat.restrictScalars σ).obj A ⊗[R] Q} :
    restrictScalarsTensorMap ψ A z ∈
        ((restrictScalarsFunctorIso hσ hψ hker k).hom.app A g).toSubmodule ↔
      z ∈ g.toSubmodule := by
  rw [← mem_restrictScalarsFunctorIso_inv_iff hσ hψ hker, Iso.hom_inv_id_app_apply]

end TauCeti.Grassmannian
