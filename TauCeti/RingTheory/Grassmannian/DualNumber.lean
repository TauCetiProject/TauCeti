/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.DualNumber.Map
public import TauCeti.RingTheory.Grassmannian.SquareZero

/-!
# Points of the Grassmannian over the dual numbers

Let `N` be a point of `G(k, A ⊗[R] M; A)`, for a commutative `R`-algebra `A` and any `R`-module `M`.
The points of the Grassmannian over `A[ε]` which reduce to `N` modulo `ε` are the `A`-linear maps
`N → (A ⊗[R] M) ⧸ N`. The map `φ` corresponds to the submodule of all `v + ε v'` with `v ∈ N` and
`φ v = [v']`. This is `TauCeti.RingTheory.Grassmannian.SquareZero` with `I = A`.

The `A`-module structure on these points and its agreement with the one on linear maps are in
`TauCeti.AlgebraicGeometry.FunctorOfPoints.Infinitesimal.Tangent.Grassmannian`.

## Main definitions

* `Module.Grassmannian.dualNumberLift`: the deformation of `N` along `φ`.
* `Module.Grassmannian.dualNumberLiftEquiv`: linear maps `N → (A ⊗[R] M) ⧸ N` are the points over
  `A[ε]` reducing to `N`.

## Main results

* `Module.Grassmannian.inl_add_inr_mem_dualNumberLift`: membership in the deformation along `φ`.
* `Module.Grassmannian.map_dualNumberMap_dualNumberLift`: compatibility with a map `A → B`.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I* (1971), 9.7.
-/

public section

universe u v w

open TensorProduct TrivSqZeroExt

namespace Module.Grassmannian

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] {k : ℕ}
  {A : Type w} [CommRing A] [Algebra R A]

variable (N : G(k, A ⊗[R] M; A))

/-- The deformation of `N` over `A[ε]` along an `A`-linear map `φ : N → (A ⊗[R] M) ⧸ N`. It consists
of the `v + ε v'` with `v ∈ N` and `φ v = [v']`; see `inl_add_inr_mem_dualNumberLift`. -/
noncomputable def dualNumberLift (φ : N.toSubmodule →ₗ[A] (A ⊗[R] M) ⧸ N.toSubmodule) :
    G(k, DualNumber A ⊗[R] M; DualNumber A) :=
  N.squareZeroLift ((TensorProduct.lid A _).symm.toLinearMap ∘ₗ φ)

variable {N}

/-- The deformation over `A[ε]` in terms of the one over `A ⊕ I` for `I = A`. -/
theorem dualNumberLift_eq_squareZeroLift
    (φ : N.toSubmodule →ₗ[A] (A ⊗[R] M) ⧸ N.toSubmodule) : N.dualNumberLift φ =
      N.squareZeroLift ((TensorProduct.lid A _).symm.toLinearMap ∘ₗ φ) :=
  (rfl)

/-- An element of `A[ε] ⊗[R] M` lies in the deformation of `N` along `φ` if and only if its constant
part lies in `N` and is sent by `φ` to the class of its `ε`-coefficient. -/
@[simp]
theorem mem_dualNumberLift {φ : N.toSubmodule →ₗ[A] (A ⊗[R] M) ⧸ N.toSubmodule}
    {w : DualNumber A ⊗[R] M} :
    w ∈ (N.dualNumberLift φ).toSubmodule ↔
      ∃ h : (fstHom R A A).toLinearMap.rTensor M w ∈ N.toSubmodule,
        φ ⟨_, h⟩ = N.toSubmodule.mkQ (((sndHom A A).restrictScalars R).rTensor M w) := by
  rw [dualNumberLift_eq_squareZeroLift, mem_squareZeroLift]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_eq,
    lid_coeffMkQ]

/-- An element `v + ε v'` of `A[ε] ⊗[R] M` lies in the deformation of `N` along `φ` if and only if
`v` lies in `N` and `φ v` is the class of `v'`. -/
theorem inl_add_inr_mem_dualNumberLift {φ : N.toSubmodule →ₗ[A] (A ⊗[R] M) ⧸ N.toSubmodule}
    {v v' : A ⊗[R] M} :
    (inlAlgHom R A A).toLinearMap.rTensor M v + ((inrHom A A).restrictScalars R).rTensor M v' ∈
        (N.dualNumberLift φ).toSubmodule ↔
      ∃ h : v ∈ N.toSubmodule, φ ⟨v, h⟩ = N.toSubmodule.mkQ v' := by
  rw [dualNumberLift_eq_squareZeroLift, inl_add_inr_mem_squareZeroLift]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_eq,
    lid_coeffMkQ]

/-- The deformation of `N` along `φ` reduces to `N`. -/
@[simp]
theorem map_fstHom_dualNumberLift (φ : N.toSubmodule →ₗ[A] (A ⊗[R] M) ⧸ N.toSubmodule) :
    map (fstHom R A A) (N.dualNumberLift φ) = N :=
  map_fstHom_squareZeroLift _

variable (N) in
/-- The points of the Grassmannian over `A[ε]` which reduce to `N` are the `A`-linear maps
`N → (A ⊗[R] M) ⧸ N`. -/
noncomputable def dualNumberLiftEquiv :
    (N.toSubmodule →ₗ[A] (A ⊗[R] M) ⧸ N.toSubmodule) ≃
      {N' : G(k, DualNumber A ⊗[R] M; DualNumber A) // map (fstHom R A A) N' = N} :=
  (LinearEquiv.congrRight (TensorProduct.lid A _).symm).toEquiv.trans (N.squareZeroLiftEquiv A)

/-- The point corresponding to `φ` is the deformation of `N` along `φ`. -/
@[simp]
theorem coe_dualNumberLiftEquiv_apply (φ : N.toSubmodule →ₗ[A] (A ⊗[R] M) ⧸ N.toSubmodule) :
    (N.dualNumberLiftEquiv φ).val = N.dualNumberLift φ :=
  coe_squareZeroLiftEquiv_apply _

/-- A point reducing to `N` is the deformation of `N` along its linear map. -/
@[simp]
theorem dualNumberLift_dualNumberLiftEquiv_symm
    (N' : {N' : G(k, DualNumber A ⊗[R] M; DualNumber A) // map (fstHom R A A) N' = N}) :
    N.dualNumberLift (N.dualNumberLiftEquiv.symm N') = N'.val := by
  rw [← coe_dualNumberLiftEquiv_apply, Equiv.apply_symm_apply]

/-- The deformation of `N` along `φ` determines `φ`. -/
theorem dualNumberLift_injective : Function.Injective N.dualNumberLift := fun φ ψ h ↦
  N.dualNumberLiftEquiv.injective <| Subtype.ext <| by
    rwa [coe_dualNumberLiftEquiv_apply, coe_dualNumberLiftEquiv_apply]

/-- Two linear maps give the same deformation of `N` if and only if they are equal. -/
@[simp]
theorem dualNumberLift_inj {φ ψ : N.toSubmodule →ₗ[A] (A ⊗[R] M) ⧸ N.toSubmodule} :
    N.dualNumberLift φ = N.dualNumberLift ψ ↔ φ = ψ :=
  dualNumberLift_injective.eq_iff

/-- Every point over `A[ε]` reducing to `N` is `N.dualNumberLift φ` for some `φ`. -/
theorem exists_dualNumberLift_eq (N' : G(k, DualNumber A ⊗[R] M; DualNumber A))
    (h : map (fstHom R A A) N' = N) : ∃ φ, N.dualNumberLift φ = N' :=
  ⟨_, dualNumberLift_dualNumberLiftEquiv_symm ⟨N', h⟩⟩

/-- The deformation of `N` along `0` is the constant one. -/
@[simp]
theorem dualNumberLift_zero : N.dualNumberLift 0 = map (inlAlgHom R A A) N := by
  rw [dualNumberLift_eq_squareZeroLift, LinearMap.comp_zero, squareZeroLift_zero]

variable {B : Type w} [CommRing B] [Algebra R B]

/-- If `φ` and `ψ` are compatible with `f : A → B`, then `f` carries the deformation of `N` along
`φ` to the deformation of `N'` along `ψ`. -/
theorem map_dualNumberMap_dualNumberLift {N' : G(k, B ⊗[R] M; B)} (f : A →ₐ[R] B)
    {φ : N.toSubmodule →ₗ[A] (A ⊗[R] M) ⧸ N.toSubmodule}
    {ψ : N'.toSubmodule →ₗ[B] (B ⊗[R] M) ⧸ N'.toSubmodule}
    (h : ∀ (n : N.toSubmodule) (v : A ⊗[R] M), φ n = N.toSubmodule.mkQ v →
      ∃ hn : f.toLinearMap.rTensor M n ∈ N'.toSubmodule,
        ψ ⟨_, hn⟩ = N'.toSubmodule.mkQ (f.toLinearMap.rTensor M v)) :
    map f.dualNumberMap (N.dualNumberLift φ) = N'.dualNumberLift ψ := by
  refine map_squareZeroLift_eq f f.toLinearMap _ (by simp) (fun a ↦ by ext <;> simp) fun n v hv ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_eq,
    lid_coeffMkQ] at hv ⊢
  exact h n v hv

end Module.Grassmannian
