/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.FiniteType
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Surjective and bijective maps, tested over a faithfully flat algebra

Let `R → B → S` be maps of commutative rings such that `S` is faithfully flat over `B`, and let
`s : M → P` be an `R`-linear map to a `B`-module. If the image of `s` generates `S ⊗[B] P` over `S`,
then it generates `P` over `B`.

A surjective map `u : M → N` from a finite `R`-module is bijective as soon as there is, over a
faithfully flat algebra `S`, any surjective map `S ⊗ N → S ⊗ M` in the other direction, since a
surjective endomorphism of the finite module `S ⊗ M` is injective.

A linear map `u : N → P` is surjective if its range contains the ranges of all maps in a set `s`
and, over a faithfully flat algebra, some linear combination of the maps in `s` is surjective.

## Main statements

* `LinearMap.surjective_liftBaseChange_of_faithfullyFlat`: generation of `P` over `B` by the image
  of `s` is tested over `S`, as surjectivity of the linear map `B ⊗[R] M → P` that extends `s`.
* `LinearMap.surjective_liftBaseChange_of_faithfullyFlat_rTensor`: the case `P = B ⊗[R] N`, where
  `S ⊗[B] P` is written as `S ⊗[R] N`.
* `LinearMap.bijective_of_surjective_of_surjective_baseChange`: the criterion for bijectivity.
* `LinearMap.surjective_of_mem_span_image_baseChangeHom`: the criterion for surjectivity by linear
  combinations of maps with a smaller range.
-/

public section

open TensorProduct

namespace LinearMap

variable {R B S M N P : Type*} [CommRing R] [CommRing B] [CommRing S] [Algebra R B] [Algebra R S]
  [Algebra B S] [IsScalarTower R B S] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] [Module B P] [IsScalarTower R B P]

/-- Let `S` be faithfully flat over `B`. If the image of `s : M → P` spans `S ⊗[B] P`
over `S`, then it spans `P` over `B`. -/
theorem surjective_liftBaseChange_of_faithfullyFlat [Module.FaithfullyFlat B S]
    (s : M →ₗ[R] P)
    (h : Function.Surjective (LinearMap.liftBaseChange S
      ((TensorProduct.mk B S P 1).restrictScalars R ∘ₗ s))) :
    Function.Surjective (LinearMap.liftBaseChange B s) := by
  rw [← Module.FaithfullyFlat.lTensor_surjective_iff_surjective B S]
  let eM := AlgebraTensorModule.cancelBaseChange R B S S M
  have key (z : S ⊗[B] (B ⊗[R] M)) : (LinearMap.liftBaseChange B s).lTensor S z =
      LinearMap.liftBaseChange S ((TensorProduct.mk B S P 1).restrictScalars R ∘ₗ s) (eM z) := by
    induction z with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul c y =>
      induction y with
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | tmul b m =>
        rw [LinearMap.lTensor_tmul, LinearMap.liftBaseChange_tmul,
          AlgebraTensorModule.cancelBaseChange_tmul, LinearMap.liftBaseChange_tmul,
          LinearMap.comp_apply, LinearMap.restrictScalars_apply, TensorProduct.mk_apply,
          ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  intro y
  obtain ⟨z, hz⟩ := h y
  exact ⟨eM.symm z, by rw [key, eM.apply_symm_apply, hz]⟩

/-- Let `S` be faithfully flat over `B`. If the image of `s : M → B ⊗ N` spans `S ⊗ N`
over `S`, then it spans `B ⊗ N` over `B`. -/
theorem surjective_liftBaseChange_of_faithfullyFlat_rTensor [Module.FaithfullyFlat B S]
    (s : M →ₗ[R] B ⊗[R] N)
    (h : Function.Surjective (LinearMap.liftBaseChange S
      ((IsScalarTower.toAlgHom R B S).toLinearMap.rTensor N ∘ₗ s))) :
    Function.Surjective (LinearMap.liftBaseChange B s) := by
  refine surjective_liftBaseChange_of_faithfullyFlat (S := S) s fun y ↦ ?_
  let e := AlgebraTensorModule.cancelBaseChange R B S S N
  have he : e.toLinearMap ∘ₗ LinearMap.liftBaseChange S
        ((TensorProduct.mk B S (B ⊗[R] N) 1).restrictScalars R ∘ₗ s) =
      LinearMap.liftBaseChange S ((IsScalarTower.toAlgHom R B S).toLinearMap.rTensor N ∘ₗ s) := by
    refine AlgebraTensorModule.ext fun c m ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.liftBaseChange_tmul,
      LinearMap.restrictScalars_apply, TensorProduct.mk_apply, map_smul, e,
      AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor, one_smul]
  obtain ⟨z, hz⟩ := h (e y)
  exact ⟨z, e.injective ((LinearMap.congr_fun he z).trans hz)⟩

/-- Let `S` be a faithfully flat `R`-algebra and `M` a finite `R`-module. A surjective linear map
`u : M → N` is bijective if there is a surjective `S`-linear map `S ⊗ N → S ⊗ M`, for instance if
`M` and `N` become isomorphic over `S` by any isomorphism. -/
theorem bijective_of_surjective_of_surjective_baseChange (S : Type*) [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] [Module.Finite R M] {u : M →ₗ[R] N} (hu : Function.Surjective u)
    (φ : S ⊗[R] N →ₗ[S] S ⊗[R] M) (hφ : Function.Surjective φ) : Function.Bijective u := by
  refine ⟨(Module.FaithfullyFlat.lTensor_injective_iff_injective R S u).1 ?_, hu⟩
  have h : Function.Injective (φ ∘ₗ u.baseChange S) :=
    OrzechProperty.injective_of_surjective_endomorphism _
      (hφ.comp (LinearMap.lTensor_surjective S hu))
  exact .of_comp h

/-- Let `S` be a faithfully flat `R`-algebra and `s` a set of linear maps `M → P` whose ranges lie
in the range of `u : N → P`. If an `S`-linear combination `S ⊗ M → S ⊗ P` of the extensions of
scalars of maps in `s` is surjective, then `u` is surjective. -/
theorem surjective_of_mem_span_image_baseChangeHom {S : Type*} [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] {s : Set (M →ₗ[R] P)} {u : N →ₗ[R] P}
    (hs : ∀ v ∈ s, range v ≤ range u) {φ : S ⊗[R] M →ₗ[S] S ⊗[R] P}
    (hφ : φ ∈ Submodule.span S (baseChangeHom R S M P '' s)) (hφ' : Function.Surjective φ) :
    Function.Surjective u := by
  refine (Module.FaithfullyFlat.lTensor_surjective_iff_surjective R S u).1 fun y ↦ ?_
  obtain ⟨x, rfl⟩ := hφ' y
  suffices h : φ ∈ Submodule.compatibleMaps ⊤ (range (u.baseChange S)) from
    (Submodule.mem_compatibleMaps _ _).1 h Submodule.mem_top
  refine Submodule.span_le.2 ?_ hφ
  rintro _ ⟨v, hv, rfl⟩
  refine (Submodule.mem_compatibleMaps _ _).2 fun x hx ↦ ?_
  clear hx
  rw [Submodule.mem_comap, baseChangeHom_apply]
  induction x with
  | add x y hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | tmul a m =>
    obtain ⟨n, hn⟩ := hs v hv ⟨m, rfl⟩
    exact ⟨a ⊗ₜ n, by rw [baseChange_tmul, baseChange_tmul, hn]⟩

end LinearMap
