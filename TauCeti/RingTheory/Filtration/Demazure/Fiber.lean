/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Filtration.Demazure.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Demazure filtrations with first step defined over an algebra

Let `M` be a module over a commutative ring `A` with an ideal `I`, and let `A'` be an `A`-algebra
with an ideal `I'`. A point `x` over `A' ⧸ I'` of the Grassmannian of the reduction of `A' ⊗[A] M`
has a kernel `x.comapMkQ` in `A' ⊗[A] M`. For an `A'`-algebra `B` with `I' B = I B`, the Demazure
filtrations of type `μ` of `B ⊗[A] M` whose first step is the extension of `x` are the Demazure
filtrations of type `μ - 1` of `B ⊗[A'] x.comapMkQ`. For `A' = A` this is
`Ideal.DemazureFiltration.fiberBaseChangeEquiv`.

## Main definitions

* `Ideal.DemazureFiltration.ofFiber`: the filtration of `B ⊗[A] M` attached to a filtration of
  `B ⊗[A'] x.comapMkQ`.

## Main results

* `Ideal.DemazureFiltration.ofFiber_injective`, `Ideal.DemazureFiltration.mem_range_ofFiber_iff`:
  `ofFiber` is injective, with image the filtrations whose first step is the extension of `x`.
* `Ideal.DemazureFiltration.ofFiber_map`: `ofFiber` is natural in `B`.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), §7.
-/

public section

open Finset Function Module TensorProduct
open scoped Module.Grassmannian

namespace Ideal.DemazureFiltration

universe w

variable {A : Type*} [CommRing A] {I : Ideal A} {ι : Type*} [Fintype ι] {μ : ι → ℕ}
  {M : Type*} [AddCommGroup M] [Module A M] {A' : Type*} [CommRing A'] [Algebra A A']
  {I' : Ideal A'}
  (x : G(#{j | 0 < μ j}, (A' ⊗[A] M) ⧸ I' • (⊤ : Submodule A' (A' ⊗[A] M)); A' ⧸ I'))
  {B : Type w} [CommRing B] [Algebra A B] [Algebra A' B] [IsScalarTower A A' B]
  (hB : Injective (I'.subtype.lTensor B))
  (h : I'.map (algebraMap A' B) = I.map (algebraMap A B))

/-- Let `x` be a point over `A' ⧸ I'` of the Grassmannian of the reduction of `A' ⊗[A] M`, and let
`B` be an `A'`-algebra with `I' B = I B`. A Demazure filtration of type `μ - 1` of
`B ⊗[A'] x.comapMkQ` gives one of type `μ` of `B ⊗[A] M`, with the steps shifted by one. -/
noncomputable def ofFiber
    (G : (I'.map (algebraMap A' B)).DemazureFiltration (μ - 1) (B ⊗[A'] x.comapMkQ)) :
    (I.map (algebraMap A B)).DemazureFiltration μ (B ⊗[A] M) :=
  congr h (AlgebraTensorModule.cancelBaseChange A A' B B M) ((fiberBaseChangeEquiv x hB).symm G).val

/-- The steps of `ofFiber x hB h G`, beyond the zeroth, are the images of the steps of `G`. -/
@[simp]
theorem ofFiber_N_succ
    (G : (I'.map (algebraMap A' B)).DemazureFiltration (μ - 1) (B ⊗[A'] x.comapMkQ)) (i : ℕ) :
    (ofFiber x hB h G).N (i + 1) = ((G.N i).map (x.comapMkQ.subtype.baseChange B)).map
      (AlgebraTensorModule.cancelBaseChange A A' B B M).toLinearMap := by
  rw [ofFiber, congr_N, coe_fiberBaseChangeEquiv_symm_N_succ]

/-- `ofFiber` is injective. -/
theorem ofFiber_injective : Injective (ofFiber (μ := μ) x hB h) :=
  (congr h _).injective.comp (Subtype.val_injective.comp (fiberBaseChangeEquiv x hB).symm.injective)

/-- A Demazure filtration `F` of `B ⊗[A] M` comes from `B ⊗[A'] x.comapMkQ` exactly when its first
step `F.N 1` is the `B`-span of the image of `x.comapMkQ`. -/
theorem mem_range_ofFiber_iff {F : (I.map (algebraMap A B)).DemazureFiltration μ (B ⊗[A] M)} :
    F ∈ Set.range (ofFiber x hB h) ↔ F.N 1 = Submodule.span B
      ((IsScalarTower.toAlgHom A A' B).toLinearMap.rTensor M '' x.comapMkQ) := by
  let e := AlgebraTensorModule.cancelBaseChange A A' B B M
  have hspan : (x.comapMkQ.baseChange B).map e.toLinearMap = Submodule.span B
      ((IsScalarTower.toAlgHom A A' B).toLinearMap.rTensor M '' x.comapMkQ) := by
    rw [Submodule.baseChange_eq_span, Submodule.map_span, Submodule.map_coe, ← Set.image_comp]
    exact congrArg _ (Set.image_congr fun z _ ↦
      (AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor 1 z).trans (one_smul B _))
  have key : F ∈ Set.range (ofFiber x hB h) ↔
      ((congr h e).symm F).N 1 = x.comapMkQ.baseChange B := by
    rw [← reductionEquiv_toGrassmannian_eq_iff]
    refine ⟨?_, fun hF ↦ ⟨fiberBaseChangeEquiv x hB ⟨_, hF⟩, ?_⟩⟩
    · rintro ⟨G, rfl⟩
      rw [ofFiber, Equiv.symm_apply_apply]
      exact ((fiberBaseChangeEquiv x hB).symm G).property
    · rw [ofFiber, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rw [key, ← hspan, congr_symm, congr_N]
  exact (Submodule.map_symm_eq_iff e).trans eq_comm

/-- `ofFiber` is compatible with base change along a map `B → C` of `A'`-algebras. -/
theorem ofFiber_map {C : Type w} [CommRing C] [Algebra A C] [Algebra A' C] [IsScalarTower A A' C]
    (hC : Injective (I'.subtype.lTensor C)) (hC' : Injective (I.subtype.lTensor C))
    (h' : I'.map (algebraMap A' C) = I.map (algebraMap A C)) (φ : B →ₐ[A'] C)
    (G : (I'.map (algebraMap A' B)).DemazureFiltration (μ - 1) (B ⊗[A'] x.comapMkQ)) :
    ofFiber x hC h' (map (M := x.comapMkQ) φ hC G) =
      (ofFiber x hB h G).map (φ.restrictScalars A) hC' := by
  refine ext fun i ↦ ?_
  rcases i with _ | i
  · rw [N_zero, N_zero]
  rw [ofFiber_N_succ, map_N, map_N, ofFiber_N_succ, Submodule.map_span, Submodule.map_span,
    Submodule.map_coe, Submodule.map_coe, ← Set.image_comp, ← Set.image_comp, ← Set.image_comp,
    ← Set.image_comp]
  have hcancel (w : B ⊗[A'] (A' ⊗[A] M)) :
      AlgebraTensorModule.cancelBaseChange A A' C C M (φ.toLinearMap.rTensor (A' ⊗[A] M) w) =
        (φ.restrictScalars A).toLinearMap.rTensor M
          (AlgebraTensorModule.cancelBaseChange A A' B B M w) :=
    AlgebraTensorModule.cancelBaseChange_rTensor φ.toLinearMap w
  exact congrArg _ (Set.image_congr fun z _ ↦
    (congrArg _ (LinearMap.rTensor_baseChange φ z x.comapMkQ.subtype).symm).trans (hcancel _))

end Ideal.DemazureFiltration
