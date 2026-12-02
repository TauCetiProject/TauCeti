/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.RepresentationTheory.PeriodRing.Admissible
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Functoriality of period invariants and admissibility under change of period ring

For a `G`-equivariant `F`-algebra homomorphism `φ : B →ₐ[F] B'` (`g • φ b = φ (g • b)`) and an
`F`-representation `ρ` of a monoid `G` on `V`, `φ ⊗ id` intertwines the diagonal actions and maps
`D_B(ρ)` into `D_{B'}(ρ)`. Hence surjectivity and (for regular `B'`) bijectivity of Fontaine's
comparison map transfer along `φ`; in particular, period rings with `G`-equivariant maps in both
directions (`B_cris ↪ B_max`, `φ : B_max → B_cris`) share the same admissible representations.
For compatible scalar rings `E → E' → B'` and `E → B`, `E' ⊗[E] D_B(ρ) →ₗ[E'] D_{B'}(ρ)` is
injective for faithfully flat `B'` over `E'` when `ρ.periodComparison B E` is bijective, and
surjective for regular `B'` when it is surjective.

## References
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Chapter 5.
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicHodge/Crystalline/Basic.lean` (`periodTensorMap`, `tensorAction_periodTensorMap`,
  `fixedPeriods.periodTensorMap_mem`).
-/
public section
open TensorProduct
open scoped TensorProduct
namespace Representation
variable {F G B B' V : Type*} [Field F] [CommRing B] [Algebra F B] [CommRing B'] [Algebra F B']
  [AddCommGroup V] [Module F V] [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]
  [MulSemiringAction G B'] [SMulCommClass G F B']
  (ρ : Representation F G V) (φ : B →ₐ[F] B') (hφ : ∀ (g : G) (b : B), g • φ b = φ (g • b))
include hφ
/-- `φ ⊗ id : B ⊗[F] V → B' ⊗[F] V` intertwines the diagonal `G`-actions. -/
theorem periodAction_rTensor (g : G) (x : B ⊗[F] V) :
    ρ.periodAction B' g (φ.toLinearMap.rTensor V x) =
      φ.toLinearMap.rTensor V (ρ.periodAction B g x) :=
  TensorProduct.inductionOn x (fun _ _ ↦ by simp [hφ]) fun _ _ hx hy ↦ by simp [hx, hy]
section Invariants
variable (E E' : Type*) [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]
  [CommSemiring E'] [Algebra E' B'] [SMulCommClass F E' B'] [SMulCommClass G E' B']
/-- `φ ⊗ id` sends `B`-invariant periods to `B'`-invariant periods. -/
theorem rTensor_mem_periodInvariants {x : B ⊗[F] V} (hx : x ∈ ρ.periodInvariants B E) :
    φ.toLinearMap.rTensor V x ∈ ρ.periodInvariants B' E' :=
  ρ.mem_periodInvariants_iff.mpr fun g ↦ by
    rw [periodAction_rTensor ρ φ hφ, ρ.mem_periodInvariants_iff.mp hx g]

/-- Surjectivity of Fontaine's comparison map transfers along `φ : B →ₐ[F] B'`. -/
theorem periodComparison_surjective_of_algHom
    (hsurj : Function.Surjective (ρ.periodComparison B E)) :
    Function.Surjective (ρ.periodComparison B' E') := by
  have hmem (z : B ⊗[E] ρ.periodInvariants B E) : φ.toLinearMap.rTensor V
      (ρ.periodComparison B E z) ∈ LinearMap.range (ρ.periodComparison B' E') :=
    TensorProduct.inductionOn z (fun b x ↦ ⟨φ b ⊗ₜ ⟨φ.toLinearMap.rTensor V x.val,
      rTensor_mem_periodInvariants ρ φ hφ E E' x.prop⟩, by
        simp only [periodComparison_tmul]
        exact TensorProduct.inductionOn x.val (fun _ _ ↦ by simp [smul_tmul'])
          fun _ _ hx hy ↦ by simp [smul_add, hx, hy]⟩)
      fun _ _ hz₁ hz₂ ↦ by simpa only [map_add] using Submodule.add_mem _ hz₁ hz₂
  refine LinearMap.range_eq_top.mp (Submodule.eq_top_iff'.mpr fun y ↦
    TensorProduct.inductionOn y (fun b' v ↦ ?_) fun _ _ hy₁ hy₂ ↦ Submodule.add_mem _ hy₁ hy₂)
  obtain ⟨z, hz⟩ := hsurj (1 ⊗ₜ v)
  have hv : (1 : B') ⊗ₜ[F] v ∈ LinearMap.range (ρ.periodComparison B' E') := by
    simpa only [hz, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] using hmem z
  simpa only [smul_tmul', smul_eq_mul, mul_one] using Submodule.smul_mem _ b' hv

/-- For regular `B'`, `φ : B →ₐ[F] B'` transfers surjectivity of comparison to bijectivity. -/
theorem periodComparison_bijective_of_algHom {E' : Type*} [Field E'] [Algebra E' B']
    [SMulCommClass F E' B'] [SMulCommClass G E' B'] (h' : TauCeti.IsRegularPeriodRing F E' G B')
    (hsurj : Function.Surjective (ρ.periodComparison B E)) :
    Function.Bijective (ρ.periodComparison B' E') :=
  ⟨ρ.periodComparison_injective h', periodComparison_surjective_of_algHom ρ φ hφ E E' hsurj⟩
end Invariants
section BaseChange
variable (E E' : Type*) [CommSemiring E] [CommSemiring E'] [Algebra E E'] [Algebra E B]
  [Algebra E' B'] [Algebra E B'] [IsScalarTower E E' B'] [SMulCommClass F E B]
  [SMulCommClass G E B] [SMulCommClass F E' B'] [SMulCommClass G E' B'] [SMulCommClass F E B']
/-- The canonical `E'`-linear base-change map `E' ⊗[E] D_B(ρ) →ₗ[E'] D_{B'}(ρ)`. -/
def periodInvariantsMapBaseChange (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B' e) :
    E' ⊗[E] ρ.periodInvariants B E →ₗ[E'] ρ.periodInvariants B' E' :=
  LinearMap.liftBaseChange E'
    { toFun := fun x ↦ ⟨φ.toLinearMap.rTensor V x.val,
        rTensor_mem_periodInvariants ρ φ hφ E E' x.prop⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun e x ↦ Subtype.ext <| by
        simp only [Submodule.coe_smul_of_tower, RingHom.id_apply]
        exact TensorProduct.inductionOn x.val (fun b v ↦ by
          simp only [← algebraMap_smul B e, ← algebraMap_smul B' e, smul_tmul', smul_eq_mul,
            LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_mul, hφE])
          fun _ _ hy hz ↦ by simp [smul_add, hy, hz] }

variable {E E'} in
/-- Action of `periodInvariantsMapBaseChange` on pure tensors. -/
@[simp]
theorem periodInvariantsMapBaseChange_tmul (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B' e)
    (e' : E') (x : ρ.periodInvariants B E) :
    periodInvariantsMapBaseChange ρ φ hφ E E' hφE (e' ⊗ₜ x) =
      e' • ⟨φ.toLinearMap.rTensor V x.val, rTensor_mem_periodInvariants ρ φ hφ E E' x.prop⟩ :=
  LinearMap.liftBaseChange_tmul _ _ _ _
end BaseChange
section BaseChangeRegular
variable {E E' : Type*} [CommSemiring E] [Algebra E B] [Algebra E B'] [SMulCommClass F E B]
  [SMulCommClass G E B] [SMulCommClass F E B']
/-- Injectivity of `E' ⊗[E] D_B(ρ) →ₗ[E'] D_{B'}(ρ)` for faithfully flat `B'` over `E'` and
bijective `ρ.periodComparison B E`. -/
theorem periodInvariantsMapBaseChange_injective [CommRing E'] [Algebra E E'] [Algebra E' B']
    [IsScalarTower E E' B'] [SMulCommClass F E' B'] [SMulCommClass G E' B']
    [Module.FaithfullyFlat E' B'] (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B' e)
    (hbij : Function.Bijective (ρ.periodComparison B E)) :
    Function.Injective (periodInvariantsMapBaseChange ρ φ hφ E E' hφE) := by
  let : Algebra B B' := φ.toAlgebra
  have : IsScalarTower F B B' := .of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  have : IsScalarTower E B B' := .of_algebraMap_eq fun e ↦ (hφE e).symm
  refine (Module.FaithfullyFlat.lTensor_injective_iff_injective E' B'
    (N := E' ⊗[E] ρ.periodInvariants B E) (N' := ρ.periodInvariants B' E') _).mp
    (Function.Injective.of_comp (f := ρ.periodComparison B' E') ?_)
  let e : B' ⊗[E'] (E' ⊗[E] ρ.periodInvariants B E) ≃ₗ[B'] B' ⊗[F] V :=
    (AlgebraTensorModule.cancelBaseChange E E' B' B' _).trans <|
      (AlgebraTensorModule.cancelBaseChange E B B' B' _).symm.trans <|
        ((LinearEquiv.ofBijective _ hbij).baseChange B B' _ _).trans
          (AlgebraTensorModule.cancelBaseChange F B B' B' V)
  have hcomp : ((ρ.periodComparison B' E').comp ((periodInvariantsMapBaseChange ρ φ hφ E E'
      hφE).baseChange B')).restrictScalars E' = e.toLinearMap.restrictScalars E' := by
    refine TensorProduct.ext' fun b' w ↦ TensorProduct.inductionOn w (fun e' x ↦ ?_)
      fun _ _ hw₁ hw₂ ↦ by rw [tmul_add, map_add, map_add, hw₁, hw₂]
    simp only [LinearMap.restrictScalars_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul,
      periodInvariantsMapBaseChange_tmul, periodComparison_tmul, SetLike.val_smul, e,
      LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
      AlgebraTensorModule.cancelBaseChange_tmul, AlgebraTensorModule.cancelBaseChange_symm_tmul,
      LinearEquiv.ofBijective_apply, one_smul]
    refine TensorProduct.inductionOn x.val (fun b v ↦ ?_) fun _ _ hy₁ hy₂ ↦ by
      simp [tmul_add, smul_add, hy₁, hy₂]
    rw [AlgebraTensorModule.cancelBaseChange_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      ← algebraMap_smul B' e', smul_smul, smul_tmul']
    congr 1; simp only [smul_eq_mul, Algebra.smul_def]
    exact mul_comm (b' * algebraMap E' B' e') (φ b) ▸ congrArg (φ b * ·) (mul_comm b' _)
  exact fun z₁ z₂ h ↦ e.injective <|
    (congrArg (· z₁) hcomp).symm.trans (h.trans (congrArg (· z₂) hcomp))

/-- Surjectivity of `E' ⊗[E] D_B(ρ) →ₗ[E'] D_{B'}(ρ)` for regular `B'` and surjective
`ρ.periodComparison B E`. -/
theorem periodInvariantsMapBaseChange_surjective [Field E'] [Algebra E E'] [Algebra E' B']
    [IsScalarTower E E' B'] [SMulCommClass F E' B'] [SMulCommClass G E' B']
    (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B' e)
    (h' : TauCeti.IsRegularPeriodRing F E' G B')
    (hsurj : Function.Surjective (ρ.periodComparison B E)) :
    Function.Surjective (periodInvariantsMapBaseChange ρ φ hφ E E' hφE) := by
  have := h'.isDomain; have : Module.Free E' B' := .of_divisionRing E' B'
  refine (Module.FaithfullyFlat.lTensor_surjective_iff_surjective E' B'
    (N := E' ⊗[E] ρ.periodInvariants B E) (N' := ρ.periodInvariants B' E') _).mp fun w ↦ ?_
  set f := (ρ.periodComparison B' E').comp
    ((periodInvariantsMapBaseChange ρ φ hφ E E' hφE).baseChange B')
  have hmem (z : B ⊗[E] ρ.periodInvariants B E) :
      φ.toLinearMap.rTensor V (ρ.periodComparison B E z) ∈ LinearMap.range f :=
    TensorProduct.inductionOn z (fun b x ↦ ⟨φ b ⊗ₜ (1 ⊗ₜ x), by
      simp only [f, LinearMap.comp_apply, LinearMap.baseChange_tmul,
        periodInvariantsMapBaseChange_tmul, periodComparison_tmul, one_smul]
      exact TensorProduct.inductionOn x.val (fun _ _ ↦ by simp [smul_tmul'])
        fun _ _ hx hy ↦ by simp [smul_add, hx, hy]⟩)
      fun _ _ hz₁ hz₂ ↦ by simpa only [map_add] using Submodule.add_mem _ hz₁ hz₂
  obtain ⟨u, hu⟩ := (LinearMap.range_eq_top.mp <| Submodule.eq_top_iff'.mpr fun y ↦
    TensorProduct.inductionOn y (fun b' v ↦ by
      obtain ⟨z, hz⟩ := hsurj (1 ⊗ₜ v)
      have hv : (1 : B') ⊗ₜ[F] v ∈ LinearMap.range f := by
        simpa only [hz, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] using hmem z
      simpa only [smul_tmul', smul_eq_mul, mul_one] using Submodule.smul_mem _ b' hv)
      fun _ _ hy₁ hy₂ ↦ Submodule.add_mem _ hy₁ hy₂) (ρ.periodComparison B' E' w)
  exact ⟨u, ρ.periodComparison_injective h' hu⟩
end BaseChangeRegular
end Representation
