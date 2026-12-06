/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.ChangeOfRing
public import TauCeti.RepresentationTheory.PeriodRing.LinearExtension.Basic
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Change of period ring for linear extensions on Fontaine's period invariants

Given a change of period ring `ι : B₁ →ₐ[F] B₂` (such as `B_cris ↪ B_max`), this file relates
`B₂`-linear operators on `B₂ ⊗[F] V` built via `Representation.periodLinearExt` to semilinear
operators on the `B₁`-period invariants `D_{B₁}(ρ) = ρ.periodInvariants B₁ E`.

## Main results

* `Representation.tensorMap_comp_toAlgHom_eq_of_mem_periodInvariants`: on any `G`-invariant
  element `x ∈ D_B(ρ)`, `(φ ∘ g) ⊗ ρ g` agrees with `φ ⊗ id`.
* `Representation.rTensor_periodLinearExt`: a `G`-equivariant `ι : B₁ →ₐ[F] B₂` intertwines
  `ρ.periodLinearExt B₁ E₁` and `ρ.periodLinearExt B₂ E₂` whenever `ι ⊗ id` intertwines the
  underlying endomorphisms of `D_{B₁}(ρ)` and `D_{B₂}(ρ)`.
* `Representation.sum_baseChange_comp_eq_zero_iff_periodInvariants`: when `ι : B₁ →ₐ[F] B₂` is
  injective, `ι ⊗ id` maps `D_{B₁}(ρ)` onto `D_{B₂}(ρ)`, and `D_{B₂}(ρ)` spans `B₂ ⊗[F] V`, a
  finite sum `∑ i ∈ s, (u i).baseChange B₂ ∘ₗ β i` vanishes on `B₂ ⊗[F] V` if and only if
  `∑ i ∈ s, (φ i ⊗ u i)` vanishes on `D_{B₁}(ρ)`.
* `Representation.sum_baseChange_comp_periodLinearExt_eq_zero_iff`: specialization to
  `β i = ρ.periodLinearExt B₂ E hbij (ρ.periodInvariantsEnd B₂ E ((φ₂ i).comp (γ i)) (ρ (γ i)) …)`
  with `ι ∘ φ₁ i = φ₂ i ∘ ι`.

## References

* J.-M. Fontaine, *Représentations ℓ-adiques potentiellement semi-stables*, Astérisque 223 (1994),
  Exp. VIII; O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009).
-/

public section

open Module TensorProduct
open scoped TensorProduct

namespace Representation

section FixedAction

variable {F G B E V : Type*} [Field F] [CommRing B] [Algebra F B]
  [AddCommGroup V] [Module F V] [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]
  [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]

/-- On any `G`-invariant period `x ∈ D_B(ρ)`, composing `φ ⊗ id` with the diagonal `G`-action
`g ⊗ ρ g` leaves the value unchanged: `(φ ∘ g) ⊗ ρ g` agrees with `φ ⊗ id` on `D_B(ρ)`. -/
theorem tensorMap_comp_toAlgHom_eq_of_mem_periodInvariants (ρ : Representation F G V)
    (φ : B →ₐ[F] B) (g : G) {x : B ⊗[F] V} (hx : x ∈ ρ.periodInvariants B E) :
    TensorProduct.map (φ.comp (MulSemiringAction.toAlgHom F B g)).toLinearMap (ρ g) x =
      TensorProduct.map φ.toLinearMap LinearMap.id x := by
  have hcomp :
      TensorProduct.map (φ.comp (MulSemiringAction.toAlgHom F B g)).toLinearMap (ρ g) x =
        TensorProduct.map φ.toLinearMap LinearMap.id (ρ.periodAction B g x) :=
    TensorProduct.inductionOn x (fun b v ↦ by simp) fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
  rw [hcomp, ρ.mem_periodInvariants_iff.mp hx g]

end FixedAction

section ChangeOfRing

variable {F G B₁ B₂ E₁ E₂ V : Type*} [Field F] [CommRing B₁] [Algebra F B₁]
  [CommRing B₂] [Algebra F B₂] [AddCommGroup V] [Module F V] [Monoid G]
  [MulSemiringAction G B₁] [SMulCommClass G F B₁] [MulSemiringAction G B₂] [SMulCommClass G F B₂]
  [CommSemiring E₁] [Algebra E₁ B₁] [SMulCommClass F E₁ B₁] [SMulCommClass G E₁ B₁]
  [CommSemiring E₂] [Algebra E₂ B₂] [SMulCommClass F E₂ B₂] [SMulCommClass G E₂ B₂]

/-- If `ι : B₁ →ₐ[F] B₂` is `G`-equivariant and `ι ⊗ id` intertwines `T₁` on `D_{B₁}(ρ)` with `T₂`
on `D_{B₂}(ρ)`, then `ι ⊗ id` intertwines their linear extensions `periodLinearExt` on all of
`B₁ ⊗[F] V`. -/
theorem rTensor_periodLinearExt (ρ : Representation F G V)
    (ι : B₁ →ₐ[F] B₂) (hι : ∀ (g : G) (b : B₁), g • ι b = ι (g • b))
    (hbij₁ : Function.Bijective (ρ.periodComparison B₁ E₁))
    (hbij₂ : Function.Bijective (ρ.periodComparison B₂ E₂))
    (T₁ : Module.End E₁ (ρ.periodInvariants B₁ E₁))
    (T₂ : Module.End E₂ (ρ.periodInvariants B₂ E₂))
    (hT : ∀ x : ρ.periodInvariants B₁ E₁,
      ι.toLinearMap.rTensor V (T₁ x) =
        (T₂ ⟨ι.toLinearMap.rTensor V x.val, rTensor_mem_periodInvariants ρ ι hι E₁ E₂ x.prop⟩ :
          B₂ ⊗[F] V))
    (y : B₁ ⊗[F] V) :
    ι.toLinearMap.rTensor V (ρ.periodLinearExt B₁ E₁ hbij₁ T₁ y) =
      ρ.periodLinearExt B₂ E₂ hbij₂ T₂ (ι.toLinearMap.rTensor V y) := by
  obtain ⟨z, rfl⟩ := hbij₁.surjective y
  induction z using TensorProduct.inductionOn with
  | tmul b x =>
    simp only [periodComparison_tmul, map_smul, AlgHom.rTensor_toLinearMap_apply_smul,
      periodLinearExt_apply_coe]
    rw [hT x, ← ρ.periodLinearExt_apply_coe hbij₂ T₂
      ⟨ι.toLinearMap.rTensor V x.val, rTensor_mem_periodInvariants ρ ι hι E₁ E₂ x.prop⟩]
  | add _ _ hz₁ hz₂ => simp [hz₁, hz₂]

/-- Under an injective period-ring map `ι : B₁ →ₐ[F] B₂` sending `D_{B₁}(ρ)` onto `D_{B₂}(ρ)`
with `D_{B₂}(ρ)` spanning `B₂ ⊗[F] V`, a finite sum `∑ i ∈ s, (u i).baseChange B₂ ∘ₗ β i`
vanishes on `B₂ ⊗[F] V` if and only if `∑ i ∈ s, (φ i ⊗ u i)` vanishes on `D_{B₁}(ρ)`. -/
theorem sum_baseChange_comp_eq_zero_iff_periodInvariants {W α : Type*}
    [AddCommGroup W] [Module F W]
    (ρ : Representation F G V) (ι : B₁ →ₐ[F] B₂) (hι_inj : Function.Injective ι)
    (hsurj_inv : ∀ y ∈ ρ.periodInvariants B₂ E₂,
      ∃ x ∈ ρ.periodInvariants B₁ E₁, ι.toLinearMap.rTensor V x = y)
    (hsurj_comp : Function.Surjective (ρ.periodComparison B₂ E₂))
    (s : Finset α) (u : α → V →ₗ[F] W) (β : α → Module.End B₂ (B₂ ⊗[F] V)) (φ : α → B₁ →ₐ[F] B₁)
    (hβ : ∀ i ∈ s, ∀ x ∈ ρ.periodInvariants B₁ E₁,
      β i (ι.toLinearMap.rTensor V x) =
        ι.toLinearMap.rTensor V (TensorProduct.map (φ i).toLinearMap LinearMap.id x)) :
    (∑ i ∈ s, (u i).baseChange B₂ ∘ₗ β i) = 0 ↔
      ∀ x ∈ ρ.periodInvariants B₁ E₁,
        (∑ i ∈ s, TensorProduct.map (φ i).toLinearMap (u i) x) = 0 := by
  have hcomm : ∀ (i : α) (z : B₁ ⊗[F] V),
      (u i).baseChange B₂ (ι.toLinearMap.rTensor V
        (TensorProduct.map (φ i).toLinearMap LinearMap.id z)) =
        ι.toLinearMap.rTensor W (TensorProduct.map (φ i).toLinearMap (u i) z) := fun i z ↦
    TensorProduct.inductionOn z (fun _ _ ↦ by simp) fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
  have heval : ∀ x ∈ ρ.periodInvariants B₁ E₁,
      (∑ i ∈ s, (u i).baseChange B₂ ∘ₗ β i) (ι.toLinearMap.rTensor V x) =
        ι.toLinearMap.rTensor W (∑ i ∈ s, TensorProduct.map (φ i).toLinearMap (u i) x) := by
    intro x hx
    rw [LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [LinearMap.comp_apply, hβ i hi x hx, hcomm i x]
  constructor
  · intro hzero x hx
    have hinjW : Function.Injective (ι.toLinearMap.rTensor W) :=
      Module.Flat.rTensor_preserves_injective_linearMap ι.toLinearMap hι_inj (M := W)
    apply hinjW
    rw [map_zero, ← heval x hx, hzero, LinearMap.zero_apply]
  · intro hinv
    refine ρ.ext_of_periodComparison_surjective hsurj_comp fun y ↦ ?_
    obtain ⟨x, hx, hxy⟩ := hsurj_inv y.val y.prop
    rw [LinearMap.zero_apply, ← hxy, heval x hx, hinv x hx, map_zero]

/-- Specialization of `sum_baseChange_comp_eq_zero_iff_periodInvariants` to `B₂`-linear extensions
of Frobenius-twisted operators `(φ₂ i ∘ γ i) ⊗ ρ (γ i)` compatible with `ι ∘ φ₁ i = φ₂ i ∘ ι`. -/
theorem sum_baseChange_comp_periodLinearExt_eq_zero_iff {W α : Type*}
    [AddCommGroup W] [Module F W]
    (ρ : Representation F G V) (ι : B₁ →ₐ[F] B₂) (hι_inj : Function.Injective ι)
    (hι_equiv : ∀ (g : G) (b : B₁), g • ι b = ι (g • b))
    (hsurj_inv : ∀ y ∈ ρ.periodInvariants B₂ E₂,
      ∃ x ∈ ρ.periodInvariants B₁ E₁, ι.toLinearMap.rTensor V x = y)
    (hbij : Function.Bijective (ρ.periodComparison B₂ E₂))
    (s : Finset α) (u : α → V →ₗ[F] W) (φ₁ : α → B₁ →ₐ[F] B₁) (φ₂ : α → B₂ →ₐ[F] B₂)
    (γ : α → G)
    (hφ_comm : ∀ i ∈ s, ∀ b : B₁, ι (φ₁ i b) = φ₂ i (ι b))
    (hφE : ∀ i, ∀ e : E₂,
      ((φ₂ i).comp (MulSemiringAction.toAlgHom F B₂ (γ i))) (algebraMap E₂ B₂ e) =
        algebraMap E₂ B₂ e)
    (hmem : ∀ i, ∀ y ∈ ρ.periodInvariants B₂ E₂,
      TensorProduct.map ((φ₂ i).comp (MulSemiringAction.toAlgHom F B₂ (γ i))).toLinearMap
        (ρ (γ i)) y ∈ ρ.periodInvariants B₂ E₂) :
    (∑ i ∈ s, (u i).baseChange B₂ ∘ₗ
        ρ.periodLinearExt B₂ E₂ hbij
          (ρ.periodInvariantsEnd B₂ E₂
            ((φ₂ i).comp (MulSemiringAction.toAlgHom F B₂ (γ i))) (ρ (γ i))
            (hφE i) (hmem i))) = 0 ↔
      ∀ x ∈ ρ.periodInvariants B₁ E₁,
        (∑ i ∈ s, TensorProduct.map (φ₁ i).toLinearMap (u i) x) = 0 := by
  refine sum_baseChange_comp_eq_zero_iff_periodInvariants ρ ι hι_inj hsurj_inv hbij.surjective
    s u _ φ₁ fun i hi x hx ↦ ?_
  have hx₂ : ι.toLinearMap.rTensor V x ∈ ρ.periodInvariants B₂ E₂ :=
    rTensor_mem_periodInvariants ρ ι hι_equiv E₁ E₂ hx
  rw [ρ.periodLinearExt_apply_coe hbij _ ⟨ι.toLinearMap.rTensor V x, hx₂⟩,
    periodInvariantsEnd_apply_coe,
    tensorMap_comp_toAlgHom_eq_of_mem_periodInvariants ρ (φ₂ i) (γ i) hx₂]
  exact TensorProduct.inductionOn x (fun b v ↦ by simp [hφ_comm i hi b])
    fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]

end ChangeOfRing

end Representation
