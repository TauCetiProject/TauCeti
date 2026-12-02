/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import TauCeti.RepresentationTheory.PeriodRing.Admissible
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Duality for Fontaine's period invariants and admissible representations

For a representation `ρ` of a group `G` on an `F`-vector space `V` and a regular period ring `B`
with field of invariants `E` (`TauCeti.IsRegularPeriodRing`), the evaluation pairing extends to a
`G`-equivariant `B`-bilinear pairing `Representation.periodDualPairing B` inducing
`Representation.periodInvariantsDual : D_B(V*) →ₗ[E] Module.Dual E (D_B(V))`. For finite-dimensional
`B`-admissible `ρ`, `periodInvariantsDual` is bijective (`periodInvariantsDual_bijective`) and
`ρ.dual` is `B`-admissible (`periodComparison_bijective_dual`).

## References

* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Section 5.
* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois representations*, Chapter 2.
* Adapted from `grh-lean`
  (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC), `src/Lib/PadicHodge/Crystalline/Regularity.lean`.
-/

public section

open Module TensorProduct
open scoped TensorProduct

namespace Representation

variable {F G B V : Type*} [Field F] [CommRing B] [Algebra F B] [AddCommGroup V] [Module F V]

/-- The `B`-bilinear evaluation pairing `(b₁ ⊗ f, b₂ ⊗ v) ↦ b₁ * b₂ * algebraMap F B (f v)`. -/
def periodDualPairing (B : Type*) [CommRing B] [Algebra F B] :
    (B ⊗[F] Module.Dual F V) →ₗ[B] (B ⊗[F] V) →ₗ[B] B :=
  LinearMap.liftBaseChange B (Module.Dual.baseChange B)

/-- Evaluation of `periodDualPairing` on pure tensors. -/
@[simp]
theorem periodDualPairing_tmul (b₁ b₂ : B) (f : Module.Dual F V) (v : V) :
    periodDualPairing B (b₁ ⊗ₜ[F] f) (b₂ ⊗ₜ[F] v) = b₁ * b₂ * algebraMap F B (f v) := by
  simp [periodDualPairing, Algebra.smul_def, mul_comm, mul_assoc]

section Group

variable [Group G] [MulSemiringAction G B] [SMulCommClass G F B]

/-- The `B`-bilinear evaluation pairing is `G`-equivariant for `ρ.dual` and `ρ`. -/
theorem periodDualPairing_periodAction (ρ : Representation F G V) (g : G)
    (x : B ⊗[F] Module.Dual F V) (y : B ⊗[F] V) :
    periodDualPairing B (ρ.dual.periodAction B g x) (ρ.periodAction B g y) =
      g • periodDualPairing B x y := by
  induction x using TensorProduct.inductionOn with
  | tmul b₁ f =>
    induction y using TensorProduct.inductionOn with
    | tmul b₂ v =>
      simp [Module.Dual.transpose_apply, smul_mul', smul_algebraMap]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, smul_add]
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, smul_add]

variable {E : Type*} [Field E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]

/-- The canonical `E`-linear map `D_B(V*) →ₗ[E] Module.Dual E (D_B(V))`. -/
noncomputable def periodInvariantsDual (ρ : Representation F G V)
    (h : TauCeti.IsRegularPeriodRing F E G B) :
    ρ.dual.periodInvariants B E →ₗ[E] Module.Dual E (ρ.periodInvariants B E) :=
  have := h.isDomain
  have hmem (x : ρ.dual.periodInvariants B E) (y : ρ.periodInvariants B E) :
      periodDualPairing B x.val y.val ∈ Set.range (algebraMap E B) := by
    rw [← h.fixedPoints_eq_range_algebraMap]; intro g
    rw [← periodDualPairing_periodAction ρ g x.val y.val,
      ρ.dual.mem_periodInvariants_iff.mp x.prop g, ρ.mem_periodInvariants_iff.mp y.prop g]
  have hs (x y) := (hmem x y).choose_spec
  have hinj := RingHom.injective (algebraMap E B)
  LinearMap.mk₂ E (fun x y ↦ (hmem x y).choose)
    (fun _ _ y ↦ hinj <| by
      rw [map_add, hs, hs, hs, Submodule.coe_add, map_add, LinearMap.add_apply])
    (fun e _ y ↦ hinj <| by
      rw [smul_eq_mul, map_mul, hs, hs, SetLike.val_smul, ← algebraMap_smul B e, map_smul,
        LinearMap.smul_apply, smul_eq_mul])
    (fun x _ _ ↦ hinj <| by rw [map_add, hs, hs, hs, Submodule.coe_add, map_add])
    (fun e x _ ↦ hinj <| by
      rw [smul_eq_mul, map_mul, hs, hs, SetLike.val_smul, ← algebraMap_smul B e, map_smul,
        smul_eq_mul])

/-- The image of `periodInvariantsDual h x y` in `B` is the `B`-bilinear pairing of `x` and `y`. -/
@[simp]
theorem algebraMap_periodInvariantsDual (ρ : Representation F G V)
    (h : TauCeti.IsRegularPeriodRing F E G B)
    (x : ρ.dual.periodInvariants B E) (y : ρ.periodInvariants B E) :
    algebraMap E B (ρ.periodInvariantsDual h x y) = periodDualPairing B x.val y.val :=
  Exists.choose_spec (p := fun e ↦ algebraMap E B e = periodDualPairing B x.val y.val) _

/-- For finite-dimensional `B`-admissible `ρ`, `periodInvariantsDual` is bijective. -/
theorem periodInvariantsDual_bijective [FiniteDimensional F V] (ρ : Representation F G V)
    (h : TauCeti.IsRegularPeriodRing F E G B) (hbij : Function.Bijective (ρ.periodComparison B E)) :
    Function.Bijective (ρ.periodInvariantsDual h) := by
  have := h.isDomain
  let e : B ⊗[E] ρ.periodInvariants B E ≃ₗ[B] B ⊗[F] V := LinearEquiv.ofBijective _ hbij
  let D := (TensorProduct.isBaseChange F V B).toDualBaseChange
  have hD (w : B ⊗[F] Module.Dual F V) : D w = periodDualPairing B w := by
    induction w using TensorProduct.inductionOn with
    | tmul b f =>
      ext v
      simpa [D] using (TensorProduct.isBaseChange F V B).toDualBaseChange_tmul b f v
    | add _ _ h₁ h₂ => simp [h₁, h₂]
  refine ⟨fun x₁ x₂ hx ↦ Subtype.ext (D.injective <| LinearMap.ext fun z ↦ ?_), fun ψ ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := e.surjective z
    induction w using TensorProduct.inductionOn with
    | tmul b y =>
      have hxy := congrArg (fun f ↦ algebraMap E B (f y)) hx
      simp only [algebraMap_periodInvariantsDual] at hxy
      simp [hD, e, hxy]
    | add _ _ h₁ h₂ => simp [h₁, h₂]
  · let φ : Module.Dual B (B ⊗[F] V) := ψ.baseChange B ∘ₗ e.symm.toLinearMap
    have hφ_inv (y : ρ.periodInvariants B E) : φ y.val = algebraMap E B (ψ y) := by
      have he : e (1 ⊗ₜ[E] y) = y.val := by simp [e]
      rw [← he]; simp [φ, Algebra.algebraMap_eq_smul_one]
    have hφ_act (g : G) (z : B ⊗[F] V) : φ (ρ.periodAction B g z) = g • φ z := by
      obtain ⟨w, rfl⟩ := e.surjective z
      induction w using TensorProduct.inductionOn with
      | tmul b y =>
        have hact : ρ.periodAction B g (e (b ⊗ₜ[E] y)) = e ((g • b) ⊗ₜ[E] y) := by
          simp [e, ρ.mem_periodInvariants_iff.mp y.prop g]
        rw [hact]; simp [φ, smul_comm]
      | add _ _ h₁ h₂ => simp [h₁, h₂]
    let x : B ⊗[F] Module.Dual F V := D.symm φ
    have hx : x ∈ ρ.dual.periodInvariants B E := ρ.dual.mem_periodInvariants_iff.mpr fun g ↦
      D.injective <| LinearMap.ext fun z ↦ by
        have hz : z = ρ.periodAction B g (ρ.periodAction B g⁻¹ z) := by
          rw [← periodAction_mul_apply, mul_inv_cancel, periodAction_one_apply]
        conv_lhs => rw [hz]
        rw [hD, periodDualPairing_periodAction, ← hD, D.apply_symm_apply, ← hφ_act, ← hz]
    exact ⟨⟨x, hx⟩, by ext y; exact RingHom.injective (algebraMap E B) (by simp [← hD, x, hφ_inv])⟩

/-- The dual of a finite-dimensional `B`-admissible representation is `B`-admissible. -/
theorem periodComparison_bijective_dual [FiniteDimensional F V] (ρ : Representation F G V)
    (h : TauCeti.IsRegularPeriodRing F E G B) (hbij : Function.Bijective (ρ.periodComparison B E)) :
    Function.Bijective (ρ.dual.periodComparison B E) := by
  rw [ρ.dual.periodComparison_bijective_iff h,
    (LinearEquiv.ofBijective _ (ρ.periodInvariantsDual_bijective h hbij)).finrank_eq,
    Subspace.dual_finrank_eq (V := V), ← (ρ.periodComparison_bijective_iff h).mp hbij]
  exact Subspace.dual_finrank_eq (K := E) (V := ρ.periodInvariants B E)

end Group

end Representation
