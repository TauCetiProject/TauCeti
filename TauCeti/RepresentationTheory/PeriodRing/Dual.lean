/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.RepresentationTheory.PeriodRing.Admissible
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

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
  LinearMap.liftBaseChange B
    { toFun := fun f ↦ ((Algebra.linearMap F B).comp f).liftBaseChange B
      map_add' := fun _ _ ↦ by ext v; simp
      map_smul' := fun _ _ ↦ by ext v; simp [Algebra.smul_def] }

/-- Evaluation of `periodDualPairing` on pure tensors. -/
@[simp]
theorem periodDualPairing_tmul (b₁ b₂ : B) (f : Module.Dual F V) (v : V) :
    periodDualPairing B (b₁ ⊗ₜ[F] f) (b₂ ⊗ₜ[F] v) = b₁ * b₂ * algebraMap F B (f v) := by
  simp [periodDualPairing, smul_eq_mul, mul_assoc]

/-- Reconstructing an element of `B ⊗[F] Module.Dual F V` from its pairings with a finite basis. -/
theorem sum_periodDualPairing_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι F V)
    (w : B ⊗[F] Module.Dual F V) :
    ∑ i, periodDualPairing B w (1 ⊗ₜ[F] b i) ⊗ₜ[F] b.dualBasis i = w := by
  induction w using TensorProduct.inductionOn with
  | tmul c f =>
    conv_rhs => rw [← b.dualBasis.sum_repr f]
    simp only [periodDualPairing_tmul, b.dualBasis_repr, tmul_sum, tmul_smul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_tmul', Algebra.smul_def, mul_one, mul_comm]
  | add _ _ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, add_tmul, Finset.sum_add_distrib, h₁, h₂]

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
      have hv : ρ g⁻¹ (ρ g v) = v := by
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
      simp [Module.Dual.transpose_apply, hv, smul_mul', smul_algebraMap]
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
    (fun _ _ y ↦ hinj <| by rw [map_add, hs, hs, hs, Submodule.coe_add, map_add]; rfl)
    (fun e _ y ↦ hinj <| by
      rw [smul_eq_mul, map_mul, hs, hs, SetLike.val_smul, ← algebraMap_smul B e, map_smul]; rfl)
    (fun x _ _ ↦ hinj <| by rw [map_add, hs, hs, hs, Submodule.coe_add, map_add])
    (fun e x _ ↦ hinj <| by
      rw [smul_eq_mul, map_mul, hs, hs, SetLike.val_smul, ← algebraMap_smul B e, map_smul]; rfl)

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
  let bV := Module.finBasis F V
  refine ⟨fun x₁ x₂ hx ↦ Subtype.ext ?_, fun ψ ↦ ?_⟩
  · have hzero (z : B ⊗[F] V) : periodDualPairing B x₁.val z = periodDualPairing B x₂.val z := by
      obtain ⟨w, rfl⟩ := e.surjective z
      induction w using TensorProduct.inductionOn with
      | tmul b y =>
        have hxy := congrArg (fun f ↦ algebraMap E B (f y)) hx
        simp only [algebraMap_periodInvariantsDual] at hxy; simp [e, hxy]
      | add _ _ h₁ h₂ => simp [h₁, h₂]
    rw [← sum_periodDualPairing_dualBasis bV x₁.val, ← sum_periodDualPairing_dualBasis bV x₂.val]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hzero]
  · let φ := ((Algebra.linearMap E B).comp ψ).liftBaseChange B ∘ₗ e.symm.toLinearMap
    have hφ_inv (y : ρ.periodInvariants B E) : φ y.val = algebraMap E B (ψ y) := by
      have he : e (1 ⊗ₜ[E] y) = y.val := by simp [e]
      rw [← he]; simp [φ]
    have hφ_act (g : G) (z : B ⊗[F] V) : φ (ρ.periodAction B g z) = g • φ z := by
      obtain ⟨w, rfl⟩ := e.surjective z
      induction w using TensorProduct.inductionOn with
      | tmul b y =>
        have hact : ρ.periodAction B g (e (b ⊗ₜ[E] y)) = e ((g • b) ⊗ₜ[E] y) := by
          simp [e, ρ.mem_periodInvariants_iff.mp y.prop g]
        rw [hact]; simp [φ, smul_mul', smul_algebraMap]
      | add _ _ h₁ h₂ => simp [h₁, h₂]
    let x : B ⊗[F] Module.Dual F V := ∑ i, φ (1 ⊗ₜ[F] bV i) ⊗ₜ[F] bV.dualBasis i
    have hpair (z : B ⊗[F] V) : periodDualPairing B x z = φ z := by
      induction z using TensorProduct.inductionOn with
      | tmul b v =>
        conv_rhs => rw [← bV.sum_repr v]
        simp only [x, map_sum, LinearMap.sum_apply, periodDualPairing_tmul, tmul_sum,
          tmul_smul, bV.dualBasis_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsm : bV.repr v i • (b ⊗ₜ[F] bV i) = (b * algebraMap F B (bV.repr v i)) •
            ((1 : B) ⊗ₜ[F] bV i) := by
          rw [smul_tmul', smul_tmul', Algebra.smul_def, smul_eq_mul, mul_one, mul_comm]
        rw [hsm, map_smul, smul_eq_mul]; ring
      | add _ _ h₁ h₂ => simp [h₁, h₂]
    have hx : x ∈ ρ.dual.periodInvariants B E := ρ.dual.mem_periodInvariants_iff.mpr fun g ↦ by
      rw [← sum_periodDualPairing_dualBasis bV (ρ.dual.periodAction B g x)]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg (· ⊗ₜ[F] bV.dualBasis i) ?_
      have h1 : (1 : B) ⊗ₜ[F] bV i = ρ.periodAction B g ((1 : B) ⊗ₜ[F] ρ g⁻¹ (bV i)) := by
        simp [← mul_apply_eq_comp, ← map_mul]
      rw [h1, periodDualPairing_periodAction, hpair, ← hφ_act, ← h1]
    exact ⟨⟨x, hx⟩, by ext y; exact RingHom.injective (algebraMap E B) (by simp [hpair, hφ_inv])⟩

/-- The dual of a finite-dimensional `B`-admissible representation is `B`-admissible. -/
theorem periodComparison_bijective_dual [FiniteDimensional F V] (ρ : Representation F G V)
    (h : TauCeti.IsRegularPeriodRing F E G B) (hbij : Function.Bijective (ρ.periodComparison B E)) :
    Function.Bijective (ρ.dual.periodComparison B E) := by
  have := ρ.finiteDimensional_periodInvariants h
  have hdual : finrank E (Module.Dual E (ρ.periodInvariants B E)) =
      finrank E (ρ.periodInvariants B E) := by
    convert Subspace.dual_finrank_eq (K := E) (V := ρ.periodInvariants B E)
  rw [ρ.dual.periodComparison_bijective_iff h,
    (LinearEquiv.ofBijective _ (ρ.periodInvariantsDual_bijective h hbij)).finrank_eq,
    hdual, (ρ.periodComparison_bijective_iff h).mp hbij, Subspace.dual_finrank_eq]

end Group

end Representation
