/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Dual.BaseChange
public import TauCeti.RepresentationTheory.PeriodRing.Admissible
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Duality for Fontaine's period invariants and admissible representations

For a representation `ρ` of a group `G` on an `F`-vector space `V` and a regular period ring `B`
with field of invariants `E` (`TauCeti.IsRegularPeriodRing`), the scalar-extended evaluation
pairing `TauCeti.Module.Dual.baseChangeEvaluation` is `G`-equivariant
(`Representation.baseChangeEvaluation_periodAction`) and induces an `E`-linear map
`Representation.periodInvariantsDual : D_B(V*) →ₗ[E] Module.Dual E (D_B(V))`. For
finite-dimensional `B`-admissible `ρ`, `periodInvariantsDual` is bijective
(`periodInvariantsDual_bijective`) and `ρ.dual` is `B`-admissible
(`periodComparison_bijective_dual`).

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
  [Group G] [MulSemiringAction G B] [SMulCommClass G F B]

/-- The scalar-extended evaluation pairing is `G`-equivariant for `ρ.dual` and `ρ`. -/
theorem baseChangeEvaluation_periodAction (ρ : Representation F G V) (g : G)
    (x : B ⊗[F] Module.Dual F V) (y : B ⊗[F] V) :
    TauCeti.Module.Dual.baseChangeEvaluation (R := F) (A := B) (M := V)
        (ρ.dual.periodAction B g x) (ρ.periodAction B g y) =
      g • TauCeti.Module.Dual.baseChangeEvaluation (R := F) (A := B) (M := V) x y := by
  induction x using TensorProduct.inductionOn with
  | tmul b₁ f =>
    induction y using TensorProduct.inductionOn with
    | tmul b₂ v => simp [Module.Dual.transpose_apply, smul_mul', smul_algebraMap]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, smul_add]
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, smul_add]

/-- Evaluating `ρ.dual.periodAction B g x` on `z` agrees with `g`-shifting the evaluation of `x`
on `ρ.periodAction B g⁻¹ z`. -/
theorem baseChangeEvaluation_periodAction_apply (ρ : Representation F G V) (g : G)
    (x : B ⊗[F] Module.Dual F V) (z : B ⊗[F] V) :
    TauCeti.Module.Dual.baseChangeEvaluation (R := F) (A := B) (M := V)
        (ρ.dual.periodAction B g x) z =
      g • TauCeti.Module.Dual.baseChangeEvaluation (R := F) (A := B) (M := V)
        x (ρ.periodAction B g⁻¹ z) := by
  have h := baseChangeEvaluation_periodAction ρ g x (ρ.periodAction B g⁻¹ z)
  rwa [← periodAction_mul_apply, mul_inv_cancel, periodAction_one_apply] at h

section Invariants

variable {E : Type*} [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]

/-- An element of `B ⊗[F] Module.Dual F V` is `G`-invariant for `ρ.dual` if and only if its
associated `B`-linear functional `baseChangeEvaluation x` is `G`-equivariant for
`ρ.periodAction B`. -/
theorem mem_periodInvariants_dual_iff (ρ : Representation F G V) (x : B ⊗[F] Module.Dual F V) :
    x ∈ ρ.dual.periodInvariants B E ↔
      ∀ (g : G) (z : B ⊗[F] V),
        TauCeti.Module.Dual.baseChangeEvaluation (R := F) (A := B) (M := V) x
            (ρ.periodAction B g z) =
          g • TauCeti.Module.Dual.baseChangeEvaluation (R := F) (A := B) (M := V) x z := by
  constructor
  · intro hx g z
    simpa only [ρ.dual.mem_periodInvariants_iff.mp hx g] using
      baseChangeEvaluation_periodAction ρ g x z
  · intro hφ
    refine ρ.dual.mem_periodInvariants_iff.mpr fun g ↦ ?_
    classical
    let b := Module.Basis.ofVectorSpace F B
    let e := (LinearEquiv.rTensor (Module.Dual F V) b.repr).trans
      (TensorProduct.finsuppScalarLeft F (Module.Dual F V) _)
    have he (y : B ⊗[F] Module.Dual F V) (i) (v : V) : e y i v =
        b.repr (TauCeti.Module.Dual.baseChangeEvaluation (R := F) (A := B) (M := V) y
          (1 ⊗ₜ[F] v)) i := by
      induction y using TensorProduct.inductionOn with
      | tmul a f => simp [e, Algebra.algebraMap_eq_smul_one, mul_comm]
      | add _ _ h₁ h₂ => simp [h₁, h₂]
    apply e.injective; ext i v
    rw [he, he, baseChangeEvaluation_periodAction_apply, hφ g⁻¹ (1 ⊗ₜ[F] v), smul_inv_smul]

end Invariants

variable {E : Type*} [Field E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]

/-- The canonical `E`-linear map `D_B(V*) →ₗ[E] Module.Dual E (D_B(V))`. -/
noncomputable def periodInvariantsDual (ρ : Representation F G V)
    (h : TauCeti.IsRegularPeriodRing F E G B) :
    ρ.dual.periodInvariants B E →ₗ[E] Module.Dual E (ρ.periodInvariants B E) :=
  have := h.isDomain
  LinearMap.restrictScalarsRange₂
    (ρ.dual.periodInvariants B E).subtype (ρ.periodInvariants B E).subtype
    (Algebra.linearMap E B) (algebraMap E B).injective
    (TauCeti.Module.Dual.baseChangeEvaluation (R := F) (A := B) (M := V)) fun x y ↦ by
      simp only [LinearMap.mem_range, Algebra.linearMap_apply, Submodule.coe_subtype,
        ← Set.mem_range, ← h.fixedPoints_eq_range_algebraMap]
      intro g
      rw [← baseChangeEvaluation_periodAction ρ g x.val y.val,
        ρ.dual.mem_periodInvariants_iff.mp x.prop g, ρ.mem_periodInvariants_iff.mp y.prop g]

/-- The image of `periodInvariantsDual h x y` in `B` is the scalar-extended evaluation pairing of
`x` and `y`. -/
@[simp]
theorem algebraMap_periodInvariantsDual (ρ : Representation F G V)
    (h : TauCeti.IsRegularPeriodRing F E G B)
    (x : ρ.dual.periodInvariants B E) (y : ρ.periodInvariants B E) :
    algebraMap E B (ρ.periodInvariantsDual h x y) =
      TauCeti.Module.Dual.baseChangeEvaluation (R := F) (A := B) (M := V) x.val y.val :=
  have := h.isDomain
  LinearMap.restrictScalarsRange₂_apply
    (ρ.dual.periodInvariants B E).subtype (ρ.periodInvariants B E).subtype
    (Algebra.linearMap E B) (algebraMap E B).injective
    (TauCeti.Module.Dual.baseChangeEvaluation (R := F) (A := B) (M := V)) _ x y

/-- For finite-dimensional `B`-admissible `ρ`, `periodInvariantsDual` is bijective. -/
theorem periodInvariantsDual_bijective [FiniteDimensional F V] (ρ : Representation F G V)
    (h : TauCeti.IsRegularPeriodRing F E G B) (hbij : Function.Bijective (ρ.periodComparison B E)) :
    Function.Bijective (ρ.periodInvariantsDual h) := by
  have := h.isDomain
  let e : B ⊗[E] ρ.periodInvariants B E ≃ₗ[B] B ⊗[F] V := LinearEquiv.ofBijective _ hbij
  let D := TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := F) (A := B) (M := V)
  refine ⟨fun x₁ x₂ hx ↦ Subtype.ext (D.injective <| LinearMap.ext fun z ↦ ?_), fun ψ ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := e.surjective z
    induction w using TensorProduct.inductionOn with
    | tmul b y =>
      have hxy := congrArg (fun f ↦ algebraMap E B (f y)) hx
      simp only [algebraMap_periodInvariantsDual] at hxy
      simp [D, e, hxy]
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
    have hx : x ∈ ρ.dual.periodInvariants B E :=
      (ρ.mem_periodInvariants_dual_iff x).mpr fun g z ↦ by
        simp only [← TauCeti.Module.Dual.baseChangeEvaluationEquiv_apply, x, D,
          LinearEquiv.apply_symm_apply, hφ_act]
    exact ⟨⟨x, hx⟩, by
      ext y
      exact RingHom.injective (algebraMap E B) (by
        rw [algebraMap_periodInvariantsDual, ← TauCeti.Module.Dual.baseChangeEvaluationEquiv_apply,
          D.apply_symm_apply, hφ_inv])⟩

/-- The dual of a finite-dimensional `B`-admissible representation is `B`-admissible. -/
theorem periodComparison_bijective_dual [FiniteDimensional F V] (ρ : Representation F G V)
    (h : TauCeti.IsRegularPeriodRing F E G B) (hbij : Function.Bijective (ρ.periodComparison B E)) :
    Function.Bijective (ρ.dual.periodComparison B E) := by
  rw [ρ.dual.periodComparison_bijective_iff h,
    (LinearEquiv.ofBijective _ (ρ.periodInvariantsDual_bijective h hbij)).finrank_eq,
    Subspace.dual_finrank_eq (V := V), ← (ρ.periodComparison_bijective_iff h).mp hbij]
  exact Subspace.dual_finrank_eq (K := E) (V := ρ.periodInvariants B E)

end Representation
