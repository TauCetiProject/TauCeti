/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Pairing
public import TauCeti.RingTheory.Node.DualPresentation

/-!
# Biduality with arbitrary coefficients at a pointed node

Let `R = A[Y][X] ⧸ (q(X,Y) - q(s,t))` with `q(X,Y) = X² + γXY + δY²`.
Write `J = (c,d)` for the section ideal, with `c = u - s`, `d = v - t`, and
`D = Hom_R(J,R)` for its dual. For every `A`-module `M`, evaluation induces
both of the following `R`-linear equivalences.

* `sectionBidualTensorEquiv` identifies `J ⊗[A] M` with `Hom_R(D, R ⊗[A] M)`.
* `sectionDualTensorEquiv` identifies `D ⊗[A] M` with `Hom_R(J, R ⊗[A] M)`.

Here `incl` is the inclusion and `ε` is Knudsen’s `sectionDualGenerator`.
The key is to evaluate against the two generators in reverse order, with signs.
For the ideal presentation the values at `(-ε, -incl)` are the rows of the section
matrix `Φ`. For the dual presentation the values at `(d,c)` are the rows of its
adjugate `Ψ`. In each case the other matrix records relations on both sides.
Universal exactness then gives both comparisons even when `M` has torsion.

This establishes ordinary reflexivity and the degree-zero coefficient comparisons
used in relative stable reflexivity. No discriminant or Noetherian hypothesis is
needed, and the base ring may be zero.

## References

* F. F. Knudsen, *A closer look at the stacks of stable pointed curves*,
  arXiv:1106.1588v2, §3, Key Example and Proposition 3.1.
* R. Ile, *Stably reflexive modules and a lemma of Knudsen*, arXiv:1110.3909v3,
  §3, Proposition 3.5 and Remark 3.6.
-/

public section

noncomputable section

namespace TauCeti.PointedNodeRing

open Matrix TensorProduct

variable {A : Type*} [CommRing A] (γ δ s t : A)

local notation "R" => PointedNodeRing γ δ s t
local notation "J" => sectionIdeal γ δ s t
local notation "D" => Module.Dual R J
local notation "Φ" => sectionMatrix γ δ s t
local notation "Ψ" => Matrix.adjugate Φ
local notation "ε" => sectionDualGenerator γ δ s t
local notation "c" => (coordX γ δ s t - algebraMap A R s)
local notation "d" => (coordY γ δ s t - algebraMap A R t)
local notation "cJ" => (Subtype.mk c (coordX_sub_mem_sectionIdeal γ δ s t) : J)
local notation "dJ" => (Subtype.mk d (coordY_sub_mem_sectionIdeal γ δ s t) : J)

/-- The signed generators in the ordered ideal presentation, as elements of `J`. -/
theorem sectionIdealPresentation_eq (z : Fin 2 → R) :
    sectionIdealPresentation γ δ s t z = z 0 • cJ - z 1 • dJ := by
  apply Subtype.ext
  simp [mul_comm]

/-- Evaluating the ideal presentation against `-ε` and the negative inclusion gives `Φ z`. -/
theorem sectionMatrix_mulVecLin (z : Fin 2 → R) :
    (Φ).mulVecLin z =
      ![-ε (sectionIdealPresentation γ δ s t z), -(sectionIdealPresentation γ δ s t z : R)] := by
  rw [Matrix.mulVecLin_apply, sectionMatrix_def]
  ext i
  fin_cases i
  · rw [sectionIdealPresentation_eq, map_sub, map_smul, map_smul,
      sectionDualGenerator_coordX_sub, sectionDualGenerator_coordY_sub]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

private theorem span_signed_sectionDual_eq_top :
    Submodule.span R (Set.range ![-ε, -(J).subtype]) = ⊤ := by
  rw [← Fintype.range_linearCombination, LinearMap.range_eq_top]
  intro h
  obtain ⟨z, rfl⟩ := sectionDualPresentation_surjective γ δ s t h
  refine ⟨![z 1, -z 0], ?_⟩
  simp [Fintype.linearCombination_apply, Fin.sum_univ_two, sectionDualPresentation_def,
    sub_eq_add_neg, add_comm]

private theorem adjugate_row_smul_sectionDual (i : Fin 2) :
    ∑ j, (Ψ) i j • ![-ε, -(J).subtype] j = 0 := by
  apply sectionDual_ext γ δ s t
  rw [sectionMatrix_def, BinaryQuadraticForm.adjugate_sectionMatrix]
  fin_cases i <;> simp [Fin.sum_univ_two]
  · ring
  · linear_combination -coordX_sub_mul_add_coordY_sub_mul_eq_zero γ δ s t

private theorem span_sectionIdeal_eq_top :
    Submodule.span R (Set.range ![dJ, cJ]) = ⊤ := by
  rw [← Fintype.range_linearCombination, LinearMap.range_eq_top]
  intro j
  obtain ⟨z, rfl⟩ := sectionIdealPresentation_surjective γ δ s t j
  refine ⟨![-z 1, z 0], ?_⟩
  apply Subtype.ext
  simp [Fintype.linearCombination_apply, Fin.sum_univ_two]
  ring

private theorem sectionMatrix_row_smul_sectionIdeal (i : Fin 2) :
    ∑ j, (Φ) i j • ![dJ, cJ] j = 0 := by
  apply Subtype.ext
  fin_cases i <;> simp [sectionMatrix_def, Fin.sum_univ_two]
  · linear_combination coordX_sub_mul_add_coordY_sub_mul_eq_zero γ δ s t
  · ring

variable (M : Type*) [AddCommGroup M] [Module A M]

/-- Evaluation against the actual section dual is bijective with arbitrary coefficients. -/
theorem bijective_tensorPairing_sectionIdeal :
    Function.Bijective ((Module.Dual.eval R J).tensorPairing A M) := by
  refine LinearMap.bijective_tensorPairing_of_exact _ (sectionIdealPresentation γ δ s t)
    (sectionIdealPresentation_surjective γ δ s t) ((Ψ).mulVecLin.restrictScalars A)
    (exact_adjugate_sectionIdealPresentation γ δ s t).apply_apply_eq_zero _
    (span_signed_sectionDual_eq_top γ δ s t) Φ Ψ ?_ (adjugate_row_smul_sectionDual γ δ s t)
    (exact_rTensor_adjugate_sectionMatrix γ δ s t M)
    (exact_rTensor_sectionMatrix_adjugate γ δ s t M)
  intro z i
  rw [sectionMatrix_mulVecLin, Module.Dual.eval_apply]
  fin_cases i <;> simp

/-- The canonical map from the tensor of the section dual to coefficient-valued forms
on the ideal is bijective. -/
theorem bijective_tensorPairing_sectionDual :
    Function.Bijective ((LinearMap.id : D →ₗ[R] D).tensorPairing A M) := by
  refine LinearMap.bijective_tensorPairing_of_exact _ (sectionDualPresentation γ δ s t)
    (sectionDualPresentation_surjective γ δ s t) ((Φ).mulVecLin.restrictScalars A)
    (exact_sectionMatrix_sectionDualPresentation γ δ s t).apply_apply_eq_zero _
    (span_sectionIdeal_eq_top γ δ s t) Ψ Φ ?_ (sectionMatrix_row_smul_sectionIdeal γ δ s t)
    (exact_rTensor_sectionMatrix_adjugate γ δ s t M)
    (exact_rTensor_adjugate_sectionMatrix γ δ s t M)
  intro z i
  rw [adjugate_sectionMatrix_mulVecLin, LinearMap.id_apply]
  fin_cases i <;> simp

/-- The section ideal is reflexive over the pointed node ring, including for
degenerate quadratic forms. The inverse of `Module.evalEquiv R J` evaluates at
the inclusion, by `Module.apply_evalEquiv_symm_apply`. -/
instance instIsReflexiveSectionIdeal : Module.IsReflexive R J :=
  ⟨LinearMap.bijective_of_bijective_tensorPairing A (Module.Dual.eval R J)
    (bijective_tensorPairing_sectionIdeal γ δ s t A)⟩

/-- Every element of the bidual takes the inclusion to an element of the section ideal. -/
theorem bidual_apply_subtype_mem_sectionIdeal (F : Module.Dual R D) :
    F (J).subtype ∈ J := by
  rw [← Module.apply_evalEquiv_symm_apply R J (J).subtype F]
  exact Subtype.property _

/-- Coefficient-valued biduality for the section ideal. The comparison sends
`j ⊗ m` to the map `h ↦ h(j) ⊗ m`. -/
def sectionBidualTensorEquiv : J ⊗[A] M ≃ₗ[R] (D →ₗ[R] R ⊗[A] M) :=
  LinearEquiv.ofBijective _ (bijective_tensorPairing_sectionIdeal γ δ s t M)

@[simp]
theorem sectionBidualTensorEquiv_toLinearMap :
    (sectionBidualTensorEquiv γ δ s t M).toLinearMap =
      (Module.Dual.eval R J).tensorPairing A M := (rfl)

@[simp]
theorem sectionBidualTensorEquiv_apply (z : J ⊗[A] M) :
    sectionBidualTensorEquiv γ δ s t M z = (Module.Dual.eval R J).tensorPairing A M z := (rfl)

@[simp]
theorem sectionBidualTensorEquiv_symm_tensorPairing (z : J ⊗[A] M) :
    (sectionBidualTensorEquiv γ δ s t M).symm ((Module.Dual.eval R J).tensorPairing A M z) =
      z :=
  (sectionBidualTensorEquiv γ δ s t M).symm_apply_apply z

@[simp]
theorem tensorPairing_sectionBidualTensorEquiv_symm (F : D →ₗ[R] R ⊗[A] M) :
    (Module.Dual.eval R J).tensorPairing A M
      ((sectionBidualTensorEquiv γ δ s t M).symm F) = F := by
  rw [← sectionBidualTensorEquiv_apply, LinearEquiv.apply_symm_apply]

/-- The pure evaluation formula uniquely determines the bidual comparison. -/
theorem eq_sectionBidualTensorEquiv_iff (e : J ⊗[A] M ≃ₗ[R] (D →ₗ[R] R ⊗[A] M)) :
    e = sectionBidualTensorEquiv γ δ s t M ↔
      ∀ j m h, e (j ⊗ₜ[A] m) h = h j ⊗ₜ[A] m := by
  rw [← LinearEquiv.toLinearMap_injective.eq_iff, sectionBidualTensorEquiv_toLinearMap]
  exact LinearMap.eq_tensorPairing_iff A (Module.Dual.eval R J) e.toLinearMap

/-- Coefficient exchange for the dual of the ideal. A tensor `h ⊗ m` corresponds
to the form `j ↦ h(j) ⊗ m`. -/
def sectionDualTensorEquiv : D ⊗[A] M ≃ₗ[R] (J →ₗ[R] R ⊗[A] M) :=
  LinearEquiv.ofBijective _ (bijective_tensorPairing_sectionDual γ δ s t M)

@[simp]
theorem sectionDualTensorEquiv_toLinearMap :
    (sectionDualTensorEquiv γ δ s t M).toLinearMap =
      (LinearMap.id : D →ₗ[R] D).tensorPairing A M := (rfl)

@[simp]
theorem sectionDualTensorEquiv_apply (z : D ⊗[A] M) :
    sectionDualTensorEquiv γ δ s t M z =
      (LinearMap.id : D →ₗ[R] D).tensorPairing A M z := (rfl)

@[simp]
theorem sectionDualTensorEquiv_symm_tensorPairing (z : D ⊗[A] M) :
    (sectionDualTensorEquiv γ δ s t M).symm
      ((LinearMap.id : D →ₗ[R] D).tensorPairing A M z) = z :=
  (sectionDualTensorEquiv γ δ s t M).symm_apply_apply z

@[simp]
theorem tensorPairing_sectionDualTensorEquiv_symm (F : J →ₗ[R] R ⊗[A] M) :
    (LinearMap.id : D →ₗ[R] D).tensorPairing A M
      ((sectionDualTensorEquiv γ δ s t M).symm F) = F := by
  rw [← sectionDualTensorEquiv_apply, LinearEquiv.apply_symm_apply]

/-- The pure tensor formula uniquely determines coefficient exchange for the ideal. -/
theorem eq_sectionDualTensorEquiv_iff (e : D ⊗[A] M ≃ₗ[R] (J →ₗ[R] R ⊗[A] M)) :
    e = sectionDualTensorEquiv γ δ s t M ↔
      ∀ h m j, e (h ⊗ₜ[A] m) j = h j ⊗ₜ[A] m := by
  rw [← LinearEquiv.toLinearMap_injective.eq_iff, sectionDualTensorEquiv_toLinearMap]
  exact LinearMap.eq_tensorPairing_iff A (LinearMap.id : D →ₗ[R] D) e.toLinearMap

/-- Coefficient exchange for forms on the dual `D`. Its source is the tensor of
the actual double dual, identified with the ideal by inverse evaluation. -/
def sectionDualExchangeEquiv : Module.Dual R D ⊗[A] M ≃ₗ[R] (D →ₗ[R] R ⊗[A] M) :=
  (AlgebraTensorModule.congr (Module.evalEquiv R J).symm (LinearEquiv.refl A M)).trans
    (sectionBidualTensorEquiv γ δ s t M)

/-- This exchange is the canonical pairing of the double dual with the dual. -/
@[simp]
theorem sectionDualExchangeEquiv_toLinearMap :
    (sectionDualExchangeEquiv γ δ s t M).toLinearMap =
      (LinearMap.id : Module.Dual R D →ₗ[R] Module.Dual R D).tensorPairing A M := by
  apply (LinearMap.eq_tensorPairing_iff A _ _).mpr
  intro F m h
  simp [sectionDualExchangeEquiv]

@[simp]
theorem sectionDualExchangeEquiv_apply (z : Module.Dual R D ⊗[A] M) :
    sectionDualExchangeEquiv γ δ s t M z =
      (LinearMap.id : Module.Dual R D →ₗ[R] Module.Dual R D).tensorPairing A M z :=
  LinearMap.congr_fun (sectionDualExchangeEquiv_toLinearMap γ δ s t M) z

@[simp]
theorem sectionDualExchangeEquiv_symm_tensorPairing (z : Module.Dual R D ⊗[A] M) :
    (sectionDualExchangeEquiv γ δ s t M).symm
      ((LinearMap.id : Module.Dual R D →ₗ[R] Module.Dual R D).tensorPairing A M z) = z := by
  rw [← sectionDualExchangeEquiv_apply, LinearEquiv.symm_apply_apply]

@[simp]
theorem tensorPairing_sectionDualExchangeEquiv_symm (F : D →ₗ[R] R ⊗[A] M) :
    (LinearMap.id : Module.Dual R D →ₗ[R] Module.Dual R D).tensorPairing A M
      ((sectionDualExchangeEquiv γ δ s t M).symm F) = F := by
  rw [← sectionDualExchangeEquiv_apply, LinearEquiv.apply_symm_apply]

/-- The pure tensor formula uniquely determines coefficient exchange for the dual. -/
theorem eq_sectionDualExchangeEquiv_iff
    (e : Module.Dual R D ⊗[A] M ≃ₗ[R] (D →ₗ[R] R ⊗[A] M)) :
    e = sectionDualExchangeEquiv γ δ s t M ↔
      ∀ F m h, e (F ⊗ₜ[A] m) h = F h ⊗ₜ[A] m := by
  rw [← LinearEquiv.toLinearMap_injective.eq_iff, sectionDualExchangeEquiv_toLinearMap]
  exact LinearMap.eq_tensorPairing_iff A _ e.toLinearMap

/-- Evaluation followed by coefficient exchange is coefficient-valued biduality. -/
theorem sectionDualExchangeEquiv_rTensor_eval (z : J ⊗[A] M) :
    sectionDualExchangeEquiv γ δ s t M
      (AlgebraTensorModule.rTensor A M (Module.Dual.eval R J) z) =
      sectionBidualTensorEquiv γ δ s t M z := by
  induction z with
  | tmul =>
    ext
    simp
  | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]

end TauCeti.PointedNodeRing
