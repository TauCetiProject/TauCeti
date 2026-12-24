/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.Algebra.Module.Torsion.Map
public import TauCeti.RingTheory.QuotSMulTop
import TauCeti.Algebra.Module.FinitePresentation
import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.Flat.Hom

/-!
# Ideal torsion in a flat tensor product

For a flat module `P` and a finitely generated ideal `I`, taking the elements killed by
`I` in `P ⊗ Q` amounts to tensoring `Q[I]` with the reduction of `P` over `R ⧸ I`.
This computes residual socles when `I` is the maximal ideal of a local ring.

We use `TensorProduct.lTensorHomToHomLTensor_bijective` with source `R ⧸ I` and
`Ideal.quotientLinearMapEquivTorsionBySet` to evaluate at one. This is the cyclic case
of the comparison in M. Emerton, *Local-global compatibility in the p-adic Langlands
programme for GL₂/ℚ*, draft of 23 March 2011, Lemma B.6.
-/

public section

open Submodule TensorProduct

namespace Ideal

variable {R : Type*} [CommRing R] {I : Ideal R} (hI : I.FG)
  (P Q : Type*) [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
  [Module.Flat R P]

/-- Tensoring with a flat module commutes with taking the submodule killed by a
finitely generated ideal. The left tensor factor can be reduced modulo the ideal. -/
noncomputable def FG.tensorTorsionBySetEquiv :
    (P ⧸ I • (⊤ : Submodule R P)) ⊗[R ⧸ I] torsionBySet R Q I ≃ₗ[R ⧸ I]
      torsionBySet R (P ⊗[R] Q) I := by
  have : Module.FinitePresentation R (R ⧸ I) :=
    Module.FinitePresentation.quotient hI
  let e := LinearEquiv.ofBijective _ (quotient_tensor_bijective (M := P) I
    (N := torsionBySet R Q I) fun r hr x ↦
      torsionBySet_isTorsionBySet _ (x := x) (a := ⟨r, hr⟩))
  exact (quotientScalarEquiv I _ _ ≪≫ₗ e.symm ≪≫ₗ
    (I.quotientLinearMapEquivTorsionBySet Q).symm.lTensor P ≪≫ₗ
    LinearEquiv.ofBijective _ (lTensorHomToHomLTensor_bijective (R ⧸ I) P Q) ≪≫ₗ
    I.quotientLinearMapEquivTorsionBySet (P ⊗[R] Q)).extendScalarsOfSurjective
      Ideal.Quotient.mk_surjective

variable {P Q}

/-- On pure tensors the comparison simply includes the torsion vector. -/
@[simp]
theorem FG.coe_tensorTorsionBySetEquiv_mk_tmul (p : P) (q : torsionBySet R Q I) :
    (hI.tensorTorsionBySetEquiv P Q (Submodule.Quotient.mk p ⊗ₜ[R ⧸ I] q) : P ⊗[R] Q) =
      p ⊗ₜ[R] (q : Q) := by
  have he := (I.quotientLinearMapEquivTorsionBySet Q).apply_symm_apply q
  rw [← Subtype.val_inj, coe_quotientLinearMapEquivTorsionBySet_apply] at he
  simp only [FG.tensorTorsionBySetEquiv, LinearEquiv.extendScalarsOfSurjective_apply,
    LinearEquiv.trans_apply, quotientScalarEquiv_tmul,
    Submodule.mkQ_rTensor_ofBijective_symm_mk_tmul]
  simp [lTensorHomToHomLTensor_apply, he]

/-- The ideal-torsion comparison commutes with maps in both tensor factors. -/
theorem FG.tensorTorsionBySetEquiv_map
    {P' Q' : Type*} [AddCommGroup P'] [Module R P'] [AddCommGroup Q'] [Module R Q']
    [Module.Flat R P'] (f : P →ₗ[R] P') (g : Q →ₗ[R] Q')
    (x : (P ⧸ I • (⊤ : Submodule R P)) ⊗[R ⧸ I] torsionBySet R Q I) :
    hI.tensorTorsionBySetEquiv P' Q' (TensorProduct.map (I.mapQSMulTop f) (g.torsionByIdeal I) x) =
      (TensorProduct.map f g).torsionByIdeal I (hI.tensorTorsionBySetEquiv P Q x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul p q =>
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ p
    apply Subtype.ext
    simp only [TensorProduct.map_tmul, Ideal.mapQSMulTop_mk, LinearMap.coe_torsionByIdeal_apply,
      FG.coe_tensorTorsionBySetEquiv_mk_tmul]

end Ideal
