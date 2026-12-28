/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.Algebra.Polynomial.Comp.Affine

/-!
# Affine substitution in polynomial quotient algebras

Mathlib's `Polynomial.algEquivCMulXAddC` and `Ideal.quotientEquivAlg` identify the quotients
by the original and the normalized transformed equations for an affine change with unit slope.
-/

public section

noncomputable section

open scoped Polynomial

namespace Polynomial

open AdjoinRoot

variable {R : Type*} [CommRing R]

/-- Substitute `u X + b` in the quotient by `p`. The two defining equations differ after
substitution by a constant unit, so they define the same ideal in the new coordinates. -/
def adjoinRootAffineChangeEquiv (p : R[X]) (u : Rˣ) (b : R) :
    AdjoinRoot p ≃ₐ[R] AdjoinRoot (p.affineChange u b) := by
  letI := u.isUnit.invertible
  let e := algEquivCMulXAddC (u : R) b
  refine Ideal.quotientEquivAlg _ _ e ?_
  rw [Ideal.map_span, Set.image_singleton, affineChange_eq_C_mul_comp,
    Ideal.span_singleton_mul_left_unit
      (((u⁻¹).isUnit.pow p.natDegree).map C)]
  simp [e, ← comp_eq_aeval]

/-- Affine substitution acts on a polynomial representative by composition. -/
@[simp] theorem adjoinRootAffineChangeEquiv_mk (p : R[X]) (u : Rˣ) (b : R) (q : R[X]) :
    adjoinRootAffineChangeEquiv p u b (mk p q) =
      mk (p.affineChange u b) (q.comp (C (u : R) * X + C b)) := by
  unfold adjoinRootAffineChangeEquiv mk
  -- The quotient lemma is stated using the quotient coercion.
  erw [Ideal.quotientEquivAlg_mk, algEquivCMulXAddC_apply, ← comp_eq_aeval]

/-- The quotient coordinate maps to the affine expression in the new coordinate. -/
@[simp] theorem adjoinRootAffineChangeEquiv_root (p : R[X]) (u : Rˣ) (b : R) :
    adjoinRootAffineChangeEquiv p u b (root p) =
      (u : R) • root (p.affineChange u b) + algebraMap R _ b := by
  rw [← mk_X, adjoinRootAffineChangeEquiv_mk, X_comp, map_add, ← smul_eq_C_mul, ← smul_mk, mk_X]
  rw [mk_C, AdjoinRoot.algebraMap_eq]

/-- The inverse equivalence substitutes `u⁻¹ (X - b)` in a polynomial representative. -/
@[simp] theorem adjoinRootAffineChangeEquiv_symm_mk (p : R[X]) (u : Rˣ) (b : R) (q : R[X]) :
    (p.adjoinRootAffineChangeEquiv u b).symm (mk (p.affineChange u b) q) =
      mk p (q.comp (C (↑u⁻¹ : R) * (X - C b))) := by
  unfold adjoinRootAffineChangeEquiv mk
  dsimp only
  erw [Ideal.quotientEquivAlg_symm, Ideal.quotientEquivAlg_mk,
    algEquivCMulXAddC_symm_apply, ← comp_eq_aeval, invOf_units]
  rfl

/-- The inverse equivalence subtracts the translation from the old coordinate and
then scales by the inverse slope. -/
@[simp] theorem adjoinRootAffineChangeEquiv_symm_root (p : R[X]) (u : Rˣ) (b : R) :
    (p.adjoinRootAffineChangeEquiv u b).symm (root (p.affineChange u b)) =
      (↑u⁻¹ : R) • (root p - algebraMap R _ b) := by
  rw [← mk_X, adjoinRootAffineChangeEquiv_symm_mk, X_comp, ← smul_eq_C_mul, ← smul_mk,
    map_sub, mk_X, mk_C, AdjoinRoot.algebraMap_eq]

/-- Successive quotient substitutions agree with the composed affine change after
identifying the two resulting defining equations. -/
theorem adjoinRootAffineChangeEquiv_trans (p : R[X]) (u v : Rˣ) (b c : R) :
    ((p.adjoinRootAffineChangeEquiv u b).trans
      ((p.affineChange u b).adjoinRootAffineChangeEquiv v c)).trans
        (algEquivOfEq R _ _ (affineChange_affineChange p u v b c)) =
      p.adjoinRootAffineChangeEquiv (u * v) ((u : R) * c + b) := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply AdjoinRoot.algHom_ext
  simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, adjoinRootAffineChangeEquiv_root,
    map_add, map_smul, AlgEquiv.commutes, algEquivOfEq_root, smul_add, smul_smul]
  simp [Algebra.smul_def, add_assoc]

end Polynomial
