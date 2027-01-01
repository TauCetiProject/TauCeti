/-
Copyright (c) 2027 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.PolynomialLaw.Mul
public import TauCeti.RingTheory.TensorProduct.Pi
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Multiplicative polynomial laws on a binary product

A multiplicative polynomial law on a product of two algebras is the product of its
restrictions to the two factors, with the other coordinate set to one. The
restriction laws are defined naturally in every scalar extension.

## References

* G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, Lemma 2.2(iii).
-/

public section

noncomputable section

open scoped TensorProduct
open Algebra.TensorProduct (prodRight map_prodRight_symm)

namespace PolynomialLaw

universe u

variable {A : Type u} [CommSemiring A] {B C E : Type*} [Semiring B] [Semiring C]
  [Algebra A B] [Algebra A C]

section Module

variable [AddCommMonoid E] [Module A E]

/-- Restrict a law on a product to the first coordinate, taking the second coordinate to be one. -/
def compInl (f : (B × C) →ₚₗ[A] E) : B →ₚₗ[A] E where
  toFun' S _ _ x := f.toFun' S ((prodRight A A S B C).symm (x, 1))
  isCompat' φ := by
    ext x
    simp only [Function.comp_apply]
    rw [isCompat_apply']
    simp only [AlgHom.rTensor_toLinearMap_apply, map_prodRight_symm, Prod.map, map_one]

/-- Restrict a law on a product to the second coordinate, taking the first coordinate to be one. -/
def compInr (f : (B × C) →ₚₗ[A] E) : C →ₚₗ[A] E where
  toFun' S _ _ y := f.toFun' S ((prodRight A A S B C).symm (1, y))
  isCompat' φ := by
    ext y
    simp only [Function.comp_apply]
    rw [isCompat_apply']
    simp only [AlgHom.rTensor_toLinearMap_apply, map_prodRight_symm, Prod.map, map_one]

variable (f : (B × C) →ₚₗ[A] E)

/-- The first restriction evaluates the original law at `(x, 1)` after scalar extension. -/
@[simp]
theorem toFun_compInl (S : Type*) [CommSemiring S] [Algebra A S] (x : S ⊗[A] B) :
    f.compInl.toFun S x = f.toFun S ((prodRight A A S B C).symm (x, 1)) := by
  obtain ⟨n, φ, y, rfl⟩ := exists_lift x
  rw [← f.compInl.isCompat_apply φ y, ← toFun'_eq_toFun]
  have hy : f.compInl.toFun' _ y = f.toFun' _ ((prodRight A A _ B C).symm (y, 1)) := (rfl)
  rw [hy, toFun'_eq_toFun, f.isCompat_apply]
  simp only [AlgHom.rTensor_toLinearMap_apply, map_prodRight_symm, Prod.map, map_one]

/-- The second restriction evaluates the original law at `(1, y)` after scalar extension. -/
@[simp]
theorem toFun_compInr (S : Type*) [CommSemiring S] [Algebra A S] (y : S ⊗[A] C) :
    f.compInr.toFun S y = f.toFun S ((prodRight A A S B C).symm (1, y)) := by
  obtain ⟨n, φ, x, rfl⟩ := exists_lift y
  rw [← f.compInr.isCompat_apply φ x, ← toFun'_eq_toFun]
  have hx : f.compInr.toFun' _ x = f.toFun' _ ((prodRight A A _ B C).symm (1, x)) := (rfl)
  rw [hx, toFun'_eq_toFun, f.isCompat_apply]
  simp only [AlgHom.rTensor_toLinearMap_apply, map_prodRight_symm, Prod.map, map_one]

/-- The first restriction's ground map inserts one in the second coordinate. -/
@[simp]
theorem ground_compInl (b : B) : f.compInl.ground b = f.ground (b, 1) := by
  have h := f.toFun_compInl A (1 ⊗ₜ[A] b)
  rw [Algebra.TensorProduct.one_def, Algebra.TensorProduct.prodRight_symm_tmul] at h
  simp only [← one_tmul_ground] at h
  have hh := congrArg (TensorProduct.lid A E) h
  simpa only [TensorProduct.lid_tmul, _root_.one_smul] using hh

/-- The second restriction's ground map inserts one in the first coordinate. -/
@[simp]
theorem ground_compInr (c : C) : f.compInr.ground c = f.ground (1, c) := by
  have h := f.toFun_compInr A (1 ⊗ₜ[A] c)
  rw [Algebra.TensorProduct.one_def, Algebra.TensorProduct.prodRight_symm_tmul] at h
  simp only [← one_tmul_ground] at h
  have hh := congrArg (TensorProduct.lid A E) h
  simpa only [TensorProduct.lid_tmul, _root_.one_smul] using hh

end Module

variable [Semiring E] [Algebra A E] {f : (B × C) →ₚₗ[A] E}

namespace IsMultiplicative

/-- Restriction to the first coordinate preserves multiplicativity. -/
theorem compInl (hf : f.IsMultiplicative) : f.compInl.IsMultiplicative where
  toFun'_one S _ _ := by
    rw [toFun'_eq_toFun, toFun_compInl]
    rw [← Prod.one_eq_mk, map_one]
    exact hf.toFun_one S
  toFun'_mul x y := by
    simp only [toFun'_eq_toFun, toFun_compInl, ← hf.toFun_mul, ← map_mul,
      Prod.mk_mul_mk, one_mul]

/-- Restriction to the second coordinate preserves multiplicativity. -/
theorem compInr (hf : f.IsMultiplicative) : f.compInr.IsMultiplicative where
  toFun'_one S _ _ := by
    rw [toFun'_eq_toFun, toFun_compInr]
    rw [← Prod.one_eq_mk, map_one]
    exact hf.toFun_one S
  toFun'_mul x y := by
    simp only [toFun'_eq_toFun, toFun_compInr, ← hf.toFun_mul, ← map_mul,
      Prod.mk_mul_mk, one_mul]

end IsMultiplicative

/-- A law that preserves multiplication after scalar extension is the product of the pullbacks
of its restrictions. -/
theorem eq_compInl_comp_mul_compInr_comp (f : (B × C) →ₚₗ[A] E)
    (hmul : ∀ {S : Type u} [CommSemiring S] [Algebra A S] (x y : S ⊗[A] (B × C)),
      f.toFun S (x * y) = f.toFun S x * f.toFun S y) :
    f = f.compInl.comp (AlgHom.fst A B C).toLinearMap.toPolynomialLaw *
      f.compInr.comp (AlgHom.snd A B C).toLinearMap.toPolynomialLaw := by
  ext S _ _ z
  simp only [toFun'_eq_toFun, mul_toFun, toFun_comp_apply,
    LinearMap.toPolynomialLaw_toFun,
    LinearMap.baseChange_eq_lTensor, AlgHom.lTensor_toLinearMap_apply, toFun_compInl,
    toFun_compInr, ← hmul, ← map_mul]
  simp only [Prod.mk_mul_mk, mul_one, one_mul]
  rw [← Algebra.TensorProduct.prodRight_apply_fst (U := A),
    ← Algebra.TensorProduct.prodRight_apply_snd (U := A), Prod.mk.eta,
    AlgEquiv.symm_apply_apply]

/-- The first restriction of a product of pullbacks recovers the first law when the second
law's ground map takes one to one. -/
@[simp]
theorem compInl_comp_mul_comp_of_ground_one (g : B →ₚₗ[A] E) {h : C →ₚₗ[A] E}
    (hh : h.ground 1 = 1) :
    (g.comp (AlgHom.fst A B C).toLinearMap.toPolynomialLaw *
      h.comp (AlgHom.snd A B C).toLinearMap.toPolynomialLaw).compInl = g := by
  ext S _ _ x
  have hone : h.toFun S 1 = 1 := by
    simpa only [Algebra.TensorProduct.one_def, hh] using
      (h.one_tmul_ground (S := S) (1 : C)).symm
  simp only [toFun'_eq_toFun, toFun_compInl, mul_toFun, toFun_comp_apply,
    LinearMap.toPolynomialLaw_toFun, LinearMap.baseChange_eq_lTensor,
    AlgHom.lTensor_toLinearMap_apply, Algebra.TensorProduct.map_fst_prodRight_symm,
    Algebra.TensorProduct.map_snd_prodRight_symm, hone, mul_one]

/-- The second restriction of a product of pullbacks recovers the second law when the first
law's ground map takes one to one. -/
@[simp]
theorem compInr_comp_mul_comp_of_ground_one {g : B →ₚₗ[A] E} (hg : g.ground 1 = 1)
    (h : C →ₚₗ[A] E) :
    (g.comp (AlgHom.fst A B C).toLinearMap.toPolynomialLaw *
      h.comp (AlgHom.snd A B C).toLinearMap.toPolynomialLaw).compInr = h := by
  ext S _ _ y
  have hone : g.toFun S 1 = 1 := by
    simpa only [Algebra.TensorProduct.one_def, hg] using
      (g.one_tmul_ground (S := S) (1 : B)).symm
  simp only [toFun'_eq_toFun, toFun_compInr, mul_toFun, toFun_comp_apply,
    LinearMap.toPolynomialLaw_toFun, LinearMap.baseChange_eq_lTensor,
    AlgHom.lTensor_toLinearMap_apply, Algebra.TensorProduct.map_fst_prodRight_symm,
    Algebra.TensorProduct.map_snd_prodRight_symm, hone, one_mul]

end PolynomialLaw
