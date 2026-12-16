/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic

/-!
# Scalar extension of polynomial ideals defined by linear equations

Suppose a polynomial ideal is the common kernel of a family of linear
equations in the coefficients. After a projective extension of scalars the
same equations define the extended ideal. The family of equations can be
infinite, as in the coefficient equations for a formal power series.
-/

public section

open TensorProduct

namespace MvPolynomial

variable {R S σ δ : Type*} [CommRing R] [CommRing S] [Algebra R S]
  (f : MvPolynomial σ R →ₗ[R] (δ → R)) (g : MvPolynomial σ S →ₗ[S] (δ → S))
  (h : ∀ p i, g (map (algebraMap R S) p) i = algebraMap R S (f p i))
include h

private theorem apply_algebraTensorAlgEquiv_eq (x : S ⊗[R] MvPolynomial σ R) (i : δ) :
    g (algebraTensorAlgEquiv R S x) i =
      TensorProduct.rid R S (piRightHom R S S (fun _ : δ ↦ R) (f.baseChange S x) i) := by
  induction x using TensorProduct.inductionOn with
  | tmul s p =>
    rw [algebraTensorAlgEquiv_tmul, map_smul, Pi.smul_apply, h, LinearMap.baseChange_tmul,
      piRightHom_tmul, TensorProduct.rid_tmul, smul_eq_mul, Algebra.smul_def, mul_comm]
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, hx, hy]

/-- Under a projective scalar extension, the ideal cut out by a possibly infinite
family of linear coefficient equations `f` extends to the ideal cut out by the
scalar extensions `g` of those same equations, with compatibility given by `h`. -/
theorem map_ideal_of_linear_equations [Module.Projective R S]
    {I : Ideal (MvPolynomial σ R)} {J : Ideal (MvPolynomial σ S)}
    (hI : ∀ p, p ∈ I ↔ f p = 0) (hJ : ∀ p, p ∈ J ↔ g p = 0) :
    I.map (map (algebraMap R S)) = J := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro p hp
    rw [Ideal.mem_comap, hJ]
    ext i
    simp only [h, (hI _).mp hp, Pi.zero_apply, map_zero]
  · intro p hp
    obtain ⟨x, rfl⟩ := (algebraTensorAlgEquiv R S).surjective p
    have hx : x ∈ (LinearMap.ker f).baseChange S := by
      rw [← LinearMap.ker_baseChange, LinearMap.mem_ker]
      apply piRightHom_injective (R := R) (M := fun _ : δ ↦ R) S
      ext i
      apply (TensorProduct.rid R S).injective
      rw [← apply_algebraTensorAlgEquiv_eq f g h, (hJ _).mp hp]
      simp only [map_zero, Pi.zero_apply]
    clear hp
    rw [Submodule.baseChange_eq_span] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨q, hq, rfl⟩ := hy
      rw [TensorProduct.mk_apply, algebraTensorAlgEquiv_tmul, one_smul]
      exact Ideal.mem_map_of_mem _ ((hI _).mpr hq)
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul s x _ hx =>
      rw [map_smul, Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ hx

end MvPolynomial
