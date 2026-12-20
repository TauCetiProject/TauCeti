/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.TensorProduct.MvPolynomial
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
    have hle : (LinearMap.ker f).baseChange S ≤
        ((I.map (map (algebraMap R S))).restrictScalars S).comap
          (algebraTensorAlgEquiv R S).toLinearMap := by
      rw [Submodule.baseChange_le_iff_le_comap]
      intro q hq
      simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgEquiv.toLinearMap_apply]
      rw [TensorProduct.mk_apply, algebraTensorAlgEquiv_tmul, one_smul]
      exact Ideal.mem_map_of_mem _ ((hI _).mpr (LinearMap.mem_ker.mp hq))
    exact hle hx

end MvPolynomial
