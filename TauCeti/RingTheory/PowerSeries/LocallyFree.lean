/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.Module.FinitePresentation
import TauCeti.Algebra.Module.Projective.Reduction.Basic
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Jacobson
import TauCeti.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Finite projective modules over a power series ring are locally free

Let `A` be a commutative ring and `P` a finite projective module over `A⟦X⟧`. Then `P` is free
locally on `Spec A`: there are `f₁, …, f_r` generating the unit ideal of `A` such that each base
change `A_{f_i}⟦X⟧ ⊗[A⟦X⟧] P` is free (`PowerSeries.exists_finset_span_eq_top_free_tensorProduct`).
No hypothesis on `A` is needed; nonreduced and non-Noetherian rings are allowed.

The reduction `A ⊗[A⟦X⟧] P = P ⧸ X P` is a finite projective `A`-module, hence free after inverting
suitable `f_i` (`Module.exists_finset_span_eq_top_free_tensor_away`). Its localization at `f_i` is
the reduction modulo `X` of `A_{f_i}⟦X⟧ ⊗[A⟦X⟧] P`, and `X` lies in the Jacobson radical of
`A_{f_i}⟦X⟧` (`PowerSeries.mem_jacobson_iff`), so a basis of the reduction lifts
(`Module.free_tensorProduct_of_ker_le_jacobson`).

This is the input for showing that every lattice in `A⸨X⸩ⁿ`, a point of the loop Grassmannian of
`GL_n`, is locally on `Spec A` a translate of the standard lattice
(`TauCeti.ProjectiveLattice.exists_finset_span_eq_top_GL_smul_standard_eq_baseChange`).

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §1.1.
-/

public section

open scoped PowerSeries TensorProduct

namespace PowerSeries

variable {A : Type*} [CommRing A]

/-- **Finite projective modules over `A⟦X⟧` are free locally on `Spec A`.** For a finite projective
`A⟦X⟧`-module `P` there are finitely many `f_i ∈ A` generating the unit ideal such that each base
change `A_{f_i}⟦X⟧ ⊗[A⟦X⟧] P` is free over `A_{f_i}⟦X⟧`. -/
theorem exists_finset_span_eq_top_free_tensorProduct (P : Type*) [AddCommGroup P]
    [Module A⟦X⟧ P] [Module.Finite A⟦X⟧ P] [Module.Projective A⟦X⟧ P] :
    ∃ s : Finset A, Ideal.span (s : Set A) = ⊤ ∧ ∀ f ∈ s,
      Module.Free (Localization.Away f)⟦X⟧ ((Localization.Away f)⟦X⟧ ⊗[A⟦X⟧] P) := by
  let : Algebra A⟦X⟧ A := PowerSeries.constantCoeff.toAlgebra
  have := Module.finitePresentation_of_projective A (A ⊗[A⟦X⟧] P)
  obtain ⟨s, hs, hfree⟩ := Module.exists_finset_span_eq_top_free_tensor_away (R := A) (A ⊗[A⟦X⟧] P)
  refine ⟨s, hs, fun f hf ↦ ?_⟩
  let A' := Localization.Away f
  have := hfree f hf
  let : Algebra A'⟦X⟧ A' := PowerSeries.constantCoeff.toAlgebra
  have := IsScalarTower.of_algebraMap_eq' (R := A⟦X⟧) (S := A'⟦X⟧) (A := A') <| RingHom.ext fun p ↦
    by simp [RingHom.algebraMap_toAlgebra, IsScalarTower.algebraMap_apply A⟦X⟧ A A']
  -- The base change of `P` to `A' = A'⟦X⟧ ⧸ (X)` is the localization of its reduction.
  have : Module.Free A' (A' ⊗[A⟦X⟧] P) :=
    .of_equiv (TensorProduct.AlgebraTensorModule.cancelBaseChange A⟦X⟧ A A' A' P)
  refine Module.free_tensorProduct_of_ker_le_jacobson
    PowerSeries.constantCoeff_surj fun p hp ↦ PowerSeries.mem_jacobson_iff.mpr ?_
  rw [RingHom.mem_ker, RingHom.algebraMap_toAlgebra] at hp
  rw [hp]
  exact zero_mem _

end PowerSeries
