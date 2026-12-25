/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.RingTheory.PolynomialIdentity.Basic
public import TauCeti.RingTheory.PolynomialIdentity.MultilinearPolynomial
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import TauCeti.Algebra.FreeAlgebra
import TauCeti.LinearAlgebra.TensorProduct.Submodule

/-!
# Multilinear identities under extension of scalars

Let `A → B` be a map of commutative rings. A multilinear polynomial identity of an `A`-algebra `R`
is still an identity after extension of scalars to `B`
(`FreeAlgebra.IsPolynomialIdentity.multilinearPolynomial_tensorProduct`), because its evaluation in
`B ⊗[A] R` is a `B`-multilinear function which vanishes on the image of `R`. The same holds for any
`B`-algebra which is spanned over `B` by the image of `R`
(`FreeAlgebra.IsPolynomialIdentity.multilinearPolynomial_of_span`).

Multilinearity is essential: `x² - x` is an identity of the field with two elements, but not of any
larger field.
-/

public section

open Equiv FreeAlgebra TauCeti
open scoped TensorProduct

namespace FreeAlgebra.IsPolynomialIdentity

variable {A B R S : Type*} [CommRing A] [CommRing B] [Algebra A B] [Ring R] [Algebra A R]
  [Ring S] [Algebra A S] [Algebra B S] [IsScalarTower A B S] {n : ℕ} {α : Perm (Fin n) → A}

/-- A multilinear identity of an `A`-algebra `R` is an identity of every `B`-algebra `S` which is
spanned over `B` by the image of `R`. The coefficients of the identity of `S` are the images in `B`
of the coefficients of the identity of `R`. -/
theorem multilinearPolynomial_of_span (h : (multilinearPolynomial α).IsPolynomialIdentity R)
    (φ : R →ₐ[A] S) (hφ : Submodule.span B (Set.range φ) = ⊤) :
    (multilinearPolynomial (algebraMap A B ∘ α)).IsPolynomialIdentity S := by
  -- The evaluation in `S` is `B`-multilinear, so it is enough to evaluate at elements of `R`.
  have h0 : (∑ σ : Perm (Fin n), (algebraMap A B ∘ α) σ •
      (MultilinearMap.mkPiAlgebraFin B n S).domDomCongr σ) = 0 := by
    refine MultilinearMap.ext_of_span_eq_top (g := fun _ ↦ φ) (fun _ ↦ hφ) fun x ↦ ?_
    refine (congrFun (lift_multilinearPolynomial_eq_sum_domDomCongr S _) _).symm.trans ?_
    rw [lift_multilinearPolynomial]
    simpa [lift_multilinearPolynomial, map_list_prod, List.map_ofFn, Function.comp_def] using
      congrArg φ (h.lift_eq_zero x)
  refine isPolynomialIdentity_iff.2 fun y ↦ ?_
  exact (congrFun (lift_multilinearPolynomial_eq_sum_domDomCongr S _) y).trans congr($h0 y)

variable (B) in
/-- **Multilinear identities are stable under extension of scalars.** If the multilinear polynomial
with coefficients `α` is an identity of the `A`-algebra `R`, then the multilinear polynomial whose
coefficients are the images of `α` in `B` is an identity of `B ⊗[A] R`. -/
theorem multilinearPolynomial_tensorProduct
    (h : (multilinearPolynomial α).IsPolynomialIdentity R) :
    (multilinearPolynomial (algebraMap A B ∘ α)).IsPolynomialIdentity (B ⊗[A] R) :=
  h.multilinearPolynomial_of_span Algebra.TensorProduct.includeRight <|
    span_one_tmul_eq_top (A := B) (X := (id : R → R)) (by simp)

end FreeAlgebra.IsPolynomialIdentity
