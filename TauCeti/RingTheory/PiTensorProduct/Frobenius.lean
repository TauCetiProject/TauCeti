/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import TauCeti.RingTheory.PiTensorProduct.Map

/-!
# The Frobenius of an indexed tensor product over a finite field

Let `k` be a finite field with `q` elements and `(A i)` a finite family of commutative `k`-algebras.
The Frobenius `x ↦ x ^ q` of the tensor product `⨂[k] i, A i` is the tensor product of the
Frobenius endomorphisms of the factors. It factors through the **partial Frobenius** at every `i`,
the tensor product of the Frobenius of `A i` and the identities of the other factors. Hence the
partial Frobenius endomorphisms of a reduced tensor product are injective.

## Main results

* `PiTensorProduct.mapAlgHom_frobeniusAlgHom`: the tensor product of the Frobenius endomorphisms of
  the factors is the Frobenius of the tensor product.
* `PiTensorProduct.mapAlgHom_mulSingle_frobeniusAlgHom_injective`: the partial Frobenius
  endomorphisms of a reduced tensor product are injective.
-/

public section

open scoped TensorProduct

namespace PiTensorProduct

variable {k ι : Type*} [Field k] [Fintype k] [Finite ι] {A : ι → Type*} [∀ i, CommRing (A i)]
  [∀ i, Algebra k (A i)]

variable (k A) in
/-- The tensor product of the Frobenius endomorphisms of the factors is the Frobenius endomorphism
of the tensor product. -/
@[simp]
theorem mapAlgHom_frobeniusAlgHom :
    mapAlgHom (fun i ↦ FiniteField.frobeniusAlgHom k (A i)) =
      FiniteField.frobeniusAlgHom k (⨂[k] i, A i) := by
  classical
  exact PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun x ↦ by
    simp only [AlgHom.comp_apply, mapAlgHom_singleAlgHom, FiniteField.coe_frobeniusAlgHom, map_pow]

/-- The partial Frobenius at `i` of a reduced tensor product, which is the Frobenius on the `i`-th
factor and the identity on the other factors, is injective. -/
theorem mapAlgHom_mulSingle_frobeniusAlgHom_injective [DecidableEq ι] [IsReduced (⨂[k] i, A i)]
    (i : ι) : Function.Injective
      (mapAlgHom (Pi.mulSingle i (FiniteField.frobeniusAlgHom k (A i)) : ∀ j, A j →ₐ[k] A j)) := by
  -- Composing with the Frobenius of the other factors gives the Frobenius of the tensor product.
  let g : ∀ j, A j →ₐ[k] A j :=
    Function.update (fun j ↦ FiniteField.frobeniusAlgHom k (A j)) i (AlgHom.id k (A i))
  have hg (j : ι) : (g j).comp ((Pi.mulSingle i (FiniteField.frobeniusAlgHom k (A i)) :
      ∀ j, A j →ₐ[k] A j) j) = FiniteField.frobeniusAlgHom k (A j) := by
    rcases eq_or_ne j i with rfl | hj
    · ext; simp [g]
    · ext; simp [g, hj]
  refine (injective_iff_map_eq_zero _).2 fun t ht ↦ ?_
  have h := mapAlgHom_mapAlgHom g (Pi.mulSingle i (FiniteField.frobeniusAlgHom k (A i))) t
  simp only [hg, mapAlgHom_frobeniusAlgHom, FiniteField.frobeniusAlgHom_apply, ht, map_zero] at h
  exact eq_zero_of_pow_eq_zero h.symm

end PiTensorProduct
