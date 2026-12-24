/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import TauCeti.RingTheory.Etale.PiTensorProduct
import TauCeti.Algebra.Polynomial.Monic
import TauCeti.RingTheory.Etale.AdjoinRoot

/-!
# Simultaneous Artin–Schreier equations

A finite family of equations `xᵢ ^ q - xᵢ = bᵢ` with `q` zero in the base ring has
a solution over a single faithfully flat finite étale algebra. In particular one can solve
an additive Frobenius equation on all entries of a matrix on the same cover.

More generally, monic separable polynomials of positive degree have simultaneous roots
on such a cover. The common algebra is the indexed tensor product of the individual
root algebras, using `TauCeti.Algebra.Etale.piTensorProduct` and
`Basis.piTensorProduct`.
-/

public section

open Polynomial
open scoped TensorProduct

universe u

namespace TauCeti

/-- A finite family of monic separable polynomials of positive degree has simultaneous
roots over a faithfully flat finite étale algebra in the universe of the base ring. -/
theorem exists_faithfullyFlat_finite_etale_forall_aeval_eq_zero {R : Type u} [CommRing R]
    {ι : Type*} [Finite ι] (f : ι → R[X]) (hm : ∀ i, (f i).Monic)
    (hs : ∀ i, (f i).Separable) (hd : ∀ i, 0 < (f i).natDegree) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : Module.FaithfullyFlat R S)
      (_ : Module.Finite R S) (_ : Algebra.Etale R S), ∃ x : ι → S,
        ∀ i, aeval (x i) (f i) = 0 := by
  -- Reindex so the tensor product stays in the universe of R even for a large index type.
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let A := fun j : Fin n ↦ AdjoinRoot (f (e.symm j))
  have (j : Fin n) : Module.Finite R (A j) := (hm (e.symm j)).finite_adjoinRoot
  have (j : Fin n) : Algebra.Etale R (A j) :=
    (hm (e.symm j)).etale_adjoinRoot_iff.mpr (hs _)
  have : Nonempty (∀ j : Fin n, Fin (f (e.symm j)).natDegree) := ⟨fun j ↦ ⟨0, hd _⟩⟩
  let φ := fun j ↦ PiTensorProduct.singleAlgHom (R := R) (A := A) j
  refine ⟨⨂[R] j, A j, inferInstance, inferInstance,
    .of_linearEquiv _ _ (Basis.piTensorProduct fun j : Fin n ↦
      AdjoinRoot.powerBasisAux' (hm (e.symm j))).repr, inferInstance, inferInstance,
    fun i ↦ φ (e i) (AdjoinRoot.root _), fun i ↦ ?_⟩
  simpa only [e.symm_apply_apply] using
    AdjoinRoot.aeval_algHom_eq_zero (f (e.symm (e i))) (φ (e i))

/-- Simultaneously solve finitely many Artin–Schreier equations over a faithfully flat
finite étale algebra. The exponent can be any natural number vanishing in `R`. -/
theorem exists_faithfullyFlat_finite_etale_forall_pow_sub_self_eq {R : Type u} [CommRing R]
    {ι : Type*} [Finite ι] {q : ℕ} (hc : (q : R) = 0) (b : ι → R) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : Module.FaithfullyFlat R S)
      (_ : Module.Finite R S) (_ : Algebra.Etale R S), ∃ x : ι → S,
        ∀ i, x i ^ q - x i = algebraMap R S (b i) := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      b, fun _ ↦ Subsingleton.elim _ _⟩
  by_cases hq0 : q = 0
  · subst q
    exact ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      fun i ↦ 1 - b i, fun i ↦ by simp⟩
  have hq1 : q ≠ 1 := by
    rintro rfl
    simp at hc
  have hq : 1 < q := by omega
  let f := fun i ↦ X ^ q - X - C (b i)
  have hm (i : ι) : (f i).Monic := monic_X_pow_sub_X_sub_C (b i) hq
  have hs (i : ι) : (f i).Separable := by
    simpa [f, sub_eq_add_neg] using
      separable_C_mul_X_pow_add_C_mul_X_add_C (1 : R) (-1) (-b i) hc isUnit_one.neg
  have hd (i : ι) : 0 < (f i).natDegree := by
    rw [natDegree_sub_C, natDegree_X_pow_sub_X hq]
    exact Nat.zero_lt_of_lt hq
  obtain ⟨S, _, _, _, _, _, x, hx⟩ :=
    exists_faithfullyFlat_finite_etale_forall_aeval_eq_zero f hm hs hd
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, x,
    fun i ↦ sub_eq_zero.mp ?_⟩
  simpa [f] using hx i

end TauCeti
