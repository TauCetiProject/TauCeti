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
import TauCeti.RingTheory.Etale.AdjoinRoot

/-!
# Simultaneous roots over a finite étale algebra

A finite family of monic separable polynomials of positive degree has simultaneous roots
over a single faithfully flat finite étale algebra. This lets us solve all the equations
of a family without passing to a tower of extensions.

The common algebra is the indexed tensor product of the individual root algebras,
using `TauCeti.Algebra.Etale.piTensorProduct` and `Basis.piTensorProduct`.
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

end TauCeti
