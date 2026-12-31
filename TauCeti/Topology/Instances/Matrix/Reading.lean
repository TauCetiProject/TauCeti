/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Topology.PiCurry

/-!
# Reading matrices along equivalences of their indices

The homeomorphism `TauCeti.matrixReadingHomeomorph` reads a matrix as a function on pairs of
indices, allowing the rows and columns to be independently relabelled. This identifies the
product topologies on the two coordinate descriptions.
-/

public section

namespace TauCeti

variable {A m m' n n' : Type*} [TopologicalSpace A]

/-- Read a matrix as a function on pairs, relabelling its rows by `e` and its columns by `e'`. -/
def matrixReadingHomeomorph (e : m ≃ m') (e' : n ≃ n') : Matrix m n A ≃ₜ (m' × n' → A) :=
  Matrix.ofHomeomorph.symm.trans
    (piSigmaConstHomeomorph A ((Equiv.sigmaEquivProd m n).trans (e.prodCongr e')))

/-- The inverse reading curries the function and restores the original matrix indices. -/
@[simp]
theorem matrixReadingHomeomorph_symm_apply (e : m ≃ m') (e' : n ≃ n') (x : m' × n' → A) :
    (matrixReadingHomeomorph e e').symm x = Matrix.of fun i j ↦ x (e i, e' j) := by
  rw [matrixReadingHomeomorph, Homeomorph.symm_trans_apply, Homeomorph.symm_symm,
    Matrix.coe_ofHomeomorph]
  ext i j
  simp only [Matrix.of_apply, piSigmaConstHomeomorph_symm_apply, Equiv.trans_apply,
    Equiv.sigmaEquivProd_apply, Equiv.prodCongr_apply, Prod.map_apply]

/-- The entries of the reading are those of the matrix at the corresponding original indices. -/
@[simp]
theorem matrixReadingHomeomorph_apply (e : m ≃ m') (e' : n ≃ n') (x : Matrix m n A) :
    matrixReadingHomeomorph e e' x = fun p ↦ x (e.symm p.1) (e'.symm p.2) := by
  refine (matrixReadingHomeomorph e e').symm.injective ?_
  rw [Homeomorph.symm_apply_apply, matrixReadingHomeomorph_symm_apply]
  ext i j
  simp

end TauCeti
