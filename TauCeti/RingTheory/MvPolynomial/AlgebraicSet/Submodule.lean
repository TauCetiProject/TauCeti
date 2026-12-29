/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.AlgebraicSet
public import TauCeti.RingTheory.MvPolynomial.Evaluation.BoundedDegree
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Matrix.StdBasis

/-!
# Polynomial preimages of subspaces

If a map has polynomial coordinates in a finite basis, the preimage of each
subspace is algebraic. A linear functional that vanishes on the subspace
separates each point outside it. A linear constraint on a matrix of polynomial
functions therefore defines an algebraic set.
-/

public section

namespace TauCeti

/-- A linear constraint on a map with polynomial basis coordinates is algebraic. -/
theorem isAlgebraicSet_mem_submodule_of_basis {A σ K M J : Type*} [Field K] [AddCommGroup M]
    [Module K M] [Finite J] {c : A → σ → K} {d : ℕ} (b : Module.Basis J K M) {F : A → M}
    (h : ∀ i, (fun a ↦ b.repr (F a) i) ∈ polynomialsDegLEVia c d) (V : Submodule K M) :
    IsAlgebraicSet c {a | F a ∈ V} := by
  apply isAlgebraicSet_iff.mpr
  intro a ha
  simp only [Set.mem_ofPred_eq] at ha ⊢
  by_contra hn
  obtain ⟨f, hf, hv⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  obtain ⟨p, -, he⟩ := mem_polynomialsDegLEVia_iff.mp
    (linearMap_apply_mem_polynomialsDegLEVia_of_basis b h f)
  apply hf
  rw [← he]
  apply ha
  intro x hx
  rw [he, ← Submodule.mem_bot K, ← hv]
  exact ⟨_, hx, rfl⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open MvPolynomial in
/-- A linear constraint on a matrix of polynomial functions is algebraic. -/
theorem isAlgebraicSet_eval_matrix_mem {A σ K : Type*} [Field K] (c : A → σ → K)
    (P : Matrix ι ι (MvPolynomial σ K)) (V : Submodule K (Matrix ι ι K)) :
    IsAlgebraicSet c {a | (eval (c a)).mapMatrix P ∈ V} := by
  let deg := fun ij : ι × ι ↦ (P ij.1 ij.2).totalDegree
  refine isAlgebraicSet_mem_submodule_of_basis (d := Finset.univ.sup deg)
    (Matrix.stdBasis K ι ι) ?_ V
  rintro ⟨i, j⟩
  simp only [Matrix.stdBasis_repr_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  exact polynomialsDegLEVia_mono c (Finset.le_sup (f := deg) (Finset.mem_univ (i, j)))
    ((P i j).eval_mem_polynomialsDegLEVia c)

end TauCeti
