/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Continuity of Lagrange interpolation

Using Mathlib's `Lagrange.basis`, `Lagrange.eval_basis_self_of_ne` normalizes the basis
polynomial at its chosen node, and `Lagrange.continuousOn_aeval_basis` treats polynomial
evaluation as the nodes move.
-/

public section

open Polynomial

namespace Lagrange

/-- The Lagrange basis polynomial evaluates to `1` at the chosen node if that node is
separated from all other nodes in `s`. The other nodes may coincide. -/
theorem eval_basis_self_of_ne {ι K : Type*} [DecidableEq ι] [Field K] {s : Finset ι}
    {v : ι → K} {i : ι} (hsep : ∀ j ∈ s.erase i, v i ≠ v j) :
    (Lagrange.basis s v i).eval (v i) = 1 := by
  rw [Lagrange.basis, eval_prod]
  exact Finset.prod_eq_one fun j hj => eval_basisDivisor_left_of_ne (hsep j hj)

/-- Evaluation of a moving Lagrange basis polynomial is continuous wherever the
chosen node is separated from the other nodes. The other nodes may coincide, and the
target algebra need not be commutative. -/
theorem continuousOn_aeval_basis {X ι K A : Type*} [TopologicalSpace X] [DecidableEq ι]
    [Field K] [TopologicalSpace K] [IsTopologicalDivisionRing K]
    [Ring A] [Algebra K A] [TopologicalSpace A] [ContinuousSub A] [ContinuousMul A]
    [ContinuousSMul K A] {t : Set X} {s : Finset ι} (i : ι)
    {a : X → A} {v : X → ι → K} (ha : ContinuousOn a t)
    (hi : ContinuousOn (fun x => v x i) t)
    (hv : ∀ j ∈ s.erase i, ContinuousOn (fun x => v x j) t)
    (hsep : ∀ x ∈ t, ∀ j ∈ s.erase i, v x i ≠ v x j) :
    ContinuousOn (fun x => aeval (a x) (Lagrange.basis s (v x) i)) t := by
  refine (continuousOn_list_prod (s.erase i).toList
    (f := fun j x => aeval (a x) (basisDivisor (v x i) (v x j))) ?_).congr ?_
  · intro j hj
    have hjs : j ∈ s.erase i := Finset.mem_toList.mp hj
    simp only [basisDivisor, map_mul, map_sub, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact ((hi.sub (hv j hjs)).inv₀ fun x hx => sub_ne_zero.mpr (hsep x hx j hjs)).smul
      (ha.sub ((hv j hjs).smul continuousOn_const))
  · intro x _
    simp only [Lagrange.basis, ← Finset.prod_map_toList, map_list_prod, List.map_map,
      Function.comp_def]


end Lagrange
