/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Dimension.Finite
public import TauCeti.RingTheory.Semisimple.DoubleCentralizer

/-!
# Simple modules of algebras with a uniform algebraic degree bound

Let `R` be a `k`-algebra over a field. If every element of `R` is annihilated by a nonzero
polynomial in `k[X]` of degree less than `n`, then a simple `R`-module `V` has rank less than `n`
over its endomorphism division ring `E = End_R(V)`. In particular, `V` is finite over `E` and
the natural action map from `R` to `End_E(V)` is surjective.

The proof uses finite interpolation from Jacobson density to realize the shift on a
linearly independent family. An annihilating polynomial of the shift gives a relation
among that family by applying it to the first vector.

## References

* Gaetan Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, arXiv:0809.0415v2, proof of Lemma 2.14.
-/

public section

open Polynomial

namespace TauCeti

variable {k R V : Type*} [Field k] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module R V] [IsSimpleModule R V]

/-- Let `R` be a `k`-algebra over a field and `V` a simple `R`-module. If every element of `R`
has a nonzero annihilating polynomial in `k[X]` of degree less than `n`, the rank of `V` over
its endomorphism division ring is less than `n`. -/
theorem rank_moduleEnd_lt_of_bounded_algebraicity {n : ℕ}
    (h : ∀ r : R, ∃ f : k[X], f ≠ 0 ∧ f.natDegree < n ∧ aeval r f = 0) :
    Module.rank (Module.End R V) V < n := by
  by_contra! hle
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank hle
  obtain ⟨g, -, hg, -⟩ := h 0
  have hn : 0 < n := (Nat.zero_le g.natDegree).trans_lt hg
  let w (i : Fin n) : V := if hi : i.val + 1 < n then v ⟨i.val + 1, hi⟩ else 0
  obtain ⟨r, hr⟩ := hv.exists_smul_eq w
  have hpow (i : ℕ) (hi : i < n) : r ^ i • v ⟨0, hn⟩ = v ⟨i, hi⟩ := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hprev : i < n := Nat.lt_of_succ_lt hi
      rw [pow_succ', mul_smul, ih hprev]
      simpa only [w, dite_eq_left hi] using hr ⟨i, hprev⟩
  let : Module k V := Module.compHom V (algebraMap k R)
  have := IsScalarTower.of_compHom k R V
  let c : k →+* Module.End R V := algebraMap k (Module.End R V)
  have hc (a : k) (x : V) : c a • x = algebraMap k R a • x := by
    simp only [c, algebraMap_smul]
  obtain ⟨f, hf, hd, heval⟩ := h r
  rw [aeval_eq_sum_range' hd] at heval
  have hsum := congrArg (fun x : R ↦ x • v ⟨0, hn⟩) heval
  rw [Finset.sum_smul, zero_smul, ← Fin.sum_univ_eq_sum_range] at hsum
  have hrel : ∑ i : Fin n, c (f.coeff i) • v i = 0 := calc
    _ = ∑ i : Fin n, (f.coeff i • r ^ (i : ℕ)) • v ⟨0, hn⟩ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hc, Algebra.smul_def, mul_smul, hpow i i.isLt]
    _ = 0 := hsum
  have hcoeff := (Fintype.linearIndependent_iff.mp hv) _ hrel
  apply hf
  ext i
  rw [coeff_zero]
  by_cases hi : i < n
  · exact c.injective ((hcoeff ⟨i, hi⟩).trans c.map_zero.symm)
  · exact coeff_eq_zero_of_natDegree_lt (hd.trans_le (Nat.le_of_not_gt hi))

/-- Let `R` be a `k`-algebra over a field and `V` a simple `R`-module. If every element of `R`
has a nonzero annihilating polynomial in `k[X]` of degree less than `n`, then `V` is finite over
its endomorphism division ring. -/
theorem finite_moduleEnd_of_bounded_algebraicity {n : ℕ}
    (h : ∀ r : R, ∃ f : k[X], f ≠ 0 ∧ f.natDegree < n ∧ aeval r f = 0) :
    Module.Finite (Module.End R V) V :=
  Module.rank_lt_aleph0_iff.mp
    ((rank_moduleEnd_lt_of_bounded_algebraicity (V := V) h).trans Cardinal.natCast_lt_aleph0)

/-- Let `R` be a `k`-algebra over a field and `V` a simple `R`-module. If every element of `R`
has a nonzero annihilating polynomial in `k[X]` of degree less than `n`, the finite dimension
of `V` over its endomorphism division ring is less than `n`. -/
theorem finrank_moduleEnd_lt_of_bounded_algebraicity {n : ℕ}
    (h : ∀ r : R, ∃ f : k[X], f ≠ 0 ∧ f.natDegree < n ∧ aeval r f = 0) :
    Module.finrank (Module.End R V) V < n :=
  Module.finrank_lt_of_rank_lt (rank_moduleEnd_lt_of_bounded_algebraicity (V := V) h)

/-- Let `R` be a `k`-algebra over a field and `V` a simple `R`-module with endomorphism
division ring `E`. If every element of `R` has a nonzero annihilating polynomial in `k[X]`
of degree less than `n`, the natural action map from `R` to `End_E(V)` is surjective. -/
theorem toModuleEnd_moduleEnd_surjective_of_bounded_algebraicity {n : ℕ}
    (h : ∀ r : R, ∃ f : k[X], f ≠ 0 ∧ f.natDegree < n ∧ aeval r f = 0) :
    Function.Surjective (Module.toModuleEnd (Module.End R V) V (S := R)) := by
  let := finite_moduleEnd_of_bounded_algebraicity (V := V) h
  exact Module.Finite.toModuleEnd_moduleEnd_surjective

end TauCeti
