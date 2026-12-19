/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Functions on tuples as matrix coefficients of a finite free representation

For a group `G`, the group `Gⁿ⁺¹` acts on the tuples `Gⁿ` by
`(g • t) j = (g 0)⁻¹ * t j * g (j + 1)`: the first leg acts on the left, and the other legs act
on the right.  The induced representation on the functions `Gⁿ → k` is finite
free over every semiring `k`, when `G` is finite.  A function `f : Gⁿ → k` that is invariant under
simultaneous conjugation is a vector fixed by the diagonal copy of `G`, and evaluation at the unit
tuple is a linear form that is fixed by the diagonal copy as well.  The value of this linear form
on `ρ (1, a) f` is `f a`, so `f` is a diagonally invariant matrix coefficient.

## Main results

* `Representation.ofTupleConj`: the representation of `Gⁿ⁺¹` on the functions `Gⁿ → k`.
* `Representation.ofTupleConj_apply`: its value on a function and a tuple.
* `Representation.ofTupleConj_const_apply`: a conjugation-invariant function is fixed by the
  diagonal element `b`.
* `Representation.proj_comp_ofTupleConj_const`: evaluation at the unit tuple is fixed by the
  diagonal element `b`.
* `Representation.ofTupleConj_cons_one_apply`: the matrix coefficient of `f` at `(1, a)` is `f a`.
* `Representation.exists_apply_cons_one_eq_of_conj_invariant`: the statement above, for a
  conjugation-invariant function, with a finite free module.

## References

L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
arXiv:2102.13459 (2021), proof of Theorem VIII.4.1.
-/

public section

universe u v

namespace Representation

variable (k : Type u) (G : Type v) [Semiring k] [Group G] (n : ℕ)

/-- The representation of `Gⁿ⁺¹` on the functions `Gⁿ → k`: the element `g` acts on `u` by
`(g • u) t = u (fun j => (g 0)⁻¹ * t j * g (j + 1))`. -/
def ofTupleConj : Representation k (Fin (n + 1) → G) ((Fin n → G) → k) where
  toFun g := LinearMap.funLeft k k (fun (t : Fin n → G) j => (g 0)⁻¹ * t j * g j.succ)
  map_one' := by
    refine LinearMap.ext fun u => funext fun t => ?_
    simp
  map_mul' g h := by
    refine LinearMap.ext fun u => funext fun t => ?_
    simp [mul_assoc]

variable {k G n}

/-- The value of `ofTupleConj` on a function and a tuple. -/
@[simp]
theorem ofTupleConj_apply (g : Fin (n + 1) → G) (u : (Fin n → G) → k) (t : Fin n → G) :
    ofTupleConj k G n g u t = u (fun j => (g 0)⁻¹ * t j * g j.succ) :=
  (rfl)

/-- A function that is invariant under conjugation by `b` is fixed by the diagonal element `b`. -/
theorem ofTupleConj_const_apply {f : (Fin n → G) → k} {b : G}
    (hf : ∀ a : Fin n → G, f (fun j => b⁻¹ * a j * b) = f a) :
    ofTupleConj k G n (fun _ => b) f = f :=
  funext fun t => by rw [ofTupleConj_apply]; exact hf t

/-- Evaluation at the unit tuple is fixed by each diagonal element. -/
theorem proj_comp_ofTupleConj_const (b : G) :
    (LinearMap.proj 1 : ((Fin n → G) → k) →ₗ[k] k) ∘ₗ ofTupleConj k G n (fun _ => b) =
      LinearMap.proj 1 := by
  refine LinearMap.ext fun u => ?_
  simp [LinearMap.proj_apply, Pi.one_def]

/-- The matrix coefficient of `f` against evaluation at the unit tuple, at the element `(1, a)`,
is `f a`. -/
theorem ofTupleConj_cons_one_apply (f : (Fin n → G) → k) (a : Fin n → G) :
    ofTupleConj k G n (Fin.cons 1 a : Fin (n + 1) → G) f 1 = f a := by
  simp [Pi.one_def]

/-- A function on `Gⁿ` that is invariant under simultaneous conjugation is a matrix coefficient
of a finite free representation of `Gⁿ⁺¹`: there are a vector `x` fixed by the diagonal copy of
`G`, and a linear form `ξ` fixed by the diagonal copy of `G`, with `ξ (ρ (1, a) x) = f a`. -/
theorem exists_apply_cons_one_eq_of_conj_invariant [Finite G] (f : (Fin n → G) → k)
    (hf : ∀ (b : G) (a : Fin n → G), f (fun j => b⁻¹ * a j * b) = f a) :
    ∃ (V : Type (max v u)) (_ : AddCommMonoid V) (_ : Module k V) (_ : Module.Free k V)
      (_ : Module.Finite k V) (ρ : Representation k (Fin (n + 1) → G) V) (x : V)
      (ξ : V →ₗ[k] k),
      (∀ b : G, ρ (fun _ => b) x = x) ∧ (∀ b : G, ξ ∘ₗ ρ (fun _ => b) = ξ) ∧
        ∀ a : Fin n → G, ξ (ρ (Fin.cons 1 a : Fin (n + 1) → G) x) = f a :=
  ⟨(Fin n → G) → k, inferInstance, inferInstance, inferInstance, inferInstance,
    ofTupleConj k G n, f, LinearMap.proj 1, fun b => ofTupleConj_const_apply (hf b),
    proj_comp_ofTupleConj_const, fun a => ofTupleConj_cons_one_apply f a⟩

end Representation
