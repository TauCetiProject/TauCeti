/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import TauCeti.LinearAlgebra.LinearIndependent.PointwiseProducts

/-!
# Independence of products of polynomials in disjoint variables

Over an infinite field, evaluate on the Cartesian product of the separate spaces of variables.
The products of independent polynomial families in those disjoint blocks are independent.
-/

public section

namespace MvPolynomial

/-- Products of independent polynomial families in disjoint blocks of variables are independent
when evaluated over an infinite field. In particular, any polynomial relation between the
products would give a relation between these evaluation functions. -/
theorem linearIndependent_eval_prod_rename {K I : Type*} [Field K] [Infinite K] [Fintype I]
    {σ J : I → Type*} (p : ∀ i, J i → MvPolynomial (σ i) K)
    (hp : ∀ i, LinearIndependent K (p i)) :
    LinearIndependent K (fun (j : ∀ i, J i) (x : (Σ i, σ i) → K) ↦
      eval x (∏ i, rename (Sigma.mk i) (p i (j i)))) := by
  let ev (i : I) : MvPolynomial (σ i) K →ₗ[K] ((σ i → K) → K) :=
    LinearMap.pi fun x ↦ (aeval x).toLinearMap
  have hev (i : I) : Function.Injective (ev i) := fun a b h ↦
    MvPolynomial.funext fun x ↦ by simpa [ev, aeval_eq_eval] using congrFun h x
  have h := LinearIndependent.prod_apply
    (fun i ↦ (hp i).map' (ev i) (LinearMap.ker_eq_bot.mpr (hev i)))
  let e : (((Σ i, σ i) → K) → K) →ₗ[K] ((∀ i, σ i → K) → K) :=
    LinearMap.funLeft K K (fun x u ↦ x u.1 u.2)
  apply LinearIndependent.of_comp e
  have heq : (fun (j : ∀ i, J i) ↦ e fun x ↦
      eval x (∏ i, rename (Sigma.mk i) (p i (j i)))) =
      fun j x ↦ ∏ i, ev i (p i (j i)) (x i) := by
    funext j x
    simp only [e, ev, LinearMap.funLeft_apply, map_prod, eval_rename, LinearMap.pi_apply,
      AlgHom.toLinearMap_apply, aeval_eq_eval]
    rfl
  simpa only [Function.comp_def, heq] using h

end MvPolynomial
