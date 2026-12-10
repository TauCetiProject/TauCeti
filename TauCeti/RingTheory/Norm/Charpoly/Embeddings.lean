/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AlgebraTower
import TauCeti.FieldTheory.Minpoly.SumAlgHom
import TauCeti.LinearAlgebra.End.MulGenerator

/-!
# The characteristic polynomial of an element as a product over embeddings

Let `L / K` be a finite separable field extension and `E` an algebraically closed field over `K`.
The characteristic polynomial of multiplication by `x ∈ L` over `K`, the polynomial
`N_{L/K}(X - x)`, is `∏_σ (X - σ x)`, the product running over the `K`-embeddings `σ : L → E`
(`TauCeti.Algebra.map_charpoly_lmul_eq_prod_embeddings`). Its constant and subleading coefficients
recover Mathlib's `Algebra.norm_eq_prod_embeddings` and `Algebra.trace_eq_sum_embeddings`.

As in Neukirch's proof, both sides are powers of the minimal polynomial of `x`. The characteristic
polynomial is `minpoly K x ^ [L : K(x)]` (`TauCeti.charpoly_lsmul_eq_minpoly_pow`). The embeddings
of `K(x)` send `x` to the roots of its minimal polynomial, each once, and each of them extends to
`[L : K(x)]` embeddings of `L` (`IntermediateField.prod_apply_embeddings_eq_finrank_pow`, in
`TauCeti/FieldTheory/Minpoly/SumAlgHom.lean`).

## Main results

* `TauCeti.Algebra.map_charpoly_lmul_eq_prod_embeddings`: the characteristic polynomial of
  multiplication by `x` is `∏_{σ : L → E} (X - σ x)`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter I, Proposition 2.6.
-/

public section

open Polynomial Module IntermediateField

variable {K E : Type*} [Field K] [Field E] [Algebra K E] [IsAlgClosed E]

namespace TauCeti.Algebra

/-- **The characteristic polynomial as a product over embeddings** (Neukirch, I.2.6). For a
finite separable extension `L / K` and `x ∈ L`, the characteristic polynomial of multiplication by
`x` is `∏_σ (X - σ x)` over the `K`-embeddings `σ` of `L` into an algebraically closed field: this
is the polynomial `N_{L/K}(X - x)`. -/
theorem map_charpoly_lmul_eq_prod_embeddings {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (x : L) :
    (Algebra.lmul K L x).charpoly.map (algebraMap K E) = ∏ σ : L →ₐ[K] E, (X - C (σ x)) := by
  have hx : IsIntegral K x := .of_finite K x
  have : Algebra.IsSeparable K K⟮x⟯ := Algebra.isSeparable_tower_bot_of_isSeparable K K⟮x⟯ L
  -- the embeddings of `K(x)` send `x` to the roots of its minimal polynomial, each once
  have hmin : ∏ τ : K⟮x⟯ →ₐ[K] E, (X - C (τ (AdjoinSimple.gen K x))) =
      (minpoly K x).map (algebraMap K E) := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ fun τ _ ↦
      monic_X_sub_C _) ((minpoly.monic hx).map _) ?_ ?_).symm
    · refine Finset.prod_dvd_of_coprime (fun τ _ τ' _ h ↦ pairwise_coprime_X_sub_C
        (fun τ τ' h ↦ (adjoin.powerBasis hx).algHom_ext (by simpa using h)) h)
        fun τ _ ↦ dvd_iff_isRoot.mpr ?_
      rw [IsRoot, eval_map_algebraMap, aeval_algHom_apply, ← minpoly_gen, minpoly.aeval,
        map_zero]
    · rw [natDegree_map, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, AlgHom.card,
        adjoin.finrank hx]
  -- multiplication by `x` is the action of the generator of `K(x)` on the `K(x)`-space `L`
  have hpow := charpoly_lsmul_eq_minpoly_pow (k := K) (V := L) (z := AdjoinSimple.gen K x)
    (by simpa using (adjoin.powerBasis hx).adjoin_gen_eq_top)
  rw [minpoly_gen] at hpow
  have hprod := IntermediateField.prod_apply_embeddings_eq_finrank_pow (E := E) K⟮x⟯
    (fun e ↦ X - C e) (AdjoinSimple.gen K x)
  rw [AdjoinSimple.coe_gen] at hprod
  rw [hprod, hmin, ← Polynomial.map_pow]
  exact congrArg (Polynomial.map (algebraMap K E)) hpow

end TauCeti.Algebra
