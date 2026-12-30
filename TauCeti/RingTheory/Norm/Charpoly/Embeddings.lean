/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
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
polynomial is `minpoly K x ^ [L : K(x)]` (`TauCeti.charpoly_lmul_eq_minpoly_pow`). The embeddings
of `K(x)` send `x` to the roots of its minimal polynomial, each once, and each of them extends to
`[L : K(x)]` embeddings of `L` (`IntermediateField.prod_apply_embeddings_eq_finrank_pow`, in
`TauCeti/FieldTheory/Minpoly/SumAlgHom.lean`).

## Main results

* `TauCeti.Algebra.map_charpoly_lmul_eq_prod_embeddings`: the characteristic polynomial of
  multiplication by `x` is `∏_{σ : L → E} (X - σ x)`.
* `TauCeti.Algebra.map_charpoly_lmul_eq_prod_galois`: if `L / K` is Galois, it is
  `∏_{σ ∈ Gal(L/K)} (X - σ x)`.
* `TauCeti.Algebra.aroots_charpoly_lmul_eq_map_galois`: if `L / K` is Galois, its roots in a domain
  containing `L` are the Galois conjugates of `x`, with multiplicity.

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
  -- the embeddings of `K(x)` send `x` to the roots of its minimal polynomial, each once
  have hmin : ∏ τ : K⟮x⟯ →ₐ[K] E, (X - C (τ (AdjoinSimple.gen K x))) =
      (minpoly K x).map (algebraMap K E) := by
    rw [TauCeti.prod_algHom_adjoin_apply_gen_eq_prod_map_aroots
      (Algebra.IsSeparable.isSeparable K x) fun e ↦ X - C e, aroots_def]
    exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq ((minpoly.monic hx).map _)
      IsAlgClosed.card_roots_eq_natDegree
  have hprod := IntermediateField.prod_apply_embeddings_eq_finrank_pow (E := E) K⟮x⟯
    (fun e ↦ X - C e) (AdjoinSimple.gen K x)
  rw [AdjoinSimple.coe_gen] at hprod
  rw [hprod, hmin, ← Polynomial.map_pow, charpoly_lmul_eq_minpoly_pow]

/-- For a finite Galois extension `L / K` and `x ∈ L`, the characteristic polynomial of
multiplication by `x` is `∏_σ (X - σ x)` over `σ ∈ Gal(L/K)`. -/
theorem map_charpoly_lmul_eq_prod_galois {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (x : L) :
    (Algebra.lmul K L x).charpoly.map (algebraMap K L) = ∏ σ : Gal(L/K), (X - C (σ x)) := by
  refine map_injective _ (algebraMap L (AlgebraicClosure L)).injective ?_
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, map_charpoly_lmul_eq_prod_embeddings,
    Polynomial.map_prod]
  refine (Fintype.prod_equiv (Normal.algHomEquivAut K (AlgebraicClosure L) L).symm _ _
    fun σ ↦ ?_).symm
  simp [Normal.algHomEquivAut]

/-- For a finite Galois extension `L / K` with `L` contained in a domain `E`, and `x ∈ L`, the roots
in `E` of the characteristic polynomial of multiplication by `x`, counted with multiplicity, are the
Galois conjugates `σ x` for `σ ∈ Gal(L/K)`. -/
theorem aroots_charpoly_lmul_eq_map_galois {K L E : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] [CommRing E] [IsDomain E] [Algebra K E] [Algebra L E]
    [IsScalarTower K L E] (x : L) :
    (Algebra.lmul K L x).charpoly.aroots E =
      (Finset.univ : Finset Gal(L/K)).val.map fun σ ↦ algebraMap L E (σ x) := by
  rw [aroots_def, IsScalarTower.algebraMap_eq K L E, ← Polynomial.map_map,
    map_charpoly_lmul_eq_prod_galois, Polynomial.map_prod]
  simpa only [Polynomial.map_sub, map_X, map_C, Finset.prod_eq_multiset_prod, Multiset.map_map,
    Function.comp_def] using roots_multiset_prod_X_sub_C
      ((Finset.univ : Finset Gal(L/K)).val.map fun σ ↦ algebraMap L E (σ x))

end TauCeti.Algebra
