/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Ideal.Quotient.ChineseRemainder

/-!
# Chinese remainder decompositions for polynomial quotients

When a polynomial is associated to a product of pairwise coprime factors, its root algebra
decomposes as the product of the root algebras of the factors.
-/

public section

open Polynomial

namespace AdjoinRoot

/-- Chinese remainder decomposition for any finite family of pairwise coprime polynomial moduli. -/
noncomputable def equivPiOfPairwiseCoprime {R ι : Type*} [CommRing R] [Fintype ι]
    {p : ι → R[X]} {g : R[X]} (h : Pairwise (fun i j ↦ IsCoprime (p i) (p j)))
    (hg : Associated g (∏ i, p i)) :
    AdjoinRoot g ≃ₐ[R] ((i : ι) → AdjoinRoot (p i)) :=
  AlgEquiv.ofCommutes (e := Ideal.quotientSpanEquivPiOfAssociatedProd h hg) fun r ↦ by
    ext i
    simp only [Pi.algebraMap_apply, algebraMap_eq, ← mk_C, mk_eq_quotient_mk]
    exact Ideal.quotientSpanEquivPiOfAssociatedProd_mk h hg (C r) i

/-- The Chinese remainder map reduces a polynomial modulo each factor. -/
@[simp] theorem equivPiOfPairwiseCoprime_mk {R ι : Type*} [CommRing R] [Fintype ι]
    {p : ι → R[X]} {g : R[X]} (h : Pairwise (fun i j ↦ IsCoprime (p i) (p j)))
    (hg : Associated g (∏ i, p i)) (q : R[X]) (i : ι) :
    equivPiOfPairwiseCoprime h hg (mk g q) i = mk (p i) q := by
  unfold equivPiOfPairwiseCoprime
  rw [mk_eq_quotient_mk g q, mk_eq_quotient_mk (p i) q]
  exact (congrFun (AlgEquiv.ofCommutes_apply _ _ _) i).trans
    (Ideal.quotientSpanEquivPiOfAssociatedProd_mk h hg q i)

end AdjoinRoot
