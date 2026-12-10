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

A finite family of pairwise coprime principal ideals decomposes the quotient by their
intersection into the product of the individual quotients.
-/

public section

open Polynomial

namespace AdjoinRoot

/-- The Chinese remainder equivalence for a polynomial whose ideal is the intersection of
a finite family of pairwise coprime principal ideals. -/
noncomputable def equivPiOfSpanEq {R ι : Type*} [CommRing R] [Finite ι]
    {p : ι → R[X]} {g : R[X]} (hg : Ideal.span {g} = ⨅ i, Ideal.span {p i})
    (h : Pairwise (fun i j ↦ IsCoprime (Ideal.span {p i}) (Ideal.span {p j}))) :
    AdjoinRoot g ≃ₐ[R] ((i : ι) → AdjoinRoot (p i)) :=
  AlgEquiv.ofCommutes (e := Ideal.quotientEquivPiOfEqInf hg h) fun r ↦ by
    ext i
    simp only [Pi.algebraMap_apply, algebraMap_eq, ← mk_C, mk_eq_quotient_mk]
    exact Ideal.quotientEquivPiOfEqInf_mk hg h (C r) i

/-- Reduction through the Chinese remainder equivalence agrees with reduction modulo each
polynomial in the family. -/
@[simp] theorem equivPiOfSpanEq_mk {R ι : Type*} [CommRing R] [Finite ι]
    {p : ι → R[X]} {g : R[X]} (hg : Ideal.span {g} = ⨅ i, Ideal.span {p i})
    (h : Pairwise (fun i j ↦ IsCoprime (Ideal.span {p i}) (Ideal.span {p j})))
    (q : R[X]) (i : ι) : equivPiOfSpanEq hg h (mk g q) i = mk (p i) q := by
  unfold equivPiOfSpanEq
  rw [mk_eq_quotient_mk g q, mk_eq_quotient_mk (p i) q]
  exact (congrFun (AlgEquiv.ofCommutes_apply _ _ _) i).trans
    (Ideal.quotientEquivPiOfEqInf_mk hg h q i)

/-- Chinese remainder decomposition for any finite family of pairwise coprime polynomial moduli. -/
noncomputable def equivPiOfPairwiseCoprime {R ι : Type*} [CommRing R] [Fintype ι]
    {p : ι → R[X]} {g : R[X]} (h : Pairwise (fun i j ↦ IsCoprime (p i) (p j)))
    (hg : Associated g (∏ i, p i)) :
    AdjoinRoot g ≃ₐ[R] ((i : ι) → AdjoinRoot (p i)) :=
  have hspan : Ideal.span {g} = Ideal.span {∏ i, p i} := by
    ext q
    simpa only [Ideal.mem_span_singleton] using (hg.dvd_iff_dvd_left : g ∣ q ↔ _)
  equivPiOfSpanEq (hspan.trans (Ideal.iInf_span_singleton h).symm)
    (fun _ _ hij ↦ (Ideal.isCoprime_span_singleton_iff _ _).mpr (h hij))

/-- The Chinese remainder map reduces a polynomial modulo each factor. -/
@[simp] theorem equivPiOfPairwiseCoprime_mk {R ι : Type*} [CommRing R] [Fintype ι]
    {p : ι → R[X]} {g : R[X]} (h : Pairwise (fun i j ↦ IsCoprime (p i) (p j)))
    (hg : Associated g (∏ i, p i)) (q : R[X]) (i : ι) :
    equivPiOfPairwiseCoprime h hg (mk g q) i = mk (p i) q :=
  equivPiOfSpanEq_mk _ _ q i

end AdjoinRoot
