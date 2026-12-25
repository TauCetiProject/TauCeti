/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Center
public import TauCeti.RepresentationTheory.KLR.Content.Basis
public import TauCeti.RepresentationTheory.KLR.Polynomial.Content.Representation
public import TauCeti.RingTheory.Idempotents.Corner.Central

/-!
# The centre of `R(ν)` for arbitrary colour sets

For an arbitrary, possibly infinite, colour type `I` and a content `ν` of height `n`, the
fixed-content quiver Hecke algebra `R(ν) = TauCeti.KLR.ContentQuiverHeckeAlgebra P ν` is the
fixed-content corner of the parameters restricted to the finite set `supp ν`. This file
identifies its centre with the invariant fixed-content polynomial families
`Z(ν) = TauCeti.KLR.contentPolynomialInvariants ν k`, families of polynomials indexed by the
colour sequences of content `ν` in `I` and invariant under simultaneous permutation of
variables and sequence labels. It also proves that `R(ν)` is finite and free over `Z(ν)`, of
rank `(n!)²` over a nonzero ring. Everything holds over every commutative coefficient ring and
for all parameters.

A family `f` acts on `R(ν)` as `∑ᵢ fᵢ(y) e(i)`
(`TauCeti.KLR.ContentQuiverHeckeAlgebra.polynomialFamilyMap`), where a sequence `i` of content
`ν` is read as a sequence with values in `supp ν`. An element of `R(ν)` central in the corner
of the central idempotent `e(ν)` is central in the quiver Hecke algebra on `n` strands with
colours `supp ν`, so it is an invariant family over all support-valued sequences; reading that
family on the sequences of content `ν` gives an element of `Z(ν)`. Freeness and finiteness come
from the crossing expansion
`TauCeti.KLR.ContentQuiverHeckeAlgebra.crossingPolynomialFamilyEquiv`, which writes every element
of `R(ν)` uniquely as `∑_w ψ_(ω w) f_w(y)`, and from the freeness of the fixed-content
polynomial families over `Z(ν)`, of rank `n!`.

For finitely many colours, `R(ν)` is the corner `e(ν) Rₙ e(ν)` along
`TauCeti.KLR.ContentQuiverHeckeAlgebra.algEquivCorner`, compatibly with the evaluation of
fixed-content families, so the corner versions of these results in
`TauCeti.RepresentationTheory.KLR.Content.Center` follow by transport. The centre argument
adapts `TauCeti.KLR.QuiverHeckeAlgebra.exists_polynomialFamilyMap_eq_of_mem_center` of
`TauCeti.RepresentationTheory.KLR.Center`, on all `n`-strand sequences, to the corner of the
central idempotent `e(ν)`.

## Main results

* `TauCeti.KLR.ContentQuiverHeckeAlgebra.instIsCentralContentPolynomialInvariants`: the centre
  of `R(ν)` is `Z(ν)`, as an `Algebra.IsCentral` instance.
* `TauCeti.KLR.ContentQuiverHeckeAlgebra.center_eq_map_contentPolynomialInvariants`: the central
  elements of `R(ν)` are the evaluations of the invariant families.
* `TauCeti.KLR.ContentQuiverHeckeAlgebra.polynomialFamilyMap_injective`: fixed-content
  polynomial families embed in `R(ν)`.
* `TauCeti.KLR.ContentQuiverHeckeAlgebra.finrank_contentPolynomialInvariants`: over a nonzero
  ring, `R(ν)` has rank `(n!)²` over its centre.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Represent. Theory 13 (2009), 309–347, §2.3 (the centre of `R(ν)` and the freeness of `R(ν)`
  over it).
* R. Rouquier, *2-Kac–Moody algebras*, §3.2, for quiver Hecke algebras on arbitrary colour sets.
-/

public section

noncomputable section

namespace TauCeti.KLR.ContentQuiverHeckeAlgebra

open QuiverHeckeAlgebra Module

variable {I k : Type*} [DecidableEq I] [CommRing k] {A : SymmetrizableDatum I}
  (P : Parameters A k) (ν : I →₀ ℕ)

/-- Fixed-content polynomial families embed in `R(ν)` by evaluation at the dots. -/
theorem polynomialFamilyMap_injective : Function.Injective (polynomialFamilyMap P ν) := by
  simpa only [polynomialFamilyMap_def] using
    contentPolynomialFamilyMapOfEquiv_injective
      (P.restrict (Function.Embedding.subtype (· ∈ ν.support))) _ (Seq.supportSeqEquiv ν)

/-- Every central element of `R(ν)` is the evaluation of an invariant fixed-content polynomial
family. -/
theorem exists_polynomialFamilyMap_eq_of_mem_center {a : ContentQuiverHeckeAlgebra P ν}
    (ha : a ∈ Subalgebra.center k (ContentQuiverHeckeAlgebra P ν)) :
    ∃ f ∈ contentPolynomialInvariants ν k, polynomialFamilyMap P ν f = a := by
  -- A central element of the corner of a central idempotent is central in the ambient algebra.
  obtain ⟨g, hg, hga⟩ := QuiverHeckeAlgebra.exists_polynomialFamilyMap_eq_of_mem_center _ _
    (((isIdempotentElem_contentIdempotent _).val_mem_center_iff
      (isMulCentral_contentIdempotent _)).2 ha)
  refine ⟨fun i => g i.toSupport, mem_contentPolynomialInvariants.mpr fun w i => ?_,
    eq_of_forall_mul_e_eq fun i => ?_⟩
  · rw [Seq.toSupport_smul]
    exact mem_invariantPolynomialFamilies.mp hg w _
  · rw [polynomialFamilyMap_mul_e, ← hga, QuiverHeckeAlgebra.polynomialFamilyMap_mul_e]

/-- **The centre of `R(ν)` for an arbitrary colour type is the invariant fixed-content
polynomial families**: `R(ν)` is a central algebra over them, over every commutative ring and
for all parameters. -/
instance instIsCentralContentPolynomialInvariants :
    Algebra.IsCentral (contentPolynomialInvariants ν k) (ContentQuiverHeckeAlgebra P ν) where
  out a ha := by
    obtain ⟨f, hf, rfl⟩ := exists_polynomialFamilyMap_eq_of_mem_center P ν
      (Subalgebra.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp ha))
    exact ⟨⟨f, hf⟩, algebraMap_contentPolynomialInvariants_apply P ν _⟩

/-- The central elements of `R(ν)` are exactly the evaluations of the invariant fixed-content
polynomial families. -/
theorem center_eq_map_contentPolynomialInvariants :
    Subalgebra.center k (ContentQuiverHeckeAlgebra P ν) =
      (contentPolynomialInvariants ν k).map (polynomialFamilyMap P ν) := by
  ext a
  refine ⟨fun ha => ?_, ?_⟩
  · obtain ⟨f, hf, rfl⟩ := exists_polynomialFamilyMap_eq_of_mem_center P ν ha
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact polynomialFamilyMap_mem_center P ν ⟨f, hf⟩

/-- `R(ν)` is a free module over its centre, the invariant fixed-content polynomial
families. -/
instance : Module.Free (contentPolynomialInvariants ν k) (ContentQuiverHeckeAlgebra P ν) :=
  .of_equiv (crossingPolynomialFamilyEquiv P (permCoxeterSystem ν.degree).reducedWord
    (permCoxeterSystem ν.degree).isReduced_reducedWord
    (permCoxeterSystem ν.degree).wordProd_reducedWord)

/-- `R(ν)` is a finite module over its centre, the invariant fixed-content polynomial
families. -/
instance : Module.Finite (contentPolynomialInvariants ν k) (ContentQuiverHeckeAlgebra P ν) :=
  .equiv (crossingPolynomialFamilyEquiv P (permCoxeterSystem ν.degree).reducedWord
    (permCoxeterSystem ν.degree).isReduced_reducedWord
    (permCoxeterSystem ν.degree).wordProd_reducedWord)

/-- **The rank of `R(ν)` over its centre** is `(n!)²`, `n` the height of `ν`, for an arbitrary
colour type and over every nonzero commutative ring. -/
@[simp]
theorem finrank_contentPolynomialInvariants [Nontrivial k] :
    finrank (contentPolynomialInvariants ν k) (ContentQuiverHeckeAlgebra P ν) =
      ν.degree.factorial ^ 2 := by
  rw [← (crossingPolynomialFamilyEquiv P (permCoxeterSystem ν.degree).reducedWord
      (permCoxeterSystem ν.degree).isReduced_reducedWord
      (permCoxeterSystem ν.degree).wordProd_reducedWord).finrank_eq,
    finrank_pi_fintype, KLR.finrank_contentPolynomialInvariants]
  simp [Fintype.card_perm, sq]

end TauCeti.KLR.ContentQuiverHeckeAlgebra
