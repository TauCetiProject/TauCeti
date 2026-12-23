/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Center
public import TauCeti.RepresentationTheory.KLR.Content.Basis
public import TauCeti.RingTheory.Idempotents.Corner.Central

/-!
# The centre of the fixed-content quiver Hecke algebra

Let the colour set be finite and let `ν` be a content of height `n`. The fixed-content quiver
Hecke algebra `R(ν) = e(ν) Rₙ e(ν)` is the corner of the central idempotent `e(ν)`. The
fixed-content polynomial families invariant under simultaneous permutation of variables and
sequence labels,
`Z(ν) = TauCeti.KLR.contentPolynomialInvariants ν k`, act centrally on `R(ν)` through
`∑ᵢ fᵢ(y) e(i)`. This file proves that they form the whole centre of `R(ν)`, and that `R(ν)` is a
free module over them, of rank `(n!)²` over a nonzero ring. Both hold over every commutative
coefficient ring and for all parameters.

An element of `R(ν)` central in the corner of a central idempotent is central in `Rₙ`
(`IsIdempotentElem.val_mem_center_iff`), so it is an invariant family over all sequences of
length `n` by the computation of the centre of `Rₙ`; compressing to `R(ν)` restricts the family
to sequences of content `ν`. Freeness comes from the expansion
`TauCeti.KLR.QuiverHeckeAlgebra.contentCrossingPolynomialFamilyEquiv` of every element of `R(ν)`
as `∑_w ψ_(ω w) f_w(y)` and from the freeness of the fixed-content polynomial families over
`Z(ν)`, of rank `n!`.

## Main results

* `TauCeti.KLR.QuiverHeckeAlgebra.instIsCentralContentPolynomialInvariants`: the centre of `R(ν)`
  is the invariant fixed-content polynomial families, as an `Algebra.IsCentral` instance.
* `TauCeti.KLR.QuiverHeckeAlgebra.center_eq_map_contentPolynomialInvariants`: the central
  elements of `R(ν)` are the evaluations of the invariant fixed-content families.
* `TauCeti.KLR.QuiverHeckeAlgebra.finrank_contentPolynomialInvariants`: over a nonzero ring,
  `R(ν)` has rank `(n!)²` over its centre.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Represent. Theory 13 (2009), 309–347, §2.3 (the centre of `R(ν)` and the freeness of `R(ν)`
  over it).
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open Module

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (ν : I →₀ ℕ)

/-- Every central element of the fixed-content quiver Hecke algebra is the evaluation of an
invariant fixed-content polynomial family. -/
theorem exists_contentPolynomialFamilyMap_eq_of_mem_center
    {a : (isIdempotentElem_contentIdempotent (P := P) (n := ν.degree) ν).Corner}
    (ha : a ∈ Subalgebra.center k
      (isIdempotentElem_contentIdempotent (P := P) (n := ν.degree) ν).Corner) :
    ∃ f ∈ contentPolynomialInvariants ν k, contentPolynomialFamilyMap P ν f = a := by
  -- A central element of the corner of a central idempotent is central in `Rₙ`.
  obtain ⟨g, hg, hga⟩ := exists_polynomialFamilyMap_eq_of_mem_center P ν.degree
    (((isIdempotentElem_contentIdempotent ν).val_mem_center_iff
      (isMulCentral_contentIdempotent ν)).2 ha)
  refine ⟨fun i => g i, ?_, ?_⟩
  · simpa only [val_restrictInvariantPolynomialFamilies] using
      (restrictInvariantPolynomialFamilies (ν := ν) ⟨g, hg⟩).property
  · rw [contentPolynomialFamilyMap_restrict, hga, IsIdempotentElem.compressAlgHom_val]

/-- **The centre of the fixed-content quiver Hecke algebra is the invariant fixed-content
polynomial families**: `R(ν)` is a central algebra over them, over every commutative ring and for
all parameters. -/
instance instIsCentralContentPolynomialInvariants :
    Algebra.IsCentral (contentPolynomialInvariants ν k)
      (isIdempotentElem_contentIdempotent (P := P) (n := ν.degree) ν).Corner where
  out a ha := by
    obtain ⟨f, hf, rfl⟩ := exists_contentPolynomialFamilyMap_eq_of_mem_center P ν
      (Subalgebra.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp ha))
    exact ⟨⟨f, hf⟩, algebraMap_contentPolynomialInvariants_apply P ν _⟩

/-- The central elements of the fixed-content quiver Hecke algebra are exactly the evaluations
of the invariant fixed-content polynomial families. -/
theorem center_eq_map_contentPolynomialInvariants :
    Subalgebra.center k
        (isIdempotentElem_contentIdempotent (P := P) (n := ν.degree) ν).Corner =
      (contentPolynomialInvariants ν k).map (contentPolynomialFamilyMap P ν) := by
  ext a
  refine ⟨fun ha => ?_, ?_⟩
  · obtain ⟨f, hf, rfl⟩ := exists_contentPolynomialFamilyMap_eq_of_mem_center P ν ha
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact contentPolynomialFamilyMap_mem_center P ν ⟨f, hf⟩

/-- The fixed-content quiver Hecke algebra is a free module over its centre, the invariant
fixed-content polynomial families. -/
instance : Module.Free (contentPolynomialInvariants ν k)
    (isIdempotentElem_contentIdempotent (P := P) (n := ν.degree) ν).Corner :=
  .of_equiv (contentCrossingPolynomialFamilyEquiv P (permCoxeterSystem ν.degree).reducedWord
    (permCoxeterSystem ν.degree).isReduced_reducedWord
    (permCoxeterSystem ν.degree).wordProd_reducedWord)

/-- **The rank of the fixed-content quiver Hecke algebra over its centre** is `(n!)²`, `n` the
height of `ν`, over every nonzero commutative ring. -/
@[simp]
theorem finrank_contentPolynomialInvariants [Nontrivial k] :
    finrank (contentPolynomialInvariants ν k)
        (isIdempotentElem_contentIdempotent (P := P) (n := ν.degree) ν).Corner =
      ν.degree.factorial ^ 2 := by
  rw [← (contentCrossingPolynomialFamilyEquiv P (permCoxeterSystem ν.degree).reducedWord
      (permCoxeterSystem ν.degree).isReduced_reducedWord
      (permCoxeterSystem ν.degree).wordProd_reducedWord).finrank_eq,
    finrank_pi_fintype, KLR.finrank_contentPolynomialInvariants]
  simp [Fintype.card_perm, sq]

end TauCeti.KLR.QuiverHeckeAlgebra
