/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Content.Restrict.Center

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

The corner `R(ν)` is identified with `TauCeti.KLR.ContentQuiverHeckeAlgebra P ν` by
`TauCeti.KLR.ContentQuiverHeckeAlgebra.algEquivCorner`, compatibly with the evaluation of
fixed-content families, so all three results are transported from their arbitrary-colour
versions in `TauCeti.RepresentationTheory.KLR.Content.Restrict.Center`.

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

/-- The comparison `R(ν) ≃ e(ν) Rₙ e(ν)` with the arbitrary-colour presentation is linear over
the invariant fixed-content polynomial families. -/
private def algEquivCornerLinearEquiv :
    ContentQuiverHeckeAlgebra P ν ≃ₗ[contentPolynomialInvariants ν k]
      (isIdempotentElem_contentIdempotent (P := P) (n := ν.degree) ν).Corner :=
  { (ContentQuiverHeckeAlgebra.algEquivCorner P ν).toLinearEquiv with
    map_smul' f a := by
      simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_toLinearMap,
        AlgEquiv.toLinearEquiv_apply, RingHom.id_apply]
      rw [Algebra.smul_def, Algebra.smul_def, map_mul,
        ContentQuiverHeckeAlgebra.algebraMap_contentPolynomialInvariants_apply,
        ContentQuiverHeckeAlgebra.algEquivCorner_polynomialFamilyMap,
        algebraMap_contentPolynomialInvariants_apply] }

/-- Every central element of the fixed-content quiver Hecke algebra is the evaluation of an
invariant fixed-content polynomial family. -/
theorem exists_contentPolynomialFamilyMap_eq_of_mem_center
    {a : (isIdempotentElem_contentIdempotent (P := P) (n := ν.degree) ν).Corner}
    (ha : a ∈ Subalgebra.center k
      (isIdempotentElem_contentIdempotent (P := P) (n := ν.degree) ν).Corner) :
    ∃ f ∈ contentPolynomialInvariants ν k, contentPolynomialFamilyMap P ν f = a := by
  obtain ⟨f, hf, hfa⟩ :=
    ContentQuiverHeckeAlgebra.exists_polynomialFamilyMap_eq_of_mem_center P ν
      (Subalgebra.map_center_le_center
        (f := (ContentQuiverHeckeAlgebra.algEquivCorner P ν).symm.toAlgHom)
        (ContentQuiverHeckeAlgebra.algEquivCorner P ν).symm.surjective ⟨a, ha, rfl⟩)
  refine ⟨f, hf, ?_⟩
  rw [← ContentQuiverHeckeAlgebra.algEquivCorner_polynomialFamilyMap, hfa]
  exact (ContentQuiverHeckeAlgebra.algEquivCorner P ν).apply_symm_apply a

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
  .of_equiv (algEquivCornerLinearEquiv P ν)

/-- **The rank of the fixed-content quiver Hecke algebra over its centre** is `(n!)²`, `n` the
height of `ν`, over every nonzero commutative ring. -/
@[simp]
theorem finrank_contentPolynomialInvariants [Nontrivial k] :
    finrank (contentPolynomialInvariants ν k)
        (isIdempotentElem_contentIdempotent (P := P) (n := ν.degree) ν).Corner =
      ν.degree.factorial ^ 2 := by
  rw [← (algEquivCornerLinearEquiv P ν).finrank_eq,
    ContentQuiverHeckeAlgebra.finrank_contentPolynomialInvariants]

end TauCeti.KLR.QuiverHeckeAlgebra
