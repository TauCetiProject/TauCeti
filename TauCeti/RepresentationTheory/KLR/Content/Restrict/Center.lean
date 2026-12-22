/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Center
public import TauCeti.RepresentationTheory.KLR.Content.Basis
public import TauCeti.RepresentationTheory.KLR.Content.Restrict.Scalars
public import TauCeti.RingTheory.Idempotents.Corner.Central

/-!
# The centre of `R(ν)` for arbitrary colour sets

For an arbitrary, possibly infinite, colour type `I` and a content `ν` of height `n`, the
fixed-content quiver Hecke algebra `R(ν) = TauCeti.KLR.ContentQuiverHeckeAlgebra P ν` is the
fixed-content corner of the parameters restricted to the finite set `supp ν`. This file
identifies its centre with the invariant fixed-content polynomial families
`Z(ν) = TauCeti.KLR.contentPolynomialInvariants ν k`, families of polynomials indexed by the
colour sequences of content `ν` in `I` and invariant under simultaneous permutation of
variables and sequence labels. It also proves that `R(ν)` is free over `Z(ν)`, of rank `(n!)²`
over a nonzero ring. Everything holds over every commutative coefficient ring and for all
parameters.

A family `f` acts on `R(ν)` as `∑ᵢ fᵢ(y) e(i)`
(`TauCeti.KLR.ContentQuiverHeckeAlgebra.polynomialFamilyMap`), where a sequence `i` of content
`ν` is read as a sequence with values in `supp ν`. An element of `R(ν)` central in the corner
of the central idempotent `e(ν)` is central in the quiver Hecke algebra on `n` strands with
colours `supp ν`, so it is an invariant family over all support-valued sequences; reading that
family on the sequences of content `ν` gives an element of `Z(ν)`. Freeness comes from the
basis theorem `TauCeti.KLR.ContentQuiverHeckeAlgebra.basisOfReducedWords`, which expands every
element of `R(ν)` uniquely as `∑_w ψ_(ω w) f_w(y)`, and from the freeness of the fixed-content
polynomial families over `Z(ν)`, of rank `n!`.

This file adapts the finite-colour corner arguments: the centre argument of
`TauCeti.KLR.QuiverHeckeAlgebra.exists_polynomialFamilyMap_eq_of_mem_center` in
`TauCeti.RepresentationTheory.KLR.Center` as specialised to `e(ν) Rₙ e(ν)` in
`TauCeti.RepresentationTheory.KLR.Content.Center`, and the crossing expansion
`TauCeti.KLR.QuiverHeckeAlgebra.crossingPolynomialFamilyEquiv` of
`TauCeti.RepresentationTheory.KLR.Basis`, read off from the basis theorem as in the
finite-colour `TauCeti.RepresentationTheory.KLR.Content.Basis`. The finite-colour statements of
`TauCeti.RepresentationTheory.KLR.Content.Center` are in turn derived from the results here.

## Main definitions

* `TauCeti.KLR.ContentQuiverHeckeAlgebra.crossingPolynomialFamilyEquiv`: the expansion of `R(ν)`
  along crossings with fixed-content polynomial coefficients, linear over `Z(ν)`.

## Main results

* `TauCeti.KLR.ContentQuiverHeckeAlgebra.instIsCentralContentPolynomialInvariants`: the centre
  of `R(ν)` is `Z(ν)`, as an `Algebra.IsCentral` instance.
* `TauCeti.KLR.ContentQuiverHeckeAlgebra.center_eq_map_contentPolynomialInvariants`: the central
  elements of `R(ν)` are the evaluations of the invariant families.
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

variable {P ν}

/-- The map sending a family `f` of fixed-content polynomial families indexed by permutations
to `∑_w ψ_(ω w) f_w(y)` in `R(ν)`, linear over the invariant fixed-content families. -/
private def crossingPolynomialFamilyMap
    (ω : Equiv.Perm (Fin ν.degree) → List (Fin (ν.degree - 1))) :
    (Equiv.Perm (Fin ν.degree) → Seq ν → MvPolynomial (Fin ν.degree) k) →ₗ[
      contentPolynomialInvariants ν k] ContentQuiverHeckeAlgebra P ν :=
  let φ : (Seq ν → MvPolynomial (Fin ν.degree) k) →ₐ[contentPolynomialInvariants ν k]
      ContentQuiverHeckeAlgebra P ν :=
    { (polynomialFamilyMap P ν).toRingHom with
      commutes' := fun f => by
        simp [algebraMap_contentPolynomialInvariants_apply, Subalgebra.algebraMap_apply] }
  LinearMap.lsum (contentPolynomialInvariants ν k) _ (contentPolynomialInvariants ν k) fun w =>
    LinearMap.mulLeft _ ((isIdempotentElem_contentIdempotent _).compressAlgHom k
      (isMulCentral_contentIdempotent _) ((ω w).map psi).prod) ∘ₗ φ.toLinearMap

private theorem crossingPolynomialFamilyMap_apply
    (ω : Equiv.Perm (Fin ν.degree) → List (Fin (ν.degree - 1)))
    (f : Equiv.Perm (Fin ν.degree) → Seq ν → MvPolynomial (Fin ν.degree) k) :
    crossingPolynomialFamilyMap (P := P) ω f =
      ∑ w, (isIdempotentElem_contentIdempotent _).compressAlgHom k
        (isMulCentral_contentIdempotent _) ((ω w).map psi).prod *
          polynomialFamilyMap P ν (f w) := by
  simp [crossingPolynomialFamilyMap, LinearMap.sum_apply]

private theorem crossingPolynomialFamilyMap_bijective
    (ω : Equiv.Perm (Fin ν.degree) → List (Fin (ν.degree - 1)))
    (hω : ∀ w, (permCoxeterSystem ν.degree).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem ν.degree).wordProd (ω w) = w) :
    Function.Bijective (crossingPolynomialFamilyMap (P := P) ω) := by
  classical
  -- The map sends the product of the monomial bases to the basis of the basis theorem.
  let b := Pi.basis fun _ : Equiv.Perm (Fin ν.degree) =>
    Pi.basis fun _ : Seq ν => MvPolynomial.basisMonomials (Fin ν.degree) k
  let σ : (Σ _ : Equiv.Perm (Fin ν.degree), Σ _ : Seq ν, Fin ν.degree →₀ ℕ) ≃
      Equiv.Perm (Fin ν.degree) × (Fin ν.degree →₀ ℕ) × Seq ν :=
    (Equiv.sigmaEquivProd _ _).trans <| Equiv.prodCongr (.refl _) <|
      (Equiv.sigmaEquivProd _ _).trans (Equiv.prodComm _ _)
  have h : (crossingPolynomialFamilyMap (P := P) ω).restrictScalars k =
      (b.equiv (basisOfReducedWords P ν ω hω hprod) σ).toLinearMap := by
    refine b.ext fun x => ?_
    rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply, LinearMap.restrictScalars_apply]
    simp only [b, Pi.basis_apply]
    rw [crossingPolynomialFamilyMap, LinearMap.lsum_piSingle]
    refine Subtype.ext ?_
    -- The central idempotent `e(ν)` commutes past the crossing word, where it is absorbed by
    -- the sequence idempotent.
    have hcomm := fun a b => ((isMulCentral_contentIdempotent (P := P.restrict
      (Function.Embedding.subtype (· ∈ ν.support))) (n := ν.degree)
      (ν.subtypeDomain (· ∈ ν.support))).comm a).left_comm b
    simp only [AlgHom.toRingHom_eq_coe, MvPolynomial.coe_basisMonomials, LinearMap.coe_comp,
      AlgHom.coe_toLinearMap, AlgHom.coe_mk, RingHom.coe_coe, Function.comp_apply,
      polynomialFamilyMap_single, orderedProdEval_monomial, one_smul, map_mul,
      LinearMap.mulLeft_apply, IsIdempotentElem.Corner.val_mul,
      IsIdempotentElem.val_compressAlgHom, contentIdempotent_mul_e, Seq.content_toSupport,
      ↓reduceIte, mul_assoc, hcomm, Equiv.trans_apply, Equiv.sigmaEquivProd_apply,
      Equiv.prodCongr_apply, Equiv.coe_refl, Equiv.coe_trans, Equiv.coe_prodComm, Prod.map_apply,
      id_eq, Prod.swap_prod_mk, val_basisOfReducedWords_apply, σ]
  rw [← LinearMap.coe_restrictScalars k, h]
  exact (b.equiv (basisOfReducedWords P ν ω hω hprod) σ).bijective

variable (P) in
/-- **Expansion of `R(ν)` along crossings with fixed-content polynomial coefficients**, for an
arbitrary colour type. For any reduced word `ω w` of each permutation `w`, every element of
`R(ν)` is uniquely `∑_w ψ_(ω w) f_w(y)` for fixed-content polynomial families `f_w`. The
equivalence is linear over the invariant fixed-content families, which act centrally on `R(ν)`
and by multiplication on the families. -/
def crossingPolynomialFamilyEquiv
    (ω : Equiv.Perm (Fin ν.degree) → List (Fin (ν.degree - 1)))
    (hω : ∀ w, (permCoxeterSystem ν.degree).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem ν.degree).wordProd (ω w) = w) :
    (Equiv.Perm (Fin ν.degree) → Seq ν → MvPolynomial (Fin ν.degree) k) ≃ₗ[
      contentPolynomialInvariants ν k] ContentQuiverHeckeAlgebra P ν :=
  .ofBijective (crossingPolynomialFamilyMap ω) (crossingPolynomialFamilyMap_bijective ω hω hprod)

/-- The expansion sends a family of fixed-content polynomial families `f` to the compression of
`∑_w ψ_(ω w) f_w(y)`. -/
@[simp]
theorem crossingPolynomialFamilyEquiv_apply
    (ω : Equiv.Perm (Fin ν.degree) → List (Fin (ν.degree - 1)))
    (hω : ∀ w, (permCoxeterSystem ν.degree).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem ν.degree).wordProd (ω w) = w)
    (f : Equiv.Perm (Fin ν.degree) → Seq ν → MvPolynomial (Fin ν.degree) k) :
    crossingPolynomialFamilyEquiv P ω hω hprod f =
      ∑ w, (isIdempotentElem_contentIdempotent _).compressAlgHom k
        (isMulCentral_contentIdempotent _) ((ω w).map psi).prod *
          polynomialFamilyMap P ν (f w) :=
  crossingPolynomialFamilyMap_apply ω f

variable (P ν)

/-- `R(ν)` is a free module over its centre, the invariant fixed-content polynomial
families. -/
instance : Module.Free (contentPolynomialInvariants ν k) (ContentQuiverHeckeAlgebra P ν) :=
  .of_equiv (crossingPolynomialFamilyEquiv P (permCoxeterSystem ν.degree).reducedWord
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
