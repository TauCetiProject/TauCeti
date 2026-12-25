/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.KLR.Basis
public import TauCeti.RepresentationTheory.KLR.Content.Spanning
public import TauCeti.RepresentationTheory.KLR.Content.Restrict.Scalars

/-!
# Bases of fixed-content quiver Hecke algebras

Restricting the quiver Hecke basis to sequences of content `ν` gives a basis of the
central corner `e(ν) Rₙ e(ν)`. The basis vector at `(w, a, i)` is `ψ_ω y^a e(i)`, for any
chosen reduced word `ω` of `w`.

For an arbitrary colour set, `ContentQuiverHeckeAlgebra P ν` is defined using the finite
support of `ν`. Its basis is indexed by permutations, exponent vectors and `Seq ν`,
so the basis theorem holds without a finiteness assumption on the colour set. Passing to any
finite colour set containing the support preserves normal forms.

Grouping this basis by crossing word,
`TauCeti.KLR.ContentQuiverHeckeAlgebra.crossingPolynomialFamilyEquiv` writes every element of
`R(ν)` uniquely as `∑_w ψ_(ω w) f_w(y)` for fixed-content polynomial families `f_w`, linearly
over the invariant fixed-content families. Both this expansion and its all-sequence version
`TauCeti.KLR.QuiverHeckeAlgebra.crossingPolynomialFamilyEquiv` of
`TauCeti.RepresentationTheory.KLR.Basis` are read off from their basis theorems by
`MvPolynomial.bijective_of_apply_single_monomial`.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3,
  Propositions 3.7–3.8.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3.
-/

public section

open Sym (content)

noncomputable section

namespace TauCeti.KLR

namespace QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (n : ℕ) (ν : I →₀ ℕ)
  (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
  (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
  (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w)

/-- Normal forms of a fixed content are independent in the corresponding central corner,
with reduced expressions allowed to depend on the source sequence. -/
theorem linearIndependent_contentNormalForm
    (ω : {i : Fin n → I // content i = ν} →
      Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ i w, (permCoxeterSystem n).IsReduced (ω i w))
    (hprod : ∀ i w, (permCoxeterSystem n).wordProd (ω i w) = w) :
    LinearIndependent k (fun x : Equiv.Perm (Fin n) × (Fin n →₀ ℕ) ×
      {i : Fin n → I // content i = ν} =>
        contentNormalForm (P := P) ν (ω x.2.2 x.1) x.2.1 x.2.2) := by
  let idx : (Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × {i : Fin n → I // content i = ν}) →
      (Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I)) :=
    Prod.map id (Prod.map id Subtype.val)
  have hinj : Function.Injective idx :=
    Function.injective_id.prodMap (Function.injective_id.prodMap Subtype.val_injective)
  let ω' (i : Fin n → I) (w : Equiv.Perm (Fin n)) :=
    if hi : content i = ν then ω ⟨i, hi⟩ w else (permCoxeterSystem n).reducedWord w
  have hω' i w : (permCoxeterSystem n).IsReduced (ω' i w) := by
    dsimp [ω']; split
    · exact hω _ _
    · exact (permCoxeterSystem n).isReduced_reducedWord w
  have hprod' i w : (permCoxeterSystem n).wordProd (ω' i w) = w := by
    dsimp [ω']; split
    · exact hprod _ _
    · exact (permCoxeterSystem n).wordProd_reducedWord w
  apply LinearIndependent.of_comp (isIdempotentElem_contentIdempotent
    (P := P) (n := n) ν).cornerValLinearMap
  have h := (linearIndependent_psi_mul_monomial_mul_e P n ω' hω' hprod').comp idx hinj
  convert h using 1
  funext x
  simp only [Function.comp_def, IsIdempotentElem.cornerValLinearMap_apply,
    val_contentNormalForm, idx, Prod.map, id_eq, ω', x.2.2.property, dite_eq_left]

/-- The quiver Hecke basis restricted to a prescribed content is a basis of its central
corner, for any choice of reduced expressions. -/
def contentBasisOfReducedWords :
    Module.Basis (Equiv.Perm (Fin n) × (Fin n →₀ ℕ) ×
      {i : Fin n → I // content i = ν}) k
      (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner :=
  Module.Basis.mk (linearIndependent_contentNormalForm P n ν (fun _ => ω)
    (fun _ => hω) (fun _ => hprod))
    (span_range_contentNormalForm_eq_top (P := P) ν ω hω hprod).ge

/-- A content-corner basis vector is the corresponding normal form. -/
@[simp]
theorem contentBasisOfReducedWords_apply
    (x : Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × {i : Fin n → I // content i = ν}) :
    contentBasisOfReducedWords P n ν ω hω hprod x =
      contentNormalForm (P := P) ν (ω x.1) x.2.1 x.2.2 :=
  Module.Basis.mk_apply _ _ x

/-- Every fixed-content central corner is free over the coefficient ring. This also gives
freeness of `ContentQuiverHeckeAlgebra` for arbitrary colour types by support restriction. -/
instance : Module.Free k
    (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner :=
  .of_basis (contentBasisOfReducedWords P n ν (permCoxeterSystem n).reducedWord
    (permCoxeterSystem n).isReduced_reducedWord (permCoxeterSystem n).wordProd_reducedWord)

end QuiverHeckeAlgebra

namespace ContentQuiverHeckeAlgebra

open QuiverHeckeAlgebra

variable {I k : Type*} [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (ν : I →₀ ℕ)

/-- **The basis theorem for arbitrary colours.** The basis of `R(ν)` is indexed by a
permutation, a dot exponent vector and a colour sequence of content `ν`. The chosen reduced
expressions are unrestricted beyond reducedness and their permutation products. -/
def basisOfReducedWords
    (ω : Equiv.Perm (Fin ν.degree) → List (Fin (ν.degree - 1)))
    (hω : ∀ w, (permCoxeterSystem ν.degree).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem ν.degree).wordProd (ω w) = w) :
    Module.Basis (Equiv.Perm (Fin ν.degree) × (Fin ν.degree →₀ ℕ) × Seq ν) k
      (ContentQuiverHeckeAlgebra P ν) :=
  (contentBasisOfReducedWords (P.restrict (Function.Embedding.subtype (· ∈ ν.support)))
    ν.degree (ν.subtypeDomain (· ∈ ν.support)) ω hω hprod).reindex
      (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (Seq.supportSeqEquiv ν).symm))

/-- In the finite-support presentation, a basis vector is the crossing word followed by
its dot monomial and the idempotent of its support-valued source sequence. -/
@[simp]
theorem val_basisOfReducedWords_apply
    (ω : Equiv.Perm (Fin ν.degree) → List (Fin (ν.degree - 1)))
    (hω : ∀ w, (permCoxeterSystem ν.degree).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem ν.degree).wordProd (ω w) = w)
    (x : Equiv.Perm (Fin ν.degree) × (Fin ν.degree →₀ ℕ) × Seq ν) :
    (basisOfReducedWords P ν ω hω hprod x).val =
      ((ω x.1).map psi).prod * orderedProdEval y
        (MvPolynomial.monomial x.2.1 (1 : k)) *
          e x.2.2.toSupport := by
  simp [basisOfReducedWords]

variable {P ν} in
/-- The finite-colour realization sends the normal form with source sequence `i` to the normal
form with the same crossing word and dot exponents, and source sequence `j` with `f ∘ j = i`. -/
theorem algEquivOfEmbedding_contentNormalForm {J : Type*} [Fintype J] [DecidableEq J]
    {A' : SymmetrizableDatum J} {P' : Parameters A' k} {μ : J →₀ ℕ} (f : J ↪ I)
    (hQ : ∀ i j, P.Q (f i) (f j) = P'.Q i j) (hμ : μ.embDomain f = ν)
    (τ : List (Fin (ν.degree - 1))) (a : Fin ν.degree →₀ ℕ)
    (i : {i : Fin ν.degree → ν.support // content i = ν.subtypeDomain (· ∈ ν.support)})
    (j : {j : Fin ν.degree → J // content j = μ}) (hij : f ∘ j.val = Subtype.val ∘ i.val) :
    algEquivOfEmbedding f hQ hμ (contentNormalForm _ τ a i) = contentNormalForm μ τ a j := by
  have hj := Finsupp.supportEmbeddingOfEmbDomain_comp_eq_of_comp_eq hμ hij
  rw [← AlgEquiv.eq_symm_apply]
  apply Subtype.ext
  rw [val_algEquivOfEmbedding_symm_apply, val_contentNormalForm, val_contentNormalForm, ← hj,
    map_mul, restrictColors_e_comp]
  simp [map_list_prod, Function.comp_def]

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

private theorem crossingPolynomialFamilyMap_single_single_monomial
    (ω : Equiv.Perm (Fin ν.degree) → List (Fin (ν.degree - 1)))
    (hω : ∀ w, (permCoxeterSystem ν.degree).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem ν.degree).wordProd (ω w) = w)
    (w : Equiv.Perm (Fin ν.degree)) (j : Seq ν) (a : Fin ν.degree →₀ ℕ) :
    crossingPolynomialFamilyMap (P := P) ω
        (Pi.single w (Pi.single j (MvPolynomial.monomial a 1))) =
      basisOfReducedWords P ν ω hω hprod (w, a, j) := by
  classical
  refine Subtype.ext ?_
  rw [val_basisOfReducedWords_apply, crossingPolynomialFamilyMap, LinearMap.lsum_piSingle]
  -- The central idempotent `e(ν)` commutes past the crossing word, where it is absorbed by
  -- the sequence idempotent.
  have hcomm := fun a b => ((isMulCentral_contentIdempotent (P := P.restrict
    (Function.Embedding.subtype (· ∈ ν.support))) (n := ν.degree)
    (ν.subtypeDomain (· ∈ ν.support))).comm a).left_comm b
  simp [contentIdempotent_mul_e, Seq.content_toSupport, mul_assoc, hcomm]

private theorem crossingPolynomialFamilyMap_bijective
    (ω : Equiv.Perm (Fin ν.degree) → List (Fin (ν.degree - 1)))
    (hω : ∀ w, (permCoxeterSystem ν.degree).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem ν.degree).wordProd (ω w) = w) :
    Function.Bijective (crossingPolynomialFamilyMap (P := P) ω) := by
  classical
  rw [← LinearMap.coe_restrictScalars k]
  exact MvPolynomial.bijective_of_apply_single_monomial (basisOfReducedWords P ν ω hω hprod) _
    fun w a j => crossingPolynomialFamilyMap_single_single_monomial ω hω hprod w j a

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

/-- The family consisting of one dot monomial `y ^ a` on one sequence `j`, at one permutation
`w`, corresponds to the normal form `ψ_(ω w) y ^ a e(j)`, a vector of the fixed-content quiver
Hecke basis. -/
@[simp high]
theorem crossingPolynomialFamilyEquiv_single_single_monomial
    (ω : Equiv.Perm (Fin ν.degree) → List (Fin (ν.degree - 1)))
    (hω : ∀ w, (permCoxeterSystem ν.degree).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem ν.degree).wordProd (ω w) = w)
    (w : Equiv.Perm (Fin ν.degree)) (j : Seq ν) (a : Fin ν.degree →₀ ℕ) :
    crossingPolynomialFamilyEquiv P ω hω hprod
        (Pi.single w (Pi.single j (MvPolynomial.monomial a 1))) =
      basisOfReducedWords P ν ω hω hprod (w, a, j) :=
  crossingPolynomialFamilyMap_single_single_monomial ω hω hprod w j a

variable (P ν) [Fintype I]

/-- For finitely many colours, the comparison `R(ν) ≃ e(ν) Rₙ e(ν)` sends the basis vector
`ψ_(ω w) y ^ a e(i)` to the corresponding vector of the fixed-content quiver Hecke basis of the
corner. -/
@[simp]
theorem algEquivCorner_basisOfReducedWords
    (ω : Equiv.Perm (Fin ν.degree) → List (Fin (ν.degree - 1)))
    (hω : ∀ w, (permCoxeterSystem ν.degree).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem ν.degree).wordProd (ω w) = w)
    (x : Equiv.Perm (Fin ν.degree) × (Fin ν.degree →₀ ℕ) × Seq ν) :
    algEquivCorner P ν (basisOfReducedWords P ν ω hω hprod x) =
      contentBasisOfReducedWords P ν.degree ν ω hω hprod
        (x.1, x.2.1, Seq.equivSubtypeContent x.2.2) := by
  -- Both sides compress the same word in crossings, dots and an idempotent, and the comparison
  -- composed with the compression agrees with the compression on each generator.
  let h := (isIdempotentElem_contentIdempotent (P := P) (n := ν.degree) ν).compressAlgHom k
    (isMulCentral_contentIdempotent ν)
  let g := (algEquivCorner P ν).toAlgHom.comp
    ((isIdempotentElem_contentIdempotent _).compressAlgHom k (isMulCentral_contentIdempotent _))
  have hy : g ∘ y = h ∘ y := funext fun r => by
    simp only [g, h, Function.comp_apply, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
      IsIdempotentElem.compressAlgHom_apply, algEquivCorner_compress_y]
  have hψ (τ : List (Fin (ν.degree - 1))) : g (τ.map psi).prod = h (τ.map psi).prod := by
    simp only [map_list_prod, List.map_map]
    refine congrArg _ (List.map_congr_left fun r _ => ?_)
    simp only [g, h, Function.comp_apply, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
      IsIdempotentElem.compressAlgHom_apply, algEquivCorner_compress_psi]
  have he : g (e x.2.2.toSupport) = h (e x.2.2) := by
    simp only [g, h, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
      IsIdempotentElem.compressAlgHom_apply, algEquivCorner_compress_e]
    exact congrArg _ (congrArg e (funext (Seq.coe_toSupport_apply x.2.2)))
  have hb : basisOfReducedWords P ν ω hω hprod x =
      (isIdempotentElem_contentIdempotent _).compressAlgHom k (isMulCentral_contentIdempotent _)
        (((ω x.1).map psi).prod * orderedProdEval y (MvPolynomial.monomial x.2.1 (1 : k)) *
          e x.2.2.toSupport) := by
    rw [basisOfReducedWords, Module.Basis.reindex_apply, contentBasisOfReducedWords_apply]
    refine Subtype.ext ?_
    rw [val_contentNormalForm, IsIdempotentElem.compressAlgHom_apply,
      val_compress_psi_prod_mul_orderedProdEval_mul_e]
    simp [Seq.content_toSupport]
  rw [hb]
  change g _ = _
  rw [map_mul, map_mul, hψ, g.map_orderedProdEval, hy, he, ← AlgHom.map_orderedProdEval,
    ← map_mul, ← map_mul, contentBasisOfReducedWords_apply]
  refine Subtype.ext ?_
  rw [val_contentNormalForm, IsIdempotentElem.compressAlgHom_apply,
    val_compress_psi_prod_mul_orderedProdEval_mul_e]
  simp [Seq.content_coe]

end ContentQuiverHeckeAlgebra

end TauCeti.KLR
