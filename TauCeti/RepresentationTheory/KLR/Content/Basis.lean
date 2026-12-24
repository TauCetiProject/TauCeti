/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.KLR.Basis
public import TauCeti.RepresentationTheory.KLR.Content.Spanning
public import TauCeti.RepresentationTheory.KLR.Content.Restrict.Basic
public import TauCeti.RepresentationTheory.KLR.Content.Scalars

/-!
# Bases of fixed-content quiver Hecke algebras

Restricting the quiver Hecke basis to sequences of content `ν` gives a basis of the
central corner `e(ν) Rₙ e(ν)`. The basis vector at `(w, a, i)` is `ψ_ω y^a e(i)`, for any
chosen reduced word `ω` of `w`.

For an arbitrary colour set, `ContentQuiverHeckeAlgebra P ν` is defined using the finite
support of `ν`. Its basis is indexed by permutations, exponent vectors and `Seq ν`,
so the basis theorem holds without a finiteness assumption on the colour set.

Grouping the basis by crossing word, `contentCrossingPolynomialFamilyEquiv` writes every
element of `R(ν)` uniquely as `∑_w ψ_(ω w) f_w(y)` for fixed-content polynomial families `f_w`,
linearly over the invariant fixed-content families.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3,
  Propositions 3.7–3.8.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3.
-/

public section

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

variable {P} {ν}

/-- The map sending a family `f` of fixed-content polynomial families indexed by permutations
to `∑_w ψ_(ω w) f_w(y)` in `R(ν)`, linear over the invariant fixed-content families. -/
private def contentCrossingPolynomialFamilyMap
    (ω : Equiv.Perm (Fin ν.degree) → List (Fin (ν.degree - 1))) :
    (Equiv.Perm (Fin ν.degree) → Seq ν → MvPolynomial (Fin ν.degree) k) →ₗ[
      contentPolynomialInvariants ν k]
      (isIdempotentElem_contentIdempotent (P := P) (n := ν.degree) ν).Corner :=
  let φ : (Seq ν → MvPolynomial (Fin ν.degree) k) →ₐ[contentPolynomialInvariants ν k]
      (isIdempotentElem_contentIdempotent (P := P) (n := ν.degree) ν).Corner :=
    { (contentPolynomialFamilyMap P ν).toRingHom with
      commutes' := fun f => by
        simp [algebraMap_contentPolynomialInvariants_apply, Subalgebra.algebraMap_apply] }
  LinearMap.lsum (contentPolynomialInvariants ν k) _ (contentPolynomialInvariants ν k) fun w =>
    LinearMap.mulLeft _ ((isIdempotentElem_contentIdempotent ν).compressAlgHom k
      (isMulCentral_contentIdempotent ν) ((ω w).map psi).prod) ∘ₗ φ.toLinearMap

private theorem contentCrossingPolynomialFamilyMap_apply
    (ω : Equiv.Perm (Fin ν.degree) → List (Fin (ν.degree - 1)))
    (f : Equiv.Perm (Fin ν.degree) → Seq ν → MvPolynomial (Fin ν.degree) k) :
    contentCrossingPolynomialFamilyMap (P := P) ω f =
      ∑ w, (isIdempotentElem_contentIdempotent ν).compressAlgHom k
        (isMulCentral_contentIdempotent ν) ((ω w).map psi).prod *
          contentPolynomialFamilyMap P ν (f w) := by
  simp [contentCrossingPolynomialFamilyMap, LinearMap.sum_apply]

private theorem contentCrossingPolynomialFamilyMap_single_single_monomial
    (ω : Equiv.Perm (Fin ν.degree) → List (Fin (ν.degree - 1)))
    (w : Equiv.Perm (Fin ν.degree)) (j : Seq ν) (a : Fin ν.degree →₀ ℕ) :
    contentCrossingPolynomialFamilyMap (P := P) ω
        (Pi.single w (Pi.single j (MvPolynomial.monomial a 1))) =
      contentNormalForm (P := P) ν (ω w) a (Seq.equivSubtypeContent j) := by
  rw [contentCrossingPolynomialFamilyMap, LinearMap.lsum_piSingle]
  refine Subtype.ext ?_
  simp [contentPolynomialFamilyMap_single, val_contentNormalForm, mul_assoc,
    ((isMulCentral_contentIdempotent ν).comm _).left_comm]

private theorem contentCrossingPolynomialFamilyMap_bijective
    (ω : Equiv.Perm (Fin ν.degree) → List (Fin (ν.degree - 1)))
    (hω : ∀ w, (permCoxeterSystem ν.degree).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem ν.degree).wordProd (ω w) = w) :
    Function.Bijective (contentCrossingPolynomialFamilyMap (P := P) ω) := by
  classical
  -- The map sends the product of the monomial bases to the fixed-content basis.
  let b := Pi.basis fun _ : Equiv.Perm (Fin ν.degree) =>
    Pi.basis fun _ : Seq ν => MvPolynomial.basisMonomials (Fin ν.degree) k
  let e : (Σ _ : Equiv.Perm (Fin ν.degree), Σ _ : Seq ν, Fin ν.degree →₀ ℕ) ≃
      Equiv.Perm (Fin ν.degree) × (Fin ν.degree →₀ ℕ) ×
        {i : Fin ν.degree → I // content i = ν} :=
    (Equiv.sigmaEquivProd _ _).trans <| Equiv.prodCongr (.refl _) <|
      ((Equiv.sigmaEquivProd _ _).trans (Equiv.prodComm _ _)).trans
        (Equiv.prodCongr (.refl _) Seq.equivSubtypeContent)
  have h : (contentCrossingPolynomialFamilyMap (P := P) ω).restrictScalars k =
      (b.equiv (contentBasisOfReducedWords P ν.degree ν ω hω hprod) e).toLinearMap := by
    refine b.ext fun x => ?_
    rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply, contentBasisOfReducedWords_apply,
      LinearMap.restrictScalars_apply]
    simp only [b, Pi.basis_apply]
    simpa [e] using
      contentCrossingPolynomialFamilyMap_single_single_monomial ω x.1 x.2.1 x.2.2
  rw [← LinearMap.coe_restrictScalars k, h]
  exact (b.equiv (contentBasisOfReducedWords P ν.degree ν ω hω hprod) e).bijective

variable (P) in
/-- **Expansion of `R(ν)` along crossings with fixed-content polynomial coefficients.** For any
reduced word `ω w` of each permutation `w`, every element of `R(ν)` is uniquely
`∑_w ψ_(ω w) f_w(y)` for fixed-content polynomial families `f_w`. The equivalence is linear over
the invariant fixed-content families, which act centrally on `R(ν)` and by multiplication on the
families. -/
def contentCrossingPolynomialFamilyEquiv
    (ω : Equiv.Perm (Fin ν.degree) → List (Fin (ν.degree - 1)))
    (hω : ∀ w, (permCoxeterSystem ν.degree).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem ν.degree).wordProd (ω w) = w) :
    (Equiv.Perm (Fin ν.degree) → Seq ν → MvPolynomial (Fin ν.degree) k) ≃ₗ[
      contentPolynomialInvariants ν k]
      (isIdempotentElem_contentIdempotent (P := P) (n := ν.degree) ν).Corner :=
  .ofBijective (contentCrossingPolynomialFamilyMap ω)
    (contentCrossingPolynomialFamilyMap_bijective ω hω hprod)

/-- The equivalence sends a family of fixed-content polynomial families `f` to the compression
of `∑_w ψ_(ω w) f_w(y)`. -/
@[simp]
theorem contentCrossingPolynomialFamilyEquiv_apply
    (ω : Equiv.Perm (Fin ν.degree) → List (Fin (ν.degree - 1)))
    (hω : ∀ w, (permCoxeterSystem ν.degree).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem ν.degree).wordProd (ω w) = w)
    (f : Equiv.Perm (Fin ν.degree) → Seq ν → MvPolynomial (Fin ν.degree) k) :
    contentCrossingPolynomialFamilyEquiv P ω hω hprod f =
      ∑ w, (isIdempotentElem_contentIdempotent ν).compressAlgHom k
        (isMulCentral_contentIdempotent ν) ((ω w).map psi).prod *
          contentPolynomialFamilyMap P ν (f w) :=
  contentCrossingPolynomialFamilyMap_apply ω f

/-- The family consisting of one dot monomial `y ^ a` on one sequence `j`, at one permutation
`w`, corresponds to the normal form `ψ_(ω w) y ^ a e(j)`, a vector of the fixed-content quiver
Hecke basis. -/
@[simp high]
theorem contentCrossingPolynomialFamilyEquiv_single_single_monomial
    (ω : Equiv.Perm (Fin ν.degree) → List (Fin (ν.degree - 1)))
    (hω : ∀ w, (permCoxeterSystem ν.degree).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem ν.degree).wordProd (ω w) = w)
    (w : Equiv.Perm (Fin ν.degree)) (j : Seq ν) (a : Fin ν.degree →₀ ℕ) :
    contentCrossingPolynomialFamilyEquiv P ω hω hprod
        (Pi.single w (Pi.single j (MvPolynomial.monomial a 1))) =
      contentBasisOfReducedWords P ν.degree ν ω hω hprod (w, a, Seq.equivSubtypeContent j) := by
  rw [contentCrossingPolynomialFamilyEquiv, LinearEquiv.ofBijective_apply,
    contentBasisOfReducedWords_apply]
  exact contentCrossingPolynomialFamilyMap_single_single_monomial ω w j a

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
          e (fun r => (⟨x.2.2 r, x.2.2.apply_mem_support r⟩ : ν.support)) := by
  simp [basisOfReducedWords]

end ContentQuiverHeckeAlgebra

end TauCeti.KLR
