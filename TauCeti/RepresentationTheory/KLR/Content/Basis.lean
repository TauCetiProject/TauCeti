/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.KLR.Basis
public import TauCeti.RepresentationTheory.KLR.Content.Spanning
public import TauCeti.RepresentationTheory.KLR.Content.Restrict

/-!
# Bases of fixed-content quiver Hecke algebras

Restricting the quiver Hecke basis to sequences of content `ν` gives a basis of the
central corner `e(ν) Rₙ e(ν)`. The basis vector at `(w, a, i)` is `ψ_ω y^a e(i)`, for any
chosen reduced word `ω` of `w`.

For an arbitrary colour set, `ContentQuiverHeckeAlgebra P ν` is defined using the finite
support of `ν`. Its basis is indexed by permutations, exponent vectors and `Seq ν`,
so the basis theorem holds without a finiteness assumption on the colour set.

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

include hω hprod in
/-- Normal forms of a fixed content are independent in the corresponding central corner. -/
theorem linearIndependent_contentNormalForm :
    LinearIndependent k (fun x : Equiv.Perm (Fin n) × (Fin n →₀ ℕ) ×
      {i : Fin n → I // content i = ν} =>
        contentNormalForm (P := P) ν (ω x.1) x.2.1 x.2.2) := by
  let idx : (Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × {i : Fin n → I // content i = ν}) →
      (Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I)) :=
    fun x => (x.1, x.2.1, x.2.2.val)
  have hinj : Function.Injective idx := by
    intro x z h
    simp only [idx, Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 (Subtype.ext h.2.2))
  apply LinearIndependent.of_comp (isIdempotentElem_contentIdempotent
    (P := P) (n := n) ν).cornerValLinearMap
  simpa only [Function.comp_def, IsIdempotentElem.cornerValLinearMap_apply,
    val_contentNormalForm, idx] using
    (linearIndependent_psi_mul_monomial_mul_e P n ω hω hprod).comp idx hinj

/-- The quiver Hecke basis restricted to a prescribed content is a basis of its central
corner, for any choice of reduced expressions. -/
def contentBasisOfReducedWords :
    Module.Basis (Equiv.Perm (Fin n) × (Fin n →₀ ℕ) ×
      {i : Fin n → I // content i = ν}) k
      (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner :=
  Module.Basis.mk (linearIndependent_contentNormalForm P n ν ω hω hprod)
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

/-- Fixed-content sequences are equivalently sequences in their finite support with the
restricted multiplicities. Keep the original strand type to avoid casts in normal forms. -/
private def supportSeqEquiv :
    Seq ν ≃ {i : Fin ν.degree → ν.support // content i = ν.subtypeDomain (· ∈ ν.support)} where
  toFun i := ⟨fun r => ⟨i r, i.apply_mem_support r⟩, by
    ext c
    simpa only [content_apply, Finsupp.subtypeDomain_apply, Subtype.ext_iff] using
      i.card_filter_apply_eq c.val⟩
  invFun j := Seq.ofContent (Subtype.val ∘ j.val) (by
    have h := content_comp (Subtype.val : ν.support → I) j.val
    rw [j.property] at h
    exact h.trans (ν.mapDomain_subtypeDomain_of_support_subset _ (fun _ h => h)))
  left_inv i := by
    apply Seq.ext
    intro r
    simp only [Seq.coe_ofContent, Function.comp_apply]
  right_inv j := by
    apply Subtype.ext
    funext r
    apply Subtype.ext
    simp only [Seq.coe_ofContent, Function.comp_apply]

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
      (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (supportSeqEquiv ν).symm))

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
  simp [basisOfReducedWords, supportSeqEquiv]

end ContentQuiverHeckeAlgebra

end TauCeti.KLR
