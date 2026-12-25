/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Content.Basis
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Restrict
import TauCeti.LinearAlgebra.Multilinear.Span
import TauCeti.RepresentationTheory.KLR.Cyclotomic.BaseChange
import TauCeti.RepresentationTheory.KLR.Cyclotomic.Integral
import TauCeti.RepresentationTheory.KLR.Parameters.Universal.Basic
import TauCeti.RingTheory.Adjoin.Polynomial.Basic

/-!
# Finite PBW spanning families in cyclotomic quiver Hecke algebras

Monic dot relations truncate the exponents in the ordinary quiver Hecke spanning family.
Choosing the relations over the universal coefficient ring gives bounds that work after
every specialization. In a fixed-content block the construction uses only the finite
support of the content. It works for arbitrary parameters over every commutative ring.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, Lemma 4.3 and Corollary 4.4.
-/

public section

noncomputable section

open Polynomial MvPolynomial

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {Λ : I → ℕ} {n : ℕ}

/-- Individual monic dot relations reduce every dot monomial to bounded dot monomials. -/
private theorem mkAlgHom_orderedProdEval_monomial_mem_span
    (p : Fin n → k[X]) (hp : ∀ r, (p r).Monic)
    (hz : ∀ r, Polynomial.aeval (mkAlgHom (Λ := Λ) (y (P := P) r)) (p r) = 0)
    (a : Fin n →₀ ℕ) :
    mkAlgHom (Λ := Λ) (orderedProdEval (y (P := P)) (MvPolynomial.monomial a (1 : k))) ∈
      Submodule.span k (Set.range fun b : ∀ r, Fin (p r).natDegree =>
        mkAlgHom (Λ := Λ) (orderedProdEval (y (P := P))
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun r => (b r).val) (1 : k)))) := by
  classical
  let x (r : Fin n) := mkAlgHom (Λ := Λ) (y (P := P) r)
  let S (r : Fin n) : Set (CyclotomicQuiverHeckeAlgebra P n Λ) :=
    Set.range fun b : Fin (p r).natDegree => x r ^ b.val
  let product := MultilinearMap.mkPiAlgebraFin k n (CyclotomicQuiverHeckeAlgebra P n Λ)
  have hx (r : Fin n) : x r ^ a r ∈ Submodule.span k (S r) := by
    simpa only [aeval_X_pow] using (hp r).aeval_mem_span_pow (hz r) (Polynomial.X ^ a r)
  have hset : product '' Set.univ.pi S ⊆ Set.range
      (fun b : ∀ r, Fin (p r).natDegree => (List.ofFn fun r => x r ^ (b r).val).prod) := by
    rintro _ ⟨z, hz', rfl⟩
    choose b hb using fun r => hz' r (Set.mem_univ r)
    exact ⟨b, by simp only [product, MultilinearMap.mkPiAlgebraFin_apply, hb]⟩
  simpa only [orderedProdEval_monomial, one_smul, map_list_prod, List.map_ofFn, Function.comp_def,
    map_pow, Finsupp.coe_equivFunOnFinite_symm, product, MultilinearMap.mkPiAlgebraFin_apply] using
    Submodule.span_mono hset (product.map_mem_span_image_pi S hx)

/-- Monic dot annihilators give a spanning family of cyclotomic PBW words with bounded
dot exponents. Each exponent is strictly below the corresponding prescribed bound. -/
theorem span_range_contentMkAlgHom_bounded_normalForm_eq_top (ν : I →₀ ℕ)
    (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w)
    (b : Fin n → ℕ) (p : Fin n → k[X]) (hp : ∀ r, (p r).Monic)
    (hz : ∀ r, Polynomial.aeval (mkAlgHom (Λ := Λ) (y (P := P) r)) (p r) = 0)
    (hb : ∀ r, (p r).natDegree ≤ b r) :
    Submodule.span k (Set.range fun x : Equiv.Perm (Fin n) × (∀ r, Fin (b r)) ×
      {i : Fin n → I // content i = ν} =>
        contentMkAlgHom (Λ := Λ) ν (contentNormalForm (P := P) ν (ω x.1)
          (Finsupp.equivFunOnFinite.symm fun r => (x.2.1 r).val) x.2.2)) = ⊤ := by
  apply eq_top_iff.mpr
  have hsurj : Function.Surjective (contentMkAlgHom (P := P) (n := n) (Λ := Λ) ν).toLinearMap :=
    contentMkAlgHom_surjective ν
  rw [← LinearMap.range_eq_top.mpr hsurj,
    ← Submodule.map_top, ← span_range_contentNormalForm_eq_top (P := P) ν ω hω hprod,
    Submodule.map_span_le]
  rintro _ ⟨⟨w, a, i⟩, rfl⟩
  simp only [AlgHom.toLinearMap_apply]
  let he := isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) ν
  let L := he.compressLinearMap (R := k) ∘ₗ
    LinearMap.mulLeftRight k (mkAlgHom (Λ := Λ) (((ω w).map (psi (P := P))).prod),
      mkAlgHom (Λ := Λ) (e i.val))
  have hL (a' : Fin n →₀ ℕ) :
      L (mkAlgHom (Λ := Λ) (orderedProdEval (y (P := P)) (MvPolynomial.monomial a' (1 : k)))) =
        contentMkAlgHom (Λ := Λ) ν (contentNormalForm (P := P) ν (ω w) a' i) := by
    apply Subtype.ext
    simp only [L, LinearMap.comp_apply, LinearMap.mulLeftRight_apply,
      IsIdempotentElem.compressLinearMap_apply]
    rw [he.val_compress_of_commute ((isMulCentral_mkAlgHom_contentIdempotent ν).comm _),
      val_contentMkAlgHom_apply, val_contentNormalForm]
    simp only [← map_mul]
    congr 1
    rw [← mul_assoc _ _ (e i.val), (isMulCentral_contentIdempotent ν).comm
      (((ω w).map psi).prod * orderedProdEval y (MvPolynomial.monomial a' (1 : k))), mul_assoc,
      contentIdempotent_mul_e, ite_eq_left i.property]
  rw [← hL]
  refine IsMemLE.le_iff_mem_imp_mem.mp ?_ (Submodule.mem_map_of_mem
    (mkAlgHom_orderedProdEval_monomial_mem_span p hp hz a))
  rw [Submodule.map_span_le]
  rintro _ ⟨d, rfl⟩
  rw [hL]
  exact Submodule.subset_span ⟨(w, fun r => Fin.castLE (hb r) (d r), i), rfl⟩

/-- The degrees of monic dot annihilators can be bounded uniformly in the coefficient ring
and parameter family, by specializing annihilators from the universal coefficient ring. -/
private theorem exists_uniform_monic_dot_bounds (A : SymmetrizableDatum I) (Λ : I → ℕ) (n : ℕ) :
    ∃ b : Fin n → ℕ, ∀ (k : Type*) [CommRing k] (P : Parameters A k),
      ∃ p : Fin n → k[X], (∀ r, (p r).Monic) ∧
        (∀ r, Polynomial.aeval (mkAlgHom (Λ := Λ) (y (P := P) r)) (p r) = 0) ∧
        ∀ r, (p r).natDegree ≤ b r := by
  classical
  have hex (r : Fin n) : ∃ p : (UniversalCoefficients A)[X], p.Monic ∧
      Polynomial.aeval (mkAlgHom (Λ := Λ) (y (P := Parameters.universal A) r)) p = 0 := by
    obtain ⟨p, hp, hz⟩ := exists_monic_forall_aeval_mkAlgHom_y_eq_zero
      (Parameters.universal A) Λ r
    exact ⟨p, hp, hz n r.isLt⟩
  choose p hp hz using hex
  refine ⟨fun r => (p r).natDegree, fun k _ P => ?_⟩
  let f := P.specialization
  let g := map (n := n) (Λ := Λ) f P.map_universal_specialization
  have hcomp : (algebraMap k (CyclotomicQuiverHeckeAlgebra P n Λ)).comp f =
      g.comp (algebraMap (UniversalCoefficients A) _) :=
    RingHom.ext fun a => (map_algebraMap f P.map_universal_specialization a).symm
  refine ⟨fun r => (p r).map f, fun r => (hp r).map f, fun r => ?_, fun _ => natDegree_map_le⟩
  simpa only [g, map_mkAlgHom, QuiverHeckeAlgebra.map_y, hz r, map_zero] using
    (map_aeval_eq_aeval_map hcomp (p r) (mkAlgHom (y r))).symm

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

namespace TauCeti.KLR.ContentCyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra CyclotomicQuiverHeckeAlgebra

variable {I : Type*} [DecidableEq I]

/-- For fixed Cartan datum, weight and content, one finite set of PBW indices spans the
cyclotomic quiver Hecke block for every coefficient ring and every parameter family.
The exponent bounds are also independent of the choice of reduced expressions. -/
theorem exists_span_range_bounded_basisOfReducedWords_eq_top
    (A : SymmetrizableDatum I) (Λ : I → ℕ) (ν : I →₀ ℕ) :
    ∃ b : Fin ν.degree → ℕ, ∀ (k : Type*) [CommRing k] (P : Parameters A k)
      (ω : Equiv.Perm (Fin ν.degree) → List (Fin (ν.degree - 1)))
      (hω : ∀ w, (permCoxeterSystem ν.degree).IsReduced (ω w))
      (hprod : ∀ w, (permCoxeterSystem ν.degree).wordProd (ω w) = w),
      Submodule.span k (Set.range fun x : Equiv.Perm (Fin ν.degree) ×
        (∀ r, Fin (b r)) × Seq ν =>
          (contentMkAlgHom (Λ := fun c : ν.support => Λ c) (ν.subtypeDomain (· ∈ ν.support))
            (ContentQuiverHeckeAlgebra.basisOfReducedWords P ν ω hω hprod
              (x.1, Finsupp.equivFunOnFinite.symm (fun r => (x.2.1 r).val), x.2.2)) :
                ContentCyclotomicQuiverHeckeAlgebra P Λ ν)) = ⊤ := by
  let f : ν.support ↪ I := Function.Embedding.subtype _
  obtain ⟨b, hb⟩ := exists_uniform_monic_dot_bounds (A.restrict f) (fun c => Λ c) ν.degree
  refine ⟨b, fun k _ P ω hω hprod => ?_⟩
  let P' := P.restrict f
  obtain ⟨p, hp, hz, hdeg⟩ := hb k P'
  rw [← span_range_contentMkAlgHom_bounded_normalForm_eq_top
    (P := P') (ν.subtypeDomain (· ∈ ν.support)) ω hω hprod b p hp hz hdeg]
  congr 1
  ext z
  have hword (w : Equiv.Perm (Fin ν.degree)) (a : Fin ν.degree →₀ ℕ) (i : Seq ν) :
      ContentQuiverHeckeAlgebra.basisOfReducedWords P ν ω hω hprod (w, a, i) =
        contentNormalForm (P := P') (ν.subtypeDomain (· ∈ ν.support)) (ω w) a
          (Seq.supportSeqEquiv ν i) := by
    apply Subtype.ext
    simp only [ContentQuiverHeckeAlgebra.val_basisOfReducedWords_apply, val_contentNormalForm,
      Seq.val_supportSeqEquiv_apply, P', f]
  simp only [Set.mem_range, Prod.exists, hword]
  exact ⟨fun ⟨w, a, i, hi⟩ => ⟨w, a, Seq.supportSeqEquiv ν i, hi⟩,
    fun ⟨w, a, i, hi⟩ => ⟨w, a, (Seq.supportSeqEquiv ν).symm i, by simpa only
      [Equiv.apply_symm_apply] using hi⟩⟩

end TauCeti.KLR.ContentCyclotomicQuiverHeckeAlgebra
