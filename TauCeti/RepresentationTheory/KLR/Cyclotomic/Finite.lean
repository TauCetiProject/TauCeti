/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Integral
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Basic
public import TauCeti.RepresentationTheory.KLR.Spanning

/-!
# Finite generation of cyclotomic quiver Hecke algebras

The cyclotomic algebra on finitely many colours is a finite module over its coefficient
ring, for every choice of parameters. The same holds for each fixed-content block.
No field, domain, Noetherian, homogeneity or filteredness assumption is needed.

The dots generate a finite module by their integrality. Reduced-crossing spanning then
expresses the whole quotient as a finite sum of linear images of this dot subalgebra,
one for each permutation and source sequence. This argument requires only spanning,
not the independence or faithfulness of the polynomial representation.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, Lemma 4.3 and Corollary 4.4.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2, for reduced-crossing
  spanning.
-/

public section

noncomputable section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra _root_.MvPolynomial

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ} {Λ : I → ℕ}

private def crossingDotMap (ω : List (Fin (n - 1))) (i : Fin n → I) :
    Algebra.adjoin k (Set.range (mkAlgHom (Λ := Λ) ∘ y (P := P) (n := n))) →ₗ[k]
      CyclotomicQuiverHeckeAlgebra P n Λ :=
  (LinearMap.mulRight k (mkAlgHom (e i))).comp
    ((LinearMap.mulLeft k (mkAlgHom ((ω.map psi).prod))).comp
      (Subalgebra.val _).toLinearMap)

private theorem iSup_range_crossingDotMap_eq_top
    (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w) :
    (⨆ (w : Equiv.Perm (Fin n)) (i : Fin n → I),
      (crossingDotMap (P := P) (Λ := Λ) (ω w) i).range) = ⊤ := by
  classical
  let S := ⨆ (w : Equiv.Perm (Fin n)) (i : Fin n → I),
    (crossingDotMap (P := P) (Λ := Λ) (ω w) i).range
  rw [Submodule.eq_top_iff', mkAlgHom_surjective.forall]
  intro a
  have ha := span_psi_mul_monomial_mul_e_eq_top (P := P) ω hω hprod
  have hmem : a ∈ Submodule.span k (Set.range fun x :
      Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I) =>
      ((ω x.1).map (psi (P := P))).prod * orderedProdEval y (monomial x.2.1 (1 : k)) *
        e x.2.2) := ha ▸ Submodule.mem_top
  induction hmem using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨⟨w, d, i⟩, rfl⟩ := ha
    have hp : mkAlgHom (Λ := Λ) (orderedProdEval (y (P := P)) (monomial d (1 : k))) ∈
        Algebra.adjoin k (Set.range (mkAlgHom (Λ := Λ) ∘ y (P := P))) := by
      rw [AlgHom.map_orderedProdEval]
      apply Subalgebra.orderedProdEval_mem
      intro r
      exact Algebra.subset_adjoin ⟨r, rfl⟩
    apply Submodule.mem_iSup_of_mem w
    apply Submodule.mem_iSup_of_mem i
    exact ⟨⟨_, hp⟩, by simp [crossingDotMap, map_mul]⟩
  | zero => simp
  | add a b _ _ ha hb => simpa only [map_add] using S.add_mem ha hb
  | smul r a _ ha => simpa only [map_smul] using S.smul_mem r ha

/-- Every cyclotomic quiver Hecke algebra on finitely many colours is a finite module over
its coefficient ring, for all parameters and every dominant weight. -/
instance : Module.Finite k (CyclotomicQuiverHeckeAlgebra P n Λ) := by
  classical
  choose ω hω hprod using (permCoxeterSystem n).exists_isReduced
  have := finite_adjoin_range_mkAlgHom_y (P := P) (n := n) (Λ := Λ)
  apply Module.Finite.of_fg_top
  rw [← iSup_range_crossingDotMap_eq_top ω hω (fun w => (hprod w).symm)]
  exact Submodule.fg_iSup _ fun w => Submodule.fg_iSup _ fun i => Submodule.fg_range _

/-- Each fixed-content cyclotomic quotient is finite over the coefficient ring. -/
instance (ν : I →₀ ℕ) : Module.Finite k
    (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) ν).Corner :=
  .of_surjective
    ((isIdempotentElem_mkAlgHom_contentIdempotent ν).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent ν)).toLinearMap
    (IsIdempotentElem.compressAlgHom_surjective _ _ _)

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
