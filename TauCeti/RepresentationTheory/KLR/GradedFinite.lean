/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Content.Grading
public import TauCeti.RepresentationTheory.KLR.Spanning
import TauCeti.Algebra.DirectSum.Component

/-!
# Finiteness of the homogeneous pieces of quiver Hecke algebras

Fix a reduced expression `ω w` for each permutation `w`. The straightening elements
`ψ_(ω w) y^a e(i)` are homogeneous: the crossing word on the sequence `i` has the inversion degree
`SymmetrizableDatum.permutationDegree w i`, and the dot monomial `y^a` adds `2 a_r d_(i_r)` for
each strand `r`. For homogeneous parameters they span the quiver Hecke algebra, so the piece of
degree `d` is spanned by the straightening elements of degree `d`
(`QuiverHeckeAlgebra.gradedPiece_eq_span`). Only finitely many have a given degree, because the
dot degrees `2dᵢ` are positive. Hence:

* every homogeneous piece is a finitely generated module over the coefficient ring
  (`QuiverHeckeAlgebra.instFiniteGradedPiece`);
* the pieces vanish in sufficiently negative degree
  (`QuiverHeckeAlgebra.exists_forall_lt_gradedPiece_eq_bot`).

The same holds for the fixed-content algebras `R(ν)`, whose pieces are the images of those of the
quiver Hecke algebra. These are the finiteness properties needed to define graded dimensions as
Laurent series and to apply graded Nakayama arguments. Everything holds over every commutative
ring and for all homogeneous parameters; freeness of the pieces needs the basis theorem.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.
-/

public section

noncomputable section

open MvPolynomial

namespace TauCeti.KLR.QuiverHeckeAlgebra

section Finite

variable {I : Type*} [Finite I] {A : SymmetrizableDatum I} {n : ℕ}

/-- Only finitely many triples of a permutation, a dot exponent and a colour sequence have a given
straightening degree, since every dot has positive degree. -/
private theorem finite_setOf_degree_eq (d : ℤ) :
    {x : Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I) |
      A.permutationDegree x.1 x.2.2 +
        Finsupp.weight (fun r => 2 * A.symmetrizer (x.2.2 r)) x.2.1 = d}.Finite := by
  have hfin (w : Equiv.Perm (Fin n)) (i : Fin n → I) :
      {a : Fin n →₀ ℕ | A.permutationDegree w i +
        Finsupp.weight (fun r => 2 * A.symmetrizer (i r)) a = d}.Finite :=
    (Finsupp.finite_of_nat_weight_eq (fun r => 2 * A.symmetrizer (i r))
      (fun r => by simp) (d - A.permutationDegree w i).toNat).subset fun a ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        omega
  refine (Set.finite_iUnion fun wi : Equiv.Perm (Fin n) × (Fin n → I) =>
    (hfin wi.1 wi.2).image fun a => (wi.1, a, wi.2)).subset ?_
  rintro ⟨w, a, i⟩ hx
  exact Set.mem_iUnion.mpr ⟨(w, i), a, hx, rfl⟩

end Finite

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) {n : ℕ}

/-! ### Degrees of the straightening elements -/

/-- A crossing word followed by `e(i)` has the degree computed by
`SymmetrizableDatum.wordDegree` on the source colours `i`. -/
theorem psi_prod_mul_e_mem_gradedPiece (ω : List (Fin (n - 1))) (i : Fin n → I) :
    (ω.map psi).prod * e (P := P) i ∈ gradedPiece P n (A.wordDegree ω i) := by
  induction ω with
  | nil => simpa using e_mem_gradedPiece P i
  | cons r ω ih =>
    set w := (permCoxeterSystem n).wordProd ω
    -- The colours entering the leftmost crossing are those of `i` permuted by the suffix.
    have hswap : (ω.map fun r : Fin (n - 1) =>
        Equiv.swap (⟨r, by omega⟩ : Fin n) ⟨r + 1, by omega⟩).prod = w := by
      simp only [w, permCoxeterSystem_wordProd, BraidGroup.mk_eq_strand,
        BraidGroup.mk_eq_strandSucc]
      exact congrArg List.prod
        (List.map_congr_left fun r _ => (BraidGroup.transposition_eq_swap r).symm)
    have he : (ω.map psi).prod * e (P := P) i =
        e (i ∘ ⇑w⁻¹) * ((ω.map psi).prod * e (P := P) i) := by
      rw [← mul_assoc, e_mul_psi_prod, hswap,
        show (i ∘ ⇑w⁻¹) ∘ ⇑w = i from funext fun t => by simp, mul_assoc,
        (isIdempotentElem_e P n i).eq]
    have hψ := psi_mul_e_mem_gradedPiece P r (i ∘ ⇑w⁻¹)
    simp only [Function.comp_apply, BraidGroup.mk_eq_strand, BraidGroup.mk_eq_strandSucc] at hψ
    rw [List.map_cons, List.prod_cons, mul_assoc, he, ← mul_assoc, A.wordDegree_cons]
    exact SetLike.mul_mem_graded hψ ih

/-- A dot monomial `y^a` followed by `e(i)` has degree `∑ᵣ 2 aᵣ d_(iᵣ)`. -/
theorem orderedProdEval_monomial_mul_e_mem_gradedPiece (a : Fin n →₀ ℕ) (i : Fin n → I) :
    orderedProdEval y (monomial a (1 : k)) * e (P := P) i ∈
      gradedPiece P n (Finsupp.weight (fun r => 2 * A.symmetrizer (i r)) a) := by
  rw [orderedProdEval_mul_eq_of_mul_eq (x' := fun r => y r * e (P := P) i)
    (fun r => by rw [mul_assoc, (isIdempotentElem_e P n i).eq])
    (fun r => (commute_y_e r i).mul_left (Commute.refl _))]
  have hy := orderedProdEval_mem_of_isWeightedHomogeneous (𝒜 := gradedPiece P n)
    (Nat.castAddMonoidHom ℤ) (x := fun r => y r * e (P := P) i)
    (fun r => by simpa using y_mul_e_mem_gradedPiece P r i)
    (isWeightedHomogeneous_monomial (fun r => 2 * A.symmetrizer (i r)) a (1 : k) rfl)
  simpa using SetLike.mul_mem_graded hy (e_mem_gradedPiece P i)

/-- The straightening element `ψ_ω y^a e(i)` is homogeneous of the crossing degree of `ω` on `i`
plus the degree of the dot monomial. -/
theorem psi_prod_mul_monomial_mul_e_mem_gradedPiece (ω : List (Fin (n - 1))) (a : Fin n →₀ ℕ)
    (i : Fin n → I) :
    (ω.map psi).prod * orderedProdEval y (monomial a (1 : k)) * e (P := P) i ∈
      gradedPiece P n (A.wordDegree ω i + Finsupp.weight (fun r => 2 * A.symmetrizer (i r)) a) := by
  have hc : Commute (e (P := P) i) (orderedProdEval y (monomial a (1 : k))) :=
    commute_orderedProdEval (fun r => (commute_y_e r i).symm) _
  have hy : orderedProdEval y (monomial a (1 : k)) * e (P := P) i =
      e i * (orderedProdEval y (monomial a (1 : k)) * e (P := P) i) := by
    rw [← mul_assoc, hc.eq, mul_assoc, (isIdempotentElem_e P n i).eq]
  rw [mul_assoc, hy, ← mul_assoc]
  exact SetLike.mul_mem_graded (psi_prod_mul_e_mem_gradedPiece P ω i)
    (orderedProdEval_monomial_mul_e_mem_gradedPiece P a i)

/-! ### Spanning and finiteness of the pieces -/

variable [Fact P.IsHomogeneous]

/-- **Homogeneous straightening.** For homogeneous parameters and any choice of reduced
expressions `ω w`, the piece of degree `d` is spanned by the elements `ψ_(ω w) y^a e(i)` of
degree `d`. -/
theorem gradedPiece_eq_span (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w) (d : ℤ) :
    gradedPiece P n d = Submodule.span k {z | ∃ (w : Equiv.Perm (Fin n)) (a : Fin n →₀ ℕ)
      (i : Fin n → I), A.permutationDegree w i +
        Finsupp.weight (fun r => 2 * A.symmetrizer (i r)) a = d ∧
      ((ω w).map psi).prod * orderedProdEval y (monomial a (1 : k)) * e (P := P) i = z} := by
  rw [← TauCeti.span_image_eq_of_span_range_eq_top (gradedPiece P n)
    (fun x : Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I) =>
      ((ω x.1).map psi).prod * orderedProdEval y (monomial x.2.1 (1 : k)) * e (P := P) x.2.2)
    (fun x => A.permutationDegree x.1 x.2.2 +
      Finsupp.weight (fun r => 2 * A.symmetrizer (x.2.2 r)) x.2.1)
    (fun x => by
      have hx := psi_prod_mul_monomial_mul_e_mem_gradedPiece P (ω x.1) x.2.1 x.2.2
      rwa [A.wordDegree_eq_permutationDegree _ (hω x.1), hprod] at hx)
    (span_psi_mul_monomial_mul_e_eq_top ω hω hprod) d]
  congr 1
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists]

/-- For homogeneous parameters, every homogeneous piece of the quiver Hecke algebra is a finitely
generated module over the coefficient ring. -/
instance instFiniteGradedPiece (d : ℤ) : Module.Finite k (gradedPiece P n d) := by
  choose ω hω using (permCoxeterSystem n).exists_isReduced
  rw [Module.Finite.iff_fg, gradedPiece_eq_span P ω (fun w => (hω w).1)
    (fun w => (hω w).2.symm) d]
  refine Submodule.fg_span (((finite_setOf_degree_eq (A := A) d).image fun x =>
    ((ω x.1).map psi).prod * orderedProdEval y (monomial x.2.1 (1 : k)) *
      e (P := P) x.2.2).subset ?_)
  rintro _ ⟨w, a, i, hd, rfl⟩
  exact ⟨(w, a, i), hd, rfl⟩

/-- For homogeneous parameters, the homogeneous pieces of the quiver Hecke algebra vanish in
sufficiently negative degree. -/
theorem exists_forall_lt_gradedPiece_eq_bot :
    ∃ N : ℤ, ∀ d < N, gradedPiece P n d = ⊥ := by
  obtain ⟨N, hN⟩ := (Set.finite_range fun wi : Equiv.Perm (Fin n) × (Fin n → I) =>
    A.permutationDegree wi.1 wi.2).bddBelow
  refine ⟨N, fun d hd => ?_⟩
  choose ω hω using (permCoxeterSystem n).exists_isReduced
  rw [gradedPiece_eq_span P ω (fun w => (hω w).1) (fun w => (hω w).2.symm) d,
    Submodule.span_eq_bot]
  rintro _ ⟨w, a, i, hwi, rfl⟩
  have hle : N ≤ A.permutationDegree w i := hN ⟨(w, i), rfl⟩
  omega

/-! ### Fixed-content algebras -/

/-- Each homogeneous piece of a fixed-content algebra `R(ν)` is the image of the piece of the
same degree of the quiver Hecke algebra under the content projection. -/
theorem contentGradedPiece_eq_map (ν : I →₀ ℕ) (d : ℤ) :
    contentGradedPiece P (n := n) ν d =
      (gradedPiece P n d).map (contentProjection P ν).toLinearMap := by
  refine le_antisymm (fun x hx => ?_) (Submodule.map_le_iff_le_comap.mpr fun y hy => ?_)
  · obtain ⟨y, hy, rfl⟩ := contentProjection_surjective_on_piece P ν d x hx
    exact ⟨y, hy, rfl⟩
  · exact (contentProjection P ν).map_mem hy

/-- For homogeneous parameters, every homogeneous piece of a fixed-content algebra `R(ν)` is a
finitely generated module over the coefficient ring. -/
instance instFiniteContentGradedPiece (ν : I →₀ ℕ) (d : ℤ) :
    Module.Finite k (contentGradedPiece P (n := n) ν d) := by
  rw [Module.Finite.iff_fg, contentGradedPiece_eq_map]
  exact (Module.Finite.iff_fg.mp inferInstance).map _

/-- For homogeneous parameters, the homogeneous pieces of a fixed-content algebra `R(ν)` vanish in
sufficiently negative degree. -/
theorem exists_forall_lt_contentGradedPiece_eq_bot (ν : I →₀ ℕ) :
    ∃ N : ℤ, ∀ d < N, contentGradedPiece P (n := n) ν d = ⊥ := by
  obtain ⟨N, hN⟩ := exists_forall_lt_gradedPiece_eq_bot P (n := n)
  exact ⟨N, fun d hd => by rw [contentGradedPiece_eq_map, hN d hd, Submodule.map_bot]⟩

end TauCeti.KLR.QuiverHeckeAlgebra
