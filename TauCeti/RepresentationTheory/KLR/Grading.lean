/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Group.List.OrderedProd
public import TauCeti.RepresentationTheory.KLR.CrossingDegree
public import TauCeti.RepresentationTheory.KLR.Presentation
public import TauCeti.RingTheory.GradedAlgebra.Generators

import TauCeti.Algebra.DirectSum.Supported

/-!
# The integer grading of the quiver Hecke algebra

A bare crossing `ψᵣ` has no degree: its degree depends on the colours it crosses. The
homogeneous generators are the coloured generators `g e(i)`, a presentation generator followed
by a sequence idempotent. The idempotent `e(i)` has degree `0`, the dot `yᵣ e(i)` has degree
`2d_(iᵣ)`, and the crossing `ψᵣ e(i)` has degree `-(α_(iᵣ), α_(iᵣ₊₁))`
(`SymmetrizableDatum.crossingDegree`). The piece `gradedPiece P n d` is the span of words in
coloured generators of total degree `d`.

These pieces are always closed under multiplication. For homogeneous parameters they form a
genuine grading: every defining relation, multiplied on the right by a sequence idempotent, is
homogeneous, so the presentation supplies an inverse to the map summing the pieces. This holds
over every commutative coefficient ring and for every number of strands. The grading is
available as an instance under `Fact P.IsHomogeneous`, and `liftGraded` constructs graded
representations from generators whose coloured products are homogeneous.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.1, for the degrees of coloured generators.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2.
* J. Brundan, *On the definition of Kac–Moody 2-category*, §1.
* The word-span and direct-sum construction follows `TauCeti.Algebra.NilHecke.Grading`, using the
  shared `TauCeti.GradedAlgebra.wordSpan` machinery.
-/

public section

noncomputable section

open MvPolynomial
open scoped DirectSum

namespace TauCeti.KLR.QuiverHeckeAlgebra

section Degree

variable {I : Type*} (A : SymmetrizableDatum I) (n : ℕ)

/-- The degree of the coloured generator `g e(i)`: `0` for an idempotent, `2d_(iᵣ)` for the dot
on strand `r`, and the crossing degree of the colours `iᵣ, iᵣ₊₁` for the crossing `ψᵣ`. -/
def generatorDegree : Generator I n × (Fin n → I) → ℤ
  | (.idempotent _, _) => 0
  | (.dot r, i) => 2 * A.symmetrizer (i r)
  | (.crossing r, i) => A.crossingDegree (i ⟨r, by omega⟩) (i ⟨r + 1, by omega⟩)

variable {A n}

@[simp]
theorem generatorDegree_idempotent (j i : Fin n → I) :
    generatorDegree A n (.idempotent j, i) = 0 := (rfl)

@[simp]
theorem generatorDegree_dot (r : Fin n) (i : Fin n → I) :
    generatorDegree A n (.dot r, i) = 2 * A.symmetrizer (i r) := (rfl)

@[simp]
theorem generatorDegree_crossing (r : Fin (n - 1)) (i : Fin n → I) :
    generatorDegree A n (.crossing r, i) =
      A.crossingDegree (i ⟨r, by omega⟩) (i ⟨r + 1, by omega⟩) := (rfl)

end Degree

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) {n : ℕ}

/-- The coloured generator `g e(i)`: the presentation generator `g` followed on the right by the
sequence idempotent `e(i)`. -/
def coloredGenerator (s : Generator I n × (Fin n → I)) : QuiverHeckeAlgebra P n :=
  mkAlgHom (FreeAlgebra.ι k s.1) * e s.2

@[simp]
theorem coloredGenerator_idempotent (j i : Fin n → I) :
    coloredGenerator P (.idempotent j, i) = e j * e i := by
  simp [coloredGenerator]

@[simp]
theorem coloredGenerator_dot (r : Fin n) (i : Fin n → I) :
    coloredGenerator P (.dot r, i) = y r * e i := by
  simp [coloredGenerator]

@[simp]
theorem coloredGenerator_crossing (r : Fin (n - 1)) (i : Fin n → I) :
    coloredGenerator P (.crossing r, i) = psi r * e i := by
  simp [coloredGenerator]

/-- The coloured generators generate the quiver Hecke algebra. -/
theorem adjoin_range_coloredGenerator :
    Algebra.adjoin k (Set.range (coloredGenerator P (n := n))) = ⊤ := by
  rw [eq_top_iff, ← adjoin_range_e_union_range_y_union_range_psi (P := P)]
  have hsum (g : Generator I n) : mkAlgHom (P := P) (FreeAlgebra.ι k g) ∈
      Algebra.adjoin k (Set.range (coloredGenerator P (n := n))) := by
    rw [← mul_one (mkAlgHom _), ← sum_e (P := P), Finset.mul_sum]
    exact sum_mem fun i _ => Algebra.subset_adjoin ⟨(g, i), rfl⟩
  refine Algebra.adjoin_le ?_
  rintro _ ((⟨i, rfl⟩ | ⟨r, rfl⟩) | ⟨r, rfl⟩)
  · simpa using hsum (.idempotent i)
  · simpa using hsum (.dot r)
  · simpa using hsum (.crossing r)

variable (n) in
/-- The span of words in coloured generators of total degree `d`. For homogeneous parameters
these pieces grade the quiver Hecke algebra (`isInternal_gradedPiece`). -/
def gradedPiece (d : ℤ) : Submodule k (QuiverHeckeAlgebra P n) :=
  TauCeti.GradedAlgebra.wordSpan k (coloredGenerator P) (generatorDegree A n) d

/-- The word-span characterization of the homogeneous pieces. -/
theorem gradedPiece_def (d : ℤ) :
    gradedPiece P n d =
      TauCeti.GradedAlgebra.wordSpan k (coloredGenerator P) (generatorDegree A n) d := (rfl)

/-- Multiplication adds degrees, and the unit has degree zero. -/
instance : SetLike.GradedMonoid (gradedPiece P n) :=
  inferInstanceAs (SetLike.GradedMonoid
    (TauCeti.GradedAlgebra.wordSpan k (coloredGenerator P) (generatorDegree A n)))

/-- A word in coloured generators lies in the piece indexed by its total degree. -/
theorem word_mem_gradedPiece {d : ℤ} {l : List (Generator I n × (Fin n → I))}
    (hl : (l.map (generatorDegree A n)).sum = d) :
    (l.map (coloredGenerator P)).prod ∈ gradedPiece P n d :=
  TauCeti.GradedAlgebra.prod_mem_wordSpan_of_eq hl

/-- A submodule contains the degree-`d` piece exactly when it contains every word of coloured
generators of degree `d`. -/
theorem gradedPiece_le_iff (d : ℤ) (p : Submodule k (QuiverHeckeAlgebra P n)) :
    gradedPiece P n d ≤ p ↔
      ∀ l : List (Generator I n × (Fin n → I)), (l.map (generatorDegree A n)).sum = d →
        (l.map (coloredGenerator P)).prod ∈ p :=
  TauCeti.GradedAlgebra.wordSpan_le_iff d p

/-- Every coloured generator is homogeneous of its assigned degree. -/
theorem coloredGenerator_mem_gradedPiece (s : Generator I n × (Fin n → I)) :
    coloredGenerator P s ∈ gradedPiece P n (generatorDegree A n s) :=
  TauCeti.GradedAlgebra.mem_wordSpan_self _ _ s

/-- Sequence idempotents have degree `0`. -/
theorem e_mem_gradedPiece (i : Fin n → I) : e (P := P) i ∈ gradedPiece P n 0 := by
  simpa using coloredGenerator_mem_gradedPiece P (.idempotent i, i)

/-- The dot on strand `r` next to `e(i)` has degree `2d_(iᵣ)`. -/
theorem y_mul_e_mem_gradedPiece (r : Fin n) (i : Fin n → I) :
    y r * e (P := P) i ∈ gradedPiece P n (2 * A.symmetrizer (i r)) := by
  simpa using coloredGenerator_mem_gradedPiece P (.dot r, i)

/-- A difference of dots on equally coloured strands has their common dot degree. -/
theorem y_sub_y_mul_e_mem_gradedPiece (a b : Fin n) (i : Fin n → I)
    (hi : i a = i b) :
    (y a - y b) * e (P := P) i ∈ gradedPiece P n (2 * A.symmetrizer (i a)) := by
  rw [sub_mul]
  exact sub_mem (y_mul_e_mem_gradedPiece P a i) (hi ▸ y_mul_e_mem_gradedPiece P b i)

/-- The crossing `ψᵣ` next to `e(i)` has degree `-(α_(iᵣ), α_(iᵣ₊₁))`. -/
theorem psi_mul_e_mem_gradedPiece (r : Fin (n - 1)) (i : Fin n → I) :
    psi r * e (P := P) i ∈
      gradedPiece P n (A.crossingDegree (i ⟨r, by omega⟩) (i ⟨r + 1, by omega⟩)) := by
  simpa using coloredGenerator_mem_gradedPiece P (.crossing r, i)

/-- A power of a coloured dot is homogeneous, including exponent zero, where it is the
sequence idempotent. -/
theorem y_pow_mul_e_mem_gradedPiece (r : Fin n) (i : Fin n → I) (m : ℕ) :
    y r ^ m * e (P := P) i ∈ gradedPiece P n (m • (2 * A.symmetrizer (i r) : ℤ)) := by
  cases m with
  | zero => simpa using e_mem_gradedPiece P i
  | succ m =>
    simpa only [(commute_y_e r i).mul_pow, (isIdempotentElem_e P n i).pow_succ_eq]
      using SetLike.pow_mem_graded (m + 1) (y_mul_e_mem_gradedPiece P r i)

/-- Homogeneity on a sequence idempotent is preserved by multiplication when the second factor
commutes with the idempotent. -/
theorem mul_mul_e_mem_gradedPiece {x z : QuiverHeckeAlgebra P n} {i : Fin n → I} {d d' : ℤ}
    (hz : Commute z (e i)) (hx : x * e i ∈ gradedPiece P n d)
    (hz' : z * e i ∈ gradedPiece P n d') : x * z * e i ∈ gradedPiece P n (d + d') := by
  have he : (x * e i) * (z * e i) = x * z * e i := by
    rw [mul_assoc x, ← mul_assoc (e i), ← hz.eq, mul_assoc z, ← mul_assoc x,
      (isIdempotentElem_e P _ i).eq]
  exact he ▸ SetLike.mul_mem_graded hx hz'

/-- A descending product of elements which commute with a sequence idempotent and have the same
degree on it is homogeneous on the idempotent. -/
theorem descendingProd_mul_e_mem_gradedPiece {p : ℕ → QuiverHeckeAlgebra P n} {i : Fin n → I}
    {d : ℤ} {t : ℕ} (hc : ∀ s < t, Commute (p s) (e i))
    (hp : ∀ s < t, p s * e i ∈ gradedPiece P n d) :
    descendingProd p t * e i ∈ gradedPiece P n (t * d) := by
  induction t with
  | zero => simpa using e_mem_gradedPiece P i
  | succ t ih =>
    have ht := ih (fun s hs => hc s (by omega)) fun s hs => hp s (by omega)
    have hcomm : Commute (descendingProd p t) (e i) :=
      (commute_descendingProd fun s hs => (hc s (by omega)).symm).symm
    rw [descendingProd_succ, show ((t + 1 : ℕ) : ℤ) * d = d + t * d by push_cast; ring]
    exact mul_mul_e_mem_gradedPiece P hcomm (hp t (Nat.lt_succ_self t)) ht

/-! ### Degrees of the straightening elements -/

/-- A word in colour-transporting elements has the sum of its local degrees.
The transport hypothesis moves a source idempotent through each word. -/
theorem prod_mul_e_mem_gradedPiece (g : Fin (n - 1) → QuiverHeckeAlgebra P n)
    (f : I → I → ℤ)
    (hg : ∀ r j, g r * e j ∈ gradedPiece P n
      (f (j (BraidGroup.strand r)) (j (BraidGroup.strandSucc r))))
    (he : ∀ τ j, e j * (τ.map g).prod =
      (τ.map g).prod * e (j ∘ ⇑((permCoxeterSystem n).wordProd τ)))
    (ω : List (Fin (n - 1))) (i : Fin n → I) :
    (ω.map g).prod * e i ∈ gradedPiece P n (coloredWordDegree f ω i) := by
  induction ω with
  | nil => simpa using e_mem_gradedPiece P i
  | cons r ω ih =>
    have hcomp : (i ∘ ⇑((permCoxeterSystem n).wordProd ω)⁻¹) ∘
        ⇑((permCoxeterSystem n).wordProd ω) = i := by funext t; simp
    have hidem : e (i ∘ ⇑((permCoxeterSystem n).wordProd ω)⁻¹) *
        (ω.map g).prod * e i = (ω.map g).prod * e i := by
      rw [he, hcomp, mul_assoc, (isIdempotentElem_e P n i).eq]
    rw [List.map_cons, List.prod_cons, mul_assoc,
      ← hidem, mul_assoc (e _) _ (e i), ← mul_assoc (g r), coloredWordDegree_cons]
    exact SetLike.mul_mem_graded
      (hg r (i ∘ ⇑((permCoxeterSystem n).wordProd ω)⁻¹)) ih

/-- Moving a sequence idempotent from the left to the right of a crossing word composes its
colours with the permutation of the word. -/
theorem e_mul_psi_prod_wordProd (ω : List (Fin (n - 1))) (j : Fin n → I) :
    e (P := P) j * (ω.map psi).prod =
      (ω.map psi).prod * e (j ∘ ⇑((permCoxeterSystem n).wordProd ω)) := by
  have hswap : (ω.map fun r : Fin (n - 1) =>
      Equiv.swap (⟨r, by omega⟩ : Fin n) ⟨r + 1, by omega⟩).prod =
      (permCoxeterSystem n).wordProd ω := by
    simp only [permCoxeterSystem_wordProd, BraidGroup.mk_eq_strand,
      BraidGroup.mk_eq_strandSucc]
    exact congrArg List.prod
      (List.map_congr_left fun r _ => (BraidGroup.transposition_eq_swap r).symm)
  rw [e_mul_psi_prod, hswap]

variable {P} in
/-- Left multiplication by a sequence idempotent selects the target colours of a crossing
word followed by a dot polynomial and a source idempotent. -/
theorem e_mul_word (j : Fin n → I) (τ : List (Fin (n - 1))) (p : MvPolynomial (Fin n) k)
    (c : Fin n → I) :
    e j * ((τ.map (psi (P := P))).prod * orderedProdEval y p * e c) =
      if j = c ∘ ⇑((permCoxeterSystem n).wordProd τ)⁻¹ then
        (τ.map psi).prod * orderedProdEval y p * e c
      else 0 := by
  rw [← mul_assoc, ← mul_assoc, e_mul_psi_prod_wordProd,
    mul_assoc _ (e _), (commute_e_orderedProdEval_y _ p).eq, mul_assoc, mul_assoc, e_mul_e]
  have hiff : j ∘ ⇑((permCoxeterSystem n).wordProd τ) = c ↔
      j = c ∘ ⇑((permCoxeterSystem n).wordProd τ)⁻¹ :=
    (Equiv.eq_comp_symm ((permCoxeterSystem n).wordProd τ) j c).symm
  simp only [hiff]
  split_ifs with h
  · rw [hiff.mpr h, mul_assoc]
  · rw [mul_zero, mul_zero]

variable {P} in
/-- Multiplication by two sequence idempotents selects the source and target colours of an
arbitrary crossing word followed by a dot polynomial and its source idempotent. -/
theorem e_mul_word_mul_e (i j : Fin n → I) (τ : List (Fin (n - 1)))
    (p : MvPolynomial (Fin n) k) (c : Fin n → I) :
    e j * ((τ.map (psi (P := P))).prod * orderedProdEval y p * e c) * e i =
      if j ∘ ⇑((permCoxeterSystem n).wordProd τ) = c ∧ c = i then
        (τ.map psi).prod * orderedProdEval y p * e c
      else 0 := by
  have hiff : j = c ∘ ⇑((permCoxeterSystem n).wordProd τ)⁻¹ ↔
      j ∘ ⇑((permCoxeterSystem n).wordProd τ) = c :=
    Equiv.eq_comp_symm ((permCoxeterSystem n).wordProd τ) j c
  simp only [e_mul_word, hiff]
  by_cases h : j ∘ ⇑((permCoxeterSystem n).wordProd τ) = c
  · simp only [h, ite_true, true_and, mul_assoc, e_mul_e, mul_ite, mul_zero]
  · simp only [h, ite_false, false_and, zero_mul]

/-- A sequence idempotent moves to the left of a product of crossings read backwards, with its
colours permuted by the product of the word read forwards. -/
theorem psi_prod_reverse_mul_e (ω : List (Fin (n - 1))) (j : Fin n → I) :
    (ω.map psi).reverse.prod * e (P := P) j =
      e (j ∘ ⇑((permCoxeterSystem n).wordProd ω)) * (ω.map psi).reverse.prod := by
  have h := e_mul_psi_prod_wordProd P ω.reverse (j ∘ ⇑((permCoxeterSystem n).wordProd ω))
  rw [CoxeterSystem.wordProd_reverse, List.map_reverse] at h
  rw [h]
  simp [Function.comp_assoc]

/-- A crossing word followed by `e(i)` has the degree computed by
`SymmetrizableDatum.wordDegree` on the source colours `i`. -/
theorem psi_prod_mul_e_mem_gradedPiece (ω : List (Fin (n - 1))) (i : Fin n → I) :
    (ω.map psi).prod * e (P := P) i ∈ gradedPiece P n (A.wordDegree ω i) := by
  rw [A.wordDegree_def]
  exact prod_mul_e_mem_gradedPiece (n := n) P psi A.crossingDegree
    (fun r j => by simpa only [BraidGroup.mk_eq_strand, BraidGroup.mk_eq_strandSucc]
      using psi_mul_e_mem_gradedPiece P r j) (e_mul_psi_prod_wordProd P) ω i

/-- A reduced expression of `u` read backwards, followed by `e(j)`, has the degree of
`ψ_ω e(j ∘ u)`: the inversion sum of `u` at the colours `j ∘ u`. -/
theorem psi_prod_reverse_mul_e_mem_gradedPiece {ω : List (Fin (n - 1))}
    (hω : (permCoxeterSystem n).IsReduced ω) {u : Equiv.Perm (Fin n)}
    (hprod : (permCoxeterSystem n).wordProd ω = u) (j : Fin n → I) :
    (ω.map psi).reverse.prod * e (P := P) j ∈ gradedPiece P n (A.permutationDegree u (j ∘ u)) := by
  have h := psi_prod_mul_e_mem_gradedPiece P ω.reverse j
  rw [A.wordDegree_eq_permutationDegree _ hω.reverse, CoxeterSystem.wordProd_reverse, hprod,
    List.map_reverse] at h
  rw [← A.permutationDegree_inv u (j ∘ u)]
  simpa [Function.comp_assoc] using h

/-- A weighted homogeneous dot polynomial followed by `e(i)` has its weighted degree. -/
theorem orderedProdEval_mul_e_mem_gradedPiece_of_isWeightedHomogeneous
    (i : Fin n → I) {p : MvPolynomial (Fin n) k} {D : ℤ}
    (hp : p.IsWeightedHomogeneous (fun r => 2 * (A.symmetrizer (i r) : ℤ)) D) :
    orderedProdEval y p * e (P := P) i ∈ gradedPiece P n D := by
  rw [orderedProdEval_mul_eq_of_mul_eq (x' := fun r => y r * e (P := P) i)
    (fun r => by rw [mul_assoc, (isIdempotentElem_e P n i).eq])
    (fun r => (commute_y_e r i).mul_left (Commute.refl _))]
  have hy := orderedProdEval_mem_of_isWeightedHomogeneous (𝒜 := gradedPiece P n)
    (AddMonoidHom.id ℤ) (x := fun r => y r * e (P := P) i)
    (fun r => by simpa using y_mul_e_mem_gradedPiece P r i) hp
  simpa using SetLike.mul_mem_graded hy (e_mem_gradedPiece P i)

/-- A dot monomial `y^a` followed by `e(i)` has degree `∑ᵣ 2 aᵣ d_(iᵣ)`. -/
theorem orderedProdEval_monomial_mul_e_mem_gradedPiece (a : Fin n →₀ ℕ) (i : Fin n → I) :
    orderedProdEval y (monomial a (1 : k)) * e (P := P) i ∈
      gradedPiece P n (Finsupp.weight (fun r => 2 * A.symmetrizer (i r)) a) := by
  simpa [Finsupp.weight_apply] using
    orderedProdEval_mul_e_mem_gradedPiece_of_isWeightedHomogeneous P i
      (isWeightedHomogeneous_monomial (fun r => 2 * (A.symmetrizer (i r) : ℤ)) a (1 : k) rfl)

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

/-! ### The decomposition into homogeneous pieces -/

section Decomposition

variable {P}

variable (P n) in
/-- A generator, lifted to the external direct sum of the pieces as the sum of its coloured
generators in their degrees. -/
private def liftGen (g : Generator I n) : ⨁ d, gradedPiece P n d :=
  ∑ j, DirectSum.of (fun d => gradedPiece P n d) (generatorDegree A n (g, j))
    ⟨coloredGenerator P (g, j), coloredGenerator_mem_gradedPiece P (g, j)⟩

@[simp]
private theorem coeAlgHom_liftGen (g : Generator I n) :
    DirectSum.coeAlgHom (gradedPiece P n) (liftGen P n g) = mkAlgHom (FreeAlgebra.ι k g) := by
  simp [liftGen, coloredGenerator, ← Finset.mul_sum, sum_e]

/-- Elements of one summand with the same image in the quiver Hecke algebra are equal. -/
private theorem eq_of_mem_summand {d d' : ℤ} {a b : ⨁ c, gradedPiece P n c}
    (ha : a ∈ DirectSum.summand k (fun c => gradedPiece P n c) d)
    (hb : b ∈ DirectSum.summand k (fun c => gradedPiece P n c) d') (hd : d = d')
    (h : DirectSum.coeAlgHom (gradedPiece P n) a = DirectSum.coeAlgHom (gradedPiece P n) b) :
    a = b := by
  obtain ⟨x, rfl⟩ := DirectSum.mem_summand.mp hb
  exact DirectSum.eq_of_mem_summand_of_coeAlgHom_eq (gradedPiece P n) (hd ▸ ha)
    (h.trans (DirectSum.coeAlgHom_of _ _ _))

private theorem liftGen_idempotent_mem (i : Fin n → I) :
    liftGen P n (.idempotent i) ∈ DirectSum.summand k (fun c => gradedPiece P n c) 0 :=
  sum_mem fun _ _ => DirectSum.of_mem_summand (R := k) _ _

/-- A lifted generator followed by a lifted idempotent is homogeneous. -/
private theorem liftGen_mul_mem (g : Generator I n) (i : Fin n → I) :
    liftGen P n g * liftGen P n (.idempotent i) ∈
      DirectSum.summand k (fun c => gradedPiece P n c) (generatorDegree A n (g, i)) := by
  have hE := liftGen_idempotent_mem (P := P) i
  rw [liftGen, Finset.sum_mul]
  refine sum_mem fun j _ => ?_
  have hj := SetLike.mul_mem_graded (DirectSum.of_mem_summand (R := k)
    (M := fun c => gradedPiece P n c) (generatorDegree A n (g, j))
    ⟨coloredGenerator P (g, j), coloredGenerator_mem_gradedPiece P (g, j)⟩) hE
  rw [add_zero] at hj
  by_cases hji : j = i
  · exact hji ▸ hj
  · rw [eq_of_mem_summand hj (zero_mem (DirectSum.summand k _ (generatorDegree A n (g, j)))) rfl
      (by simp [coloredGenerator, mul_assoc, hji])]
    exact zero_mem _

private theorem liftGen_idempotent_mul (i j : Fin n → I) :
    liftGen P n (.idempotent i) * liftGen P n (.idempotent j) =
      if i = j then liftGen P n (.idempotent i) else 0 := by
  split_ifs with h
  · subst h
    exact eq_of_mem_summand (liftGen_mul_mem _ i) (liftGen_idempotent_mem i) rfl (by simp)
  · exact eq_of_mem_summand (liftGen_mul_mem _ j) (zero_mem _) rfl (by simp [h])

private theorem sum_liftGen_idempotent :
    ∑ i, liftGen P n (.idempotent i) = 1 :=
  eq_of_mem_summand (sum_mem fun i _ => liftGen_idempotent_mem i)
    (SetLike.one_mem_graded _) rfl (by simp [sum_e])

/-- Elements of the direct sum agree once they agree after every lifted idempotent. -/
private theorem ext_liftGen {a b : ⨁ c, gradedPiece P n c}
    (h : ∀ i, a * liftGen P n (.idempotent i) = b * liftGen P n (.idempotent i)) : a = b := by
  rw [← mul_one a, ← mul_one b, ← sum_liftGen_idempotent, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => h i

/-- The sequence produced by a lifted generator from the sequence `i` on its right. -/
private def target : Generator I n → (Fin n → I) → (Fin n → I)
  | .crossing r, i => i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩
  | _, i => i

private theorem liftGen_mul_eq (g : Generator I n) (i : Fin n → I) :
    liftGen P n g * liftGen P n (.idempotent i) =
      liftGen P n (.idempotent (target g i)) *
        (liftGen P n g * liftGen P n (.idempotent i)) := by
  refine eq_of_mem_summand (liftGen_mul_mem g i)
    (SetLike.mul_mem_graded (liftGen_idempotent_mem _) (liftGen_mul_mem g i)) (zero_add _).symm ?_
  cases g with
  | idempotent j =>
    simp only [map_mul, coeAlgHom_liftGen, mkAlgHom_idempotent, target, e_mul_e]
    split_ifs <;> simp_all
  | dot r =>
    simp only [map_mul, coeAlgHom_liftGen, mkAlgHom_dot, mkAlgHom_idempotent, target]
    rw [← mul_assoc, ← (commute_y_e r i).eq, mul_assoc, e_mul_e]
    simp
  | crossing r =>
    simp only [map_mul, coeAlgHom_liftGen, mkAlgHom_crossing, mkAlgHom_idempotent, target]
    rw [psi_mul_e, ← mul_assoc, e_mul_e]
    simp

/-- A homogeneous element of the direct sum whose left colour sequence is `j`. -/
private structure IsColored (c : ⨁ d, gradedPiece P n d) (d : ℤ) (j : Fin n → I) : Prop where
  mem : c ∈ DirectSum.summand k (fun c => gradedPiece P n c) d
  idempotent_mul : liftGen P n (.idempotent j) * c = c

private theorem isColored_idempotent (i : Fin n → I) :
    IsColored (liftGen P n (.idempotent i)) 0 i where
  mem := liftGen_idempotent_mem i
  idempotent_mul := by simp [liftGen_idempotent_mul]

private theorem IsColored.liftGen_mul {c : ⨁ d, gradedPiece P n d} {d : ℤ} {j : Fin n → I}
    (hc : IsColored c d j) (g : Generator I n) :
    IsColored (liftGen P n g * c) (generatorDegree A n (g, j) + d) (target g j) where
  mem := by
    rw [← hc.idempotent_mul, ← mul_assoc]
    exact SetLike.mul_mem_graded (liftGen_mul_mem g j) hc.mem
  idempotent_mul := by
    rw [← hc.idempotent_mul, ← mul_assoc (liftGen P n g), ← mul_assoc, ← liftGen_mul_eq]

private theorem liftGen_dot_mul_idempotent (r : Fin n) (i : Fin n → I) :
    liftGen P n (.dot r) * liftGen P n (.idempotent i) =
      liftGen P n (.idempotent i) * liftGen P n (.dot r) := by
  refine ext_liftGen fun j => ?_
  rw [mul_assoc, liftGen_idempotent_mul, mul_assoc]
  split_ifs with hij
  · subst hij
    simpa only [target] using liftGen_mul_eq (P := P) (.dot r) i
  · rw [mul_zero, liftGen_mul_eq (P := P) (.dot r) j]
    simp only [target]
    rw [← mul_assoc, liftGen_idempotent_mul]
    simp [hij]

private theorem liftGen_crossing_mul_idempotent (r : Fin (n - 1)) (i : Fin n → I) :
    liftGen P n (.crossing r) * liftGen P n (.idempotent i) =
      liftGen P n (.idempotent (i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩)) *
        liftGen P n (.crossing r) := by
  refine ext_liftGen fun j => ?_
  rw [mul_assoc, liftGen_idempotent_mul, mul_assoc]
  split_ifs with hij
  · subst hij
    simpa only [target] using liftGen_mul_eq (P := P) (.crossing r) i
  · have hne : i ∘ Equiv.swap (⟨r, by omega⟩ : Fin n) ⟨r + 1, by omega⟩ ≠
        j ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩ :=
      fun h => hij ((Equiv.swap _ _).surjective.injective_comp_right h)
    rw [mul_zero, liftGen_mul_eq (P := P) (.crossing r) j]
    simp only [target]
    rw [← mul_assoc, liftGen_idempotent_mul]
    simp [hne]

private theorem commute_liftGen_dot_idempotent (r : Fin n) (i : Fin n → I) :
    Commute (liftGen P n (.dot r)) (liftGen P n (.idempotent i)) :=
  liftGen_dot_mul_idempotent r i

private theorem isIdempotentElem_liftGen_idempotent (i : Fin n → I) :
    IsIdempotentElem (liftGen P n (.idempotent i)) := by
  simp [IsIdempotentElem, liftGen_idempotent_mul]

/-- Ordered evaluation of a weighted homogeneous polynomial at lifted dots, followed by a lifted
idempotent, is homogeneous of the weighted degree. -/
private theorem orderedProdEval_liftGen_dot_mul_mem {m : ℕ} (x : Fin m → Fin n)
    (i : Fin n → I) {p : MvPolynomial (Fin m) k} {D : ℕ}
    (hp : p.IsWeightedHomogeneous (fun a => 2 * A.symmetrizer (i (x a))) D) :
    orderedProdEval (fun a => liftGen P n (.dot (x a))) p * liftGen P n (.idempotent i) ∈
      DirectSum.summand k (fun c => gradedPiece P n c) (D : ℤ) := by
  rw [orderedProdEval_mul_eq_of_mul_eq
    (x' := fun a => liftGen P n (.dot (x a)) * liftGen P n (.idempotent i))
    (fun _ => by simp only [mul_assoc, (isIdempotentElem_liftGen_idempotent i).eq])
    (fun a => (commute_liftGen_dot_idempotent (x a) i).mul_left (Commute.refl _))]
  have hx := orderedProdEval_mem_of_isWeightedHomogeneous
    (𝒜 := fun c => DirectSum.summand k (fun c => gradedPiece P n c) c)
    (Nat.castAddMonoidHom ℤ) (x := fun a => liftGen P n (.dot (x a)) * liftGen P n (.idempotent i))
    (fun a => by simpa using liftGen_mul_mem (.dot (x a)) i) hp
  simpa using SetLike.mul_mem_graded hx (liftGen_idempotent_mem i)

private theorem mem_summand_of_eq {c : ⨁ d, gradedPiece P n d} {d d' : ℤ}
    (hc : c ∈ DirectSum.summand k (fun c => gradedPiece P n c) d) (hd : d = d') :
    c ∈ DirectSum.summand k (fun c => gradedPiece P n c) d' :=
  hd ▸ hc

private theorem liftGen_dot_mul_dot (r s : Fin n) :
    liftGen P n (.dot r) * liftGen P n (.dot s) =
      liftGen P n (.dot s) * liftGen P n (.dot r) := by
  refine ext_liftGen fun i => ?_
  have h₁ := ((isColored_idempotent (P := P) i).liftGen_mul (.dot s)).liftGen_mul (.dot r)
  have h₂ := ((isColored_idempotent (P := P) i).liftGen_mul (.dot r)).liftGen_mul (.dot s)
  rw [mul_assoc, mul_assoc]
  refine eq_of_mem_summand h₁.mem h₂.mem (by simp only [generatorDegree_dot, target]; ring) ?_
  simp only [map_mul, coeAlgHom_liftGen, mkAlgHom_dot, mkAlgHom_idempotent]
  rw [← mul_assoc, (commute_y r s).eq, mul_assoc]

private theorem liftGen_crossing_mul_dot (r : Fin (n - 1)) (s : Fin n)
    (h₀ : (s : ℕ) ≠ r) (h₁ : (s : ℕ) ≠ r + 1) :
    liftGen P n (.crossing r) * liftGen P n (.dot s) =
      liftGen P n (.dot s) * liftGen P n (.crossing r) := by
  refine ext_liftGen fun i => ?_
  have hL := ((isColored_idempotent (P := P) i).liftGen_mul (.dot s)).liftGen_mul (.crossing r)
  have hR := ((isColored_idempotent (P := P) i).liftGen_mul (.crossing r)).liftGen_mul (.dot s)
  rw [mul_assoc, mul_assoc]
  refine eq_of_mem_summand hL.mem hR.mem ?_ ?_
  · simp [target, Equiv.swap_apply_of_ne_of_ne, Fin.ext_iff, h₀, h₁]
    ring
  · simp only [map_mul, coeAlgHom_liftGen, mkAlgHom_dot, mkAlgHom_crossing, mkAlgHom_idempotent]
    rw [← mul_assoc, (commute_psi_y r s h₀ h₁).eq, mul_assoc]

private theorem liftGen_crossing_mul_crossing {r s : Fin (n - 1)} (h : (r : ℕ) + 2 ≤ s) :
    liftGen P n (.crossing r) * liftGen P n (.crossing s) =
      liftGen P n (.crossing s) * liftGen P n (.crossing r) := by
  refine ext_liftGen fun i => ?_
  have hL := ((isColored_idempotent (P := P) i).liftGen_mul (.crossing s)).liftGen_mul
    (.crossing r)
  have hR := ((isColored_idempotent (P := P) i).liftGen_mul (.crossing r)).liftGen_mul
    (.crossing s)
  rw [mul_assoc, mul_assoc]
  refine eq_of_mem_summand hL.mem hR.mem ?_ ?_
  · have h₁ : (r : ℕ) ≠ s := by omega
    have h₂ : (r : ℕ) ≠ s + 1 := by omega
    have h₃ : (r : ℕ) + 1 ≠ s := by omega
    simp [target, Equiv.swap_apply_of_ne_of_ne, Fin.ext_iff, h₁, h₂, h₃, h₁.symm, h₂.symm,
      h₃.symm]
    ring
  · simp only [map_mul, coeAlgHom_liftGen, mkAlgHom_crossing, mkAlgHom_idempotent]
    rw [← mul_assoc, (commute_psi (.inl h)).eq, mul_assoc]

/-- The equal-colour correction term of the dot–crossing relations, an idempotent of degree `0`,
lies in any degree that vanishes when the correction is present. -/
private theorem ite_mul_liftGen_idempotent_mem {c : Prop} [Decidable c] {d : ℤ} (i : Fin n → I)
    (hd : c → 0 = d) :
    (if c then 1 else 0) * liftGen P n (.idempotent i) ∈
      DirectSum.summand k (fun c => gradedPiece P n c) d := by
  split_ifs with hc
  · rw [one_mul]
    exact mem_summand_of_eq (liftGen_idempotent_mem i) (hd hc)
  · rw [zero_mul]
    exact zero_mem _

private theorem liftGen_crossing_mul_dot_succ_mul (r : Fin (n - 1)) (i : Fin n → I) :
    liftGen P n (.crossing r) * liftGen P n (.dot ⟨r + 1, by omega⟩) *
        liftGen P n (.idempotent i) =
      (liftGen P n (.dot ⟨r, by omega⟩) * liftGen P n (.crossing r) +
        if i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩ then 1 else 0) *
          liftGen P n (.idempotent i) := by
  have hL := ((isColored_idempotent (P := P) i).liftGen_mul
    (.dot ⟨r + 1, by omega⟩)).liftGen_mul (.crossing r)
  have hR := ((isColored_idempotent (P := P) i).liftGen_mul (.crossing r)).liftGen_mul
    (.dot ⟨r, by omega⟩)
  refine eq_of_mem_summand (by rw [mul_assoc]; exact hL.mem) ?_ rfl ?_
  · rw [add_mul, mul_assoc]
    refine add_mem (mem_summand_of_eq hR.mem ?_) (ite_mul_liftGen_idempotent_mem i fun hc => ?_)
    · simp [target]
      ring
    · simp [target, hc]
  · simpa only [map_mul, map_add, coeAlgHom_liftGen, mkAlgHom_dot, mkAlgHom_crossing,
      mkAlgHom_idempotent, apply_ite, map_one, map_zero] using psi_mul_y r i

private theorem liftGen_dot_succ_mul_crossing_mul (r : Fin (n - 1)) (i : Fin n → I) :
    liftGen P n (.dot ⟨r + 1, by omega⟩) * liftGen P n (.crossing r) *
        liftGen P n (.idempotent i) =
      (liftGen P n (.crossing r) * liftGen P n (.dot ⟨r, by omega⟩) +
        if i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩ then 1 else 0) *
          liftGen P n (.idempotent i) := by
  have hL := ((isColored_idempotent (P := P) i).liftGen_mul (.crossing r)).liftGen_mul
    (.dot ⟨r + 1, by omega⟩)
  have hR := ((isColored_idempotent (P := P) i).liftGen_mul (.dot ⟨r, by omega⟩)).liftGen_mul
    (.crossing r)
  refine eq_of_mem_summand (by rw [mul_assoc]; exact hL.mem) ?_ rfl ?_
  · rw [add_mul, mul_assoc]
    refine add_mem (mem_summand_of_eq hR.mem ?_) (ite_mul_liftGen_idempotent_mem i fun hc => ?_)
    · simp [target]
      ring
    · simp [target, hc]
  · simpa only [map_mul, map_add, coeAlgHom_liftGen, mkAlgHom_dot, mkAlgHom_crossing,
      mkAlgHom_idempotent, apply_ite, map_one, map_zero] using y_mul_psi r i

/-- For homogeneous parameters, the quadratic relation polynomial at two lifted dots, followed by
a lifted idempotent, has twice the crossing degree of the colours of the two strands. -/
private theorem orderedProdEval_Q_mul_mem (hP : P.IsHomogeneous) (x : Fin 2 → Fin n)
    (i : Fin n → I) :
    orderedProdEval (fun t => liftGen P n (.dot (x t))) (P.Q (i (x 0)) (i (x 1))) *
        liftGen P n (.idempotent i) ∈ DirectSum.summand k (fun c => gradedPiece P n c)
      (2 * A.crossingDegree (i (x 0)) (i (x 1))) := by
  by_cases hab : i (x 0) = i (x 1)
  · rw [hab, Parameters.Q_self, map_zero, zero_mul]
    exact zero_mem _
  have hw : (![2 * A.symmetrizer (i (x 0)), 2 * A.symmetrizer (i (x 1))] : Fin 2 → ℕ) =
      fun t => 2 * A.symmetrizer (i (x t)) := by
    funext t
    fin_cases t <;> rfl
  refine mem_summand_of_eq (orderedProdEval_liftGen_dot_mul_mem x i (hw ▸ hP.Q _ _)) ?_
  rw [crossingDegree_eq_symmetrizer_mul_edgeDegree A hab]
  push_cast
  ring

/-- For homogeneous parameters, the braid polynomial at three lifted dots, the outer two of the
same colour, followed by a lifted idempotent, has the degree of three pairwise crossings. -/
private theorem orderedProdEval_braidPolynomial_mul_mem (hP : P.IsHomogeneous)
    (x : Fin 3 → Fin n) (i : Fin n → I) (hx : i (x 1) = i (x 0)) :
    orderedProdEval (fun t => liftGen P n (.dot (x t))) (P.braidPolynomial (i (x 0)) (i (x 2))) *
        liftGen P n (.idempotent i) ∈ DirectSum.summand k (fun c => gradedPiece P n c)
      (2 * A.crossingDegree (i (x 0)) (i (x 2)) - 2 * A.symmetrizer (i (x 0))) := by
  by_cases hbp : P.braidPolynomial (i (x 0)) (i (x 2)) = 0
  · rw [hbp, map_zero, zero_mul]
    exact zero_mem _
  have hab : i (x 0) ≠ i (x 2) := fun h => hbp (by rw [h, Parameters.braidPolynomial_self])
  have hle : 1 ≤ edgeDegree A (i (x 0)) (i (x 2)) :=
    edgeDegree_pos A hab fun hz => hbp (P.braidPolynomial_of_cartan_eq_zero hab hz)
  have hw : (![2 * A.symmetrizer (i (x 0)), 2 * A.symmetrizer (i (x 0)),
      2 * A.symmetrizer (i (x 2))] : Fin 3 → ℕ) = fun t => 2 * A.symmetrizer (i (x t)) := by
    funext t
    fin_cases t <;> simp [hx]
  refine mem_summand_of_eq
    (orderedProdEval_liftGen_dot_mul_mem x i (hw ▸ hP.braidPolynomial _ _)) ?_
  rw [crossingDegree_eq_symmetrizer_mul_edgeDegree A hab]
  push_cast [hle]
  ring

private theorem liftGen_crossing_mul_crossing_mul (hP : P.IsHomogeneous) (r : Fin (n - 1))
    (i : Fin n → I) :
    liftGen P n (.crossing r) * liftGen P n (.crossing r) * liftGen P n (.idempotent i) =
      orderedProdEval ![liftGen P n (.dot ⟨r, by omega⟩), liftGen P n (.dot ⟨r + 1, by omega⟩)]
          (P.Q (i ⟨r, by omega⟩) (i ⟨r + 1, by omega⟩)) * liftGen P n (.idempotent i) := by
  have hL := ((isColored_idempotent (P := P) i).liftGen_mul (.crossing r)).liftGen_mul
    (.crossing r)
  refine eq_of_mem_summand (by rw [mul_assoc]; exact hL.mem) ?_ rfl ?_
  · -- The left side of FinVec.map_eq is FinVec.map, which rw cannot match against this
    -- vector literal. The typed equality makes the literal the rewrite pattern.
    rw [show ![liftGen P n (.dot ⟨r, by omega⟩), liftGen P n (.dot ⟨r + 1, by omega⟩)] = _ from
      FinVec.map_eq (fun a => liftGen P n (.dot a)) ![_, _]]
    refine mem_summand_of_eq (orderedProdEval_Q_mul_mem hP _ i) ?_
    simp [target, A.crossingDegree_comm (i ⟨r + 1, by omega⟩)]
    ring
  · simpa only [map_mul, coeAlgHom_liftGen, mkAlgHom_crossing, mkAlgHom_idempotent,
      AlgHom.map_orderedProdEval_vec2, mkAlgHom_dot] using psi_mul_self_mul_e r i

private theorem liftGen_braid_mul (hP : P.IsHomogeneous) {r s : Fin (n - 1)}
    (h : (r : ℕ) + 1 = s) (i : Fin n → I) :
    (liftGen P n (.crossing s) * liftGen P n (.crossing r) * liftGen P n (.crossing s) -
        liftGen P n (.crossing r) * liftGen P n (.crossing s) * liftGen P n (.crossing r)) *
          liftGen P n (.idempotent i) =
      if i ⟨r, by omega⟩ = i ⟨s + 1, by omega⟩ then
        orderedProdEval ![liftGen P n (.dot ⟨r, by omega⟩), liftGen P n (.dot ⟨s + 1, by omega⟩),
          liftGen P n (.dot ⟨s, by omega⟩)]
          (P.braidPolynomial (i ⟨r, by omega⟩) (i ⟨s, by omega⟩)) * liftGen P n (.idempotent i)
      else 0 := by
  obtain ⟨s, hs⟩ := s
  dsimp only at h
  subst h
  have h₁ := (((isColored_idempotent (P := P) i).liftGen_mul (.crossing ⟨r + 1, hs⟩)).liftGen_mul
    (.crossing r)).liftGen_mul (.crossing ⟨r + 1, hs⟩)
  have h₂ := (((isColored_idempotent (P := P) i).liftGen_mul (.crossing r)).liftGen_mul
    (.crossing ⟨r + 1, hs⟩)).liftGen_mul (.crossing r)
  have hπ := psi_braid (P := P) (s := ⟨r + 1, hs⟩) rfl i
  simp only [sub_mul, mul_assoc] at hπ
  -- `sub_mul` does not rewrite the subtraction of the direct sum as elaborated in the goal, so
  -- it is first instantiated at the direct sum.
  rw [show ∀ a b c : ⨁ d, gradedPiece P n d, (a - b) * c = a * c - b * c from
    fun a b c => sub_mul a b c]
  simp only [mul_assoc]
  have e₁ : Equiv.swap (⟨r, by omega⟩ : Fin n) ⟨r + 1, by omega⟩ ⟨r + 1 + 1, by omega⟩ =
      ⟨r + 1 + 1, by omega⟩ :=
    Equiv.swap_apply_of_ne_of_ne (by simp only [ne_eq, Fin.mk.injEq]; omega)
      (by simp only [ne_eq, Fin.mk.injEq]; omega)
  have e₂ : Equiv.swap (⟨r + 1, by omega⟩ : Fin n) ⟨r + 1 + 1, by omega⟩ ⟨r, by omega⟩ =
      ⟨r, by omega⟩ :=
    Equiv.swap_apply_of_ne_of_ne (by simp only [ne_eq, Fin.mk.injEq]; omega)
      (by simp only [ne_eq, Fin.mk.injEq]; omega)
  refine eq_of_mem_summand (DirectSum.Decomposition.sub_mem h₁.mem
    (mem_summand_of_eq h₂.mem ?_)) ?_ rfl ?_
  · simp only [target, generatorDegree_crossing, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right, e₁, e₂]
    ring
  · split_ifs with hac
    · -- The left side of FinVec.map_eq is FinVec.map, which rw cannot match against this
      -- vector literal. The typed equality makes the literal the rewrite pattern.
      rw [show ![liftGen P n (.dot ⟨r, by omega⟩), liftGen P n (.dot ⟨r + 1 + 1, by omega⟩),
          liftGen P n (.dot ⟨r + 1, by omega⟩)] = _ from
        FinVec.map_eq (fun a => liftGen P n (.dot a)) ![_, _, _]]
      refine mem_summand_of_eq (orderedProdEval_braidPolynomial_mul_mem hP _ i hac.symm) ?_
      simp [target, e₁, e₂, ← hac, A.crossingDegree_comm (i ⟨r + 1, by omega⟩)]
      ring
    · exact zero_mem _
  · simpa only [map_sub, map_mul, coeAlgHom_liftGen, mkAlgHom_crossing, mkAlgHom_idempotent,
      apply_ite, map_zero, AlgHom.map_orderedProdEval_vec3, mkAlgHom_dot] using hπ

/-- For homogeneous parameters, the lifted generators satisfy the quiver Hecke relations in the
direct sum of the pieces. -/
private theorem liftGen_relations (hP : P.IsHomogeneous) :
    Relations (P := P) (fun i => liftGen P n (.idempotent i)) (fun r => liftGen P n (.dot r))
      (fun r => liftGen P n (.crossing r)) where
  idempotents := liftGen_idempotent_mul
  sum_idempotents := sum_liftGen_idempotent
  dot_idempotent := liftGen_dot_mul_idempotent
  crossing_idempotent := liftGen_crossing_mul_idempotent
  dots := liftGen_dot_mul_dot
  distant_dot := liftGen_crossing_mul_dot
  distant_crossing := liftGen_crossing_mul_crossing
  psi_mul_y := liftGen_crossing_mul_dot_succ_mul
  y_mul_psi := liftGen_dot_succ_mul_crossing_mul
  quadratic := liftGen_crossing_mul_crossing_mul hP
  braid := liftGen_braid_mul hP

/-- The decomposition map of a homogeneous parameter family, sending each generator to the sum
of its coloured generators in their degrees. -/
private def decomposeAlgHom (hP : P.IsHomogeneous) :
    QuiverHeckeAlgebra P n →ₐ[k] ⨁ d, gradedPiece P n d :=
  lift _ _ _ (liftGen_relations hP)

private theorem decomposeAlgHom_mkAlgHom (hP : P.IsHomogeneous) (g : Generator I n) :
    decomposeAlgHom hP (mkAlgHom (FreeAlgebra.ι k g)) = liftGen P n g := by
  cases g <;> simp [decomposeAlgHom]

private theorem coeAlgHom_comp_decomposeAlgHom (hP : P.IsHomogeneous) :
    (DirectSum.coeAlgHom (gradedPiece P n)).comp (decomposeAlgHom hP) =
      AlgHom.id k (QuiverHeckeAlgebra P n) := by
  apply hom_ext <;> intro <;> simp [decomposeAlgHom]

end Decomposition

/-- For homogeneous parameters, the spans of coloured generator words of each degree give
unique finite homogeneous decompositions: they grade the quiver Hecke algebra. -/
theorem isInternal_gradedPiece (hP : P.IsHomogeneous) :
    DirectSum.IsInternal (gradedPiece P n) := by
  have hf (s : Generator I n × (Fin n → I)) :
      decomposeAlgHom hP (coloredGenerator P s) ∈
        DirectSum.summand k (fun d => gradedPiece P n d) (generatorDegree A n s) := by
    obtain ⟨g, i⟩ := s
    have h := decomposeAlgHom_mkAlgHom hP (.idempotent i)
    rw [mkAlgHom_idempotent] at h
    rw [coloredGenerator, map_mul, decomposeAlgHom_mkAlgHom, h]
    exact liftGen_mul_mem g i
  exact TauCeti.GradedAlgebra.isInternal_wordSpan_of_algHom _ _ (decomposeAlgHom hP)
    (coeAlgHom_comp_decomposeAlgHom hP) hf

variable [Fact P.IsHomogeneous]

/-- For homogeneous parameters, the coloured word spans form an integer grading of the quiver
Hecke algebra. -/
instance instGradedAlgebra : GradedAlgebra (gradedPiece P n) :=
  (isInternal_gradedPiece P (Fact.out)).gradedAlgebra

/-- An element is homogeneous of degree `d` exactly when its components of other degrees
vanish. -/
theorem mem_gradedPiece_iff {d : ℤ} {a : QuiverHeckeAlgebra P n} :
    a ∈ gradedPiece P n d ↔
      ∀ c, c ≠ d → (DirectSum.decompose (gradedPiece P n) a c : QuiverHeckeAlgebra P n) = 0 := by
  have hsup : gradedPiece P n d = ⨆ c : ({d} : Set ℤ), gradedPiece P n c := by simp
  rw [hsup, TauCeti.DirectSum.mem_iSup_iff_decompose_eq_zero (gradedPiece P n) {d}]
  simp [Set.mem_singleton_iff]

/-- The homogeneous decomposition of a sequence idempotent has only its degree-`0` summand. -/
@[simp]
theorem decompose_e (i : Fin n → I) :
    DirectSum.decompose (gradedPiece P n) (e i) =
      DirectSum.of (fun d => gradedPiece P n d) 0 ⟨e i, e_mem_gradedPiece P i⟩ :=
  DirectSum.decompose_of_mem _ (e_mem_gradedPiece P i)

/-- The homogeneous decomposition of a coloured dot has only its degree-`2d_(iᵣ)` summand. -/
theorem decompose_y_mul_e (r : Fin n) (i : Fin n → I) :
    DirectSum.decompose (gradedPiece P n) (y r * e i) =
      DirectSum.of (fun d => gradedPiece P n d) (2 * A.symmetrizer (i r))
        ⟨y r * e i, y_mul_e_mem_gradedPiece P r i⟩ :=
  DirectSum.decompose_of_mem _ (y_mul_e_mem_gradedPiece P r i)

/-- The homogeneous decomposition of a coloured crossing has only the summand of its crossing
degree. -/
theorem decompose_psi_mul_e (r : Fin (n - 1)) (i : Fin n → I) :
    DirectSum.decompose (gradedPiece P n) (psi r * e i) =
      DirectSum.of (fun d => gradedPiece P n d)
        (A.crossingDegree (i ⟨r, by omega⟩) (i ⟨r + 1, by omega⟩))
        ⟨psi r * e i, psi_mul_e_mem_gradedPiece P r i⟩ :=
  DirectSum.decompose_of_mem _ (psi_mul_e_mem_gradedPiece P r i)

section Lift

variable {B : Type*} [Ring B] [Algebra k B] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]
  {E : (Fin n → I) → B} {Y : Fin n → B} {Ψ : Fin (n - 1) → B}

/-- Graded algebra maps out of the quiver Hecke algebra are determined by the generators. -/
@[ext]
theorem gradedAlgHom_ext {F G : gradedPiece P n →ₐᵍ[k] ℬ}
    (he : ∀ i, F (e i) = G (e i)) (hy : ∀ r, F (y r) = G (y r))
    (hpsi : ∀ r, F (psi r) = G (psi r)) : F = G :=
  GradedAlgHom.coe_toAlgHom_injective (hom_ext he hy hpsi)

variable (h : Relations (P := P) E Y Ψ) (hE : ∀ i, E i ∈ ℬ 0)
  (hY : ∀ r i, Y r * E i ∈ ℬ (2 * A.symmetrizer (i r)))
  (hΨ : ∀ r i, Ψ r * E i ∈ ℬ (A.crossingDegree (i ⟨r, by omega⟩) (i ⟨r + 1, by omega⟩)))

/-- The representation determined by generators whose coloured products are homogeneous of the
coloured degrees is a graded algebra map. -/
def liftGraded : gradedPiece P n →ₐᵍ[k] ℬ :=
  GradedAlgHom.ofAdjoinRangeEqTop (lift E Y Ψ h) (adjoin_range_coloredGenerator P)
    (coloredGenerator_mem_gradedPiece P) fun s => by
      obtain ⟨g, i⟩ := s
      cases g with
      | idempotent j => by_cases hji : j = i <;> simp [hji, hE]
      | dot r => simpa using hY r i
      | crossing r => simpa using hΨ r i

/-- The graded lift acts by the universal quiver Hecke representation. -/
@[simp]
theorem coe_liftGraded : ⇑(liftGraded P h hE hY hΨ) = lift E Y Ψ h :=
  GradedAlgHom.coe_ofAdjoinRangeEqTop ..

/-- Forgetting degrees recovers the universal quiver Hecke representation. -/
@[simp]
theorem liftGraded_toAlgHom : (liftGraded P h hE hY hΨ).toAlgHom = lift E Y Ψ h := by
  apply DFunLike.coe_injective
  simp only [GradedAlgHom.coe_toAlgHom, coe_liftGraded]

end Lift

end TauCeti.KLR.QuiverHeckeAlgebra
