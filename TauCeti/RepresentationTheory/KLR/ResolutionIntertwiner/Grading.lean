/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.ResolutionIntertwiner.Basic
public import TauCeti.RepresentationTheory.KLR.Grading

/-!
# Degrees of cyclotomic resolution intertwiners

The resolution intertwiner on two equal colours has degree `2dᵢ`, whereas the crossing
has degree `-2dᵢ`. On different colours the intertwiner is the crossing. Tracking these
local degrees through a word gives the degree of its coloured product, without any
reducedness hypothesis. These formulas determine the shifts of multiplication maps
used in graded cyclotomic resolutions.

Membership in the coloured word spans holds for all parameters. For homogeneous parameters,
the decomposition formulas identify the unique homogeneous component.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.3, (4.14) and Lemma 4.12.
* The colour tracking follows `TauCeti.SymmetrizableDatum.wordDegree` and
  `TauCeti.KLR.QuiverHeckeAlgebra.psi_prod_mul_e_mem_gradedPiece`.
-/

public section

noncomputable section

open TauCeti.BraidGroup

namespace TauCeti.SymmetrizableDatum

variable {I : Type*} [DecidableEq I] (A : SymmetrizableDatum I) {n : ℕ}

/-- The degree of a resolution intertwiner on its two source colours. The equal-colour
case has the opposite degree to a crossing. -/
def resolutionIntertwinerDegree (i j : I) : ℤ :=
  if i = j then 2 * A.symmetrizer i else A.crossingDegree i j

@[simp]
theorem resolutionIntertwinerDegree_self (i : I) :
    A.resolutionIntertwinerDegree i i = 2 * A.symmetrizer i := by
  simp [resolutionIntertwinerDegree]

/-- On distinct colours the resolution intertwiner is the crossing. -/
@[simp]
theorem resolutionIntertwinerDegree_of_ne {i j : I} (h : i ≠ j) :
    A.resolutionIntertwinerDegree i j = A.crossingDegree i j := by
  simp [resolutionIntertwinerDegree, h]

/-- The degree of a word of resolution intertwiners, reading source colours from right to
left. Each letter sees the colours transported by its suffix. -/
def resolutionIntertwinerWordDegree : List (Fin (n - 1)) → (Fin n → I) → ℤ
  | [], _ => 0
  | r :: ω, i =>
    A.resolutionIntertwinerDegree
      (i (((permCoxeterSystem n).wordProd ω)⁻¹ (strand r)))
      (i (((permCoxeterSystem n).wordProd ω)⁻¹ (strandSucc r))) +
        resolutionIntertwinerWordDegree ω i

@[simp]
theorem resolutionIntertwinerWordDegree_nil (i : Fin n → I) :
    A.resolutionIntertwinerWordDegree [] i = 0 := (rfl)

/-- Prepending an intertwiner adds its local degree on the target colours of the suffix. -/
@[simp]
theorem resolutionIntertwinerWordDegree_cons (r : Fin (n - 1))
    (ω : List (Fin (n - 1))) (i : Fin n → I) :
    A.resolutionIntertwinerWordDegree (r :: ω) i =
      A.resolutionIntertwinerDegree
        (i (((permCoxeterSystem n).wordProd ω)⁻¹ (strand r)))
        (i (((permCoxeterSystem n).wordProd ω)⁻¹ (strandSucc r))) +
          A.resolutionIntertwinerWordDegree ω i := (rfl)

/-- Concatenating intertwiner diagrams adds degrees after transporting the source colours. -/
theorem resolutionIntertwinerWordDegree_append (ω τ : List (Fin (n - 1))) (i : Fin n → I) :
    A.resolutionIntertwinerWordDegree (ω ++ τ) i =
      A.resolutionIntertwinerWordDegree ω
        (i ∘ (((permCoxeterSystem n).wordProd τ)⁻¹ : Equiv.Perm (Fin n))) +
          A.resolutionIntertwinerWordDegree τ i := by
  induction ω with
  | nil => simp
  | cons r ω ih =>
    simp only [List.cons_append, resolutionIntertwinerWordDegree_cons,
      CoxeterSystem.wordProd_append, mul_inv_rev, Equiv.Perm.mul_apply,
      Function.comp_apply, ih, add_assoc]

end TauCeti.SymmetrizableDatum

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) {n : ℕ}

/-- The reflection on equal adjacent colours has degree zero. -/
theorem reflection_mem_gradedPiece (r : Fin (n - 1)) (i : Fin n → I)
    (hi : i (strand r) = i (strandSucc r)) :
    reflection (P := P) r i ∈ gradedPiece P n 0 := by
  have hs : i ∘ Equiv.swap (strand r) (strandSucc r) = i :=
    funext (Equiv.apply_swap_eq_self hi)
  have he : e (P := P) i * (psi r * e i) = psi r * e i := by
    rw [← mul_assoc, e_mul_psi]
    simp only [mk_eq_strand, mk_eq_strandSucc, hs, mul_assoc, e_mul_e, ↓reduceIte]
  have hdot : (y (strand r) - y (strandSucc r)) * e (P := P) i ∈
      gradedPiece P n (2 * A.symmetrizer (i (strand r))) := by
    rw [sub_mul]
    exact sub_mem (y_mul_e_mem_gradedPiece P _ i) (hi ▸ y_mul_e_mem_gradedPiece P _ i)
  have hpsi := psi_mul_e_mem_gradedPiece P r i
  simp only [mk_eq_strand, mk_eq_strandSucc, ← hi, A.crossingDegree_self] at hpsi
  have hprod := SetLike.mul_mem_graded hdot hpsi
  have hzero : (2 * (A.symmetrizer (i (strand r)) : ℤ)) +
      -2 * A.symmetrizer (i (strand r)) = 0 := by ring
  rw [hzero] at hprod
  rw [reflection_def, add_mul, one_mul]
  apply add_mem (e_mem_gradedPiece P i)
  simpa only [mk_eq_strand, mk_eq_strandSucc, mul_assoc, he] using hprod

/-- A coloured resolution intertwiner has its prescribed degree, for every parameter family. -/
theorem resolutionIntertwiner_mul_e_mem_gradedPiece (r : Fin (n - 1)) (i : Fin n → I) :
    resolutionIntertwiner P r * e i ∈
      gradedPiece P n (A.resolutionIntertwinerDegree (i (strand r)) (i (strandSucc r))) := by
  rw [resolutionIntertwiner_mul_e]
  by_cases hi : i (strand r) = i (strandSucc r)
  · rw [ite_eq_left hi, hi, A.resolutionIntertwinerDegree_self]
    have hd : (y (strandSucc r) - y (strand r)) * e (P := P) i ∈
        gradedPiece P n (2 * A.symmetrizer (i (strandSucc r))) := by
      rw [sub_mul]
      exact sub_mem (y_mul_e_mem_gradedPiece P _ i) (hi ▸ y_mul_e_mem_gradedPiece P _ i)
    have he := e_mul_reflection (P := P) (r := r) (i := i)
      (by simpa only [mk_eq_strand, mk_eq_strandSucc] using hi)
    have h := SetLike.mul_mem_graded hd (reflection_mem_gradedPiece P r i hi)
    simpa only [add_zero, mul_assoc, he] using h
  · rw [ite_eq_right hi, A.resolutionIntertwinerDegree_of_ne hi]
    simpa only [mk_eq_strand, mk_eq_strandSucc] using psi_mul_e_mem_gradedPiece P r i

/-- Every word of resolution intertwiners is homogeneous on each source colour sequence.
No reducedness or homogeneity assumption on the parameters is needed for span membership. -/
theorem resolutionIntertwiner_prod_mul_e_mem_gradedPiece
    (ω : List (Fin (n - 1))) (i : Fin n → I) :
    (ω.map (resolutionIntertwiner P)).prod * e i ∈
      gradedPiece P n (A.resolutionIntertwinerWordDegree ω i) := by
  induction ω with
  | nil => simpa using e_mem_gradedPiece P i
  | cons r ω ih =>
    set w := (permCoxeterSystem n).wordProd ω
    have hcomp : (i ∘ ⇑w⁻¹) ∘ ⇑w = i := by funext t; simp
    have he : (ω.map (resolutionIntertwiner P)).prod * e i =
        e (i ∘ ⇑w⁻¹) * ((ω.map (resolutionIntertwiner P)).prod * e i) := by
      rw [← mul_assoc, e_mul_resolutionIntertwiner_prod, ← permCoxeterSystem_wordProd,
        hcomp, mul_assoc, e_mul_e, ite_eq_left rfl]
    rw [List.map_cons, List.prod_cons, mul_assoc, he, ← mul_assoc,
      A.resolutionIntertwinerWordDegree_cons]
    exact SetLike.mul_mem_graded
      (resolutionIntertwiner_mul_e_mem_gradedPiece P r (i ∘ ⇑w⁻¹)) ih

variable [Fact P.IsHomogeneous]

/-- The homogeneous decomposition of a coloured resolution intertwiner has a single summand. -/
theorem decompose_resolutionIntertwiner_mul_e (r : Fin (n - 1)) (i : Fin n → I) :
    DirectSum.decompose (gradedPiece P n) (resolutionIntertwiner P r * e i) =
      DirectSum.of (fun d => gradedPiece P n d)
        (A.resolutionIntertwinerDegree (i (strand r)) (i (strandSucc r)))
        ⟨resolutionIntertwiner P r * e i, resolutionIntertwiner_mul_e_mem_gradedPiece P r i⟩ :=
  DirectSum.decompose_of_mem _ (resolutionIntertwiner_mul_e_mem_gradedPiece P r i)

/-- The homogeneous decomposition of an intertwiner word on a source sequence is concentrated
in its colour-tracked degree. -/
theorem decompose_resolutionIntertwiner_prod_mul_e
    (ω : List (Fin (n - 1))) (i : Fin n → I) :
    DirectSum.decompose (gradedPiece P n) ((ω.map (resolutionIntertwiner P)).prod * e i) =
      DirectSum.of (fun d => gradedPiece P n d) (A.resolutionIntertwinerWordDegree ω i)
        ⟨(ω.map (resolutionIntertwiner P)).prod * e i,
          resolutionIntertwiner_prod_mul_e_mem_gradedPiece P ω i⟩ :=
  DirectSum.decompose_of_mem _ (resolutionIntertwiner_prod_mul_e_mem_gradedPiece P ω i)

end TauCeti.KLR.QuiverHeckeAlgebra
