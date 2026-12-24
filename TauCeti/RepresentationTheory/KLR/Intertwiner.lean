/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.Coxeter
public import TauCeti.RepresentationTheory.KLR.DotConjugation
public import TauCeti.RepresentationTheory.KLR.Polynomial.Representation
import TauCeti.Data.Fin.VecNotation
import TauCeti.GroupTheory.Coxeter.Matsumoto
import TauCeti.RepresentationTheory.KLR.Basis
import Mathlib.Tactic.Ring

/-!
# Crossing intertwiners in quiver Hecke algebras

Replace the crossing on equal colours by the reflection
`1 + (yᵣ - yᵣ₊₁) ψᵣ` and retain the crossing on different colours. In the polynomial
representation the resulting intertwiner acts by a variable swap followed by multiplication
by the crossing factor, with the factor taken to be one on equal colours. The three factors
in a braid each come from a different pair of the three input strands.

These identities apply in the cyclotomic quotients as well. In particular the equal-colour
reflection is the swap term of the equal-colour Hecke generator in Rouquier,
*Quiver Hecke algebras and 2-Lie algebras*, Theorem 3.12. Over the finite support of
a content, the formulas apply for arbitrary colour sets.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open BraidGroup _root_.MvPolynomial

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ}

/-- The crossing intertwiner. On equal adjacent colours it is the reflection, and on
distinct colours it is the original crossing. -/
def intertwiner (P : Parameters A k) (r : Fin (n - 1)) : QuiverHeckeAlgebra P n :=
  psi r * (1 - sameColorIdempotent P r) +
    (1 + (y (strand r) - y (strandSucc r)) * psi r) * sameColorIdempotent P r

/-- The intertwiner on a fixed source sequence. -/
@[simp]
theorem intertwiner_mul_e (r : Fin (n - 1)) (i : Fin n → I) :
    intertwiner P r * e i =
      if i (strand r) = i (strandSucc r) then reflection r i else psi r * e i := by
  rw [intertwiner, add_mul, mul_assoc, sub_mul, one_mul, sameColorIdempotent_mul_e,
    mul_assoc, sameColorIdempotent_mul_e]
  simp only [mk_eq_strand, mk_eq_strandSucc]
  split_ifs <;> simp [reflection_def, mk_eq_strand, mk_eq_strandSucc]

/-- The intertwiner swaps the source colours and acts on its polynomial by a variable
swap followed by multiplication by the factor at those colours. -/
@[simp]
theorem polynomialRepresentation_intertwiner_single
    (F : I → I → MvPolynomial (Fin 2) k)
    (hF : ∀ i j, i ≠ j → F i j * rename (Equiv.swap 0 1) (F j i) = P.Q i j)
    (r : Fin (n - 1)) (i : Fin n → I) (p : MvPolynomial (Fin n) k) :
    polynomialRepresentation P n F hF (intertwiner P r) (Pi.single i p) =
      Pi.single (i ∘ transposition r)
        (rename ![strandSucc r, strand r]
          (if i (strand r) = i (strandSucc r) then 1 else F (i (strand r)) (i (strandSucc r))) *
          rename (transposition r) p) := by
  let ρ := polynomialRepresentation P n F hF
  have he : ρ (e i) (Pi.single i p) = Pi.single i p := by simp [ρ]
  calc
    ρ (intertwiner P r) (Pi.single i p) = ρ (intertwiner P r * e i) (Pi.single i p) := by
      rw [map_mul, mul_apply_eq_comp, he]
    _ = _ := ?_
  rw [intertwiner_mul_e]
  by_cases hi : i (strand r) = i (strandSucc r)
  · have hs : i ∘ transposition r = i := by
      rw [transposition_eq_swap]
      exact funext (Equiv.apply_swap_eq_self hi)
    simp only [hi, ↓reduceIte, hs, map_one, one_mul, reflection_def,
      mk_eq_strand, mk_eq_strandSucc, map_mul, map_add, map_sub,
      mul_apply_eq_comp, he, LinearMap.add_apply, LinearMap.sub_apply,
      one_apply_eq_self]
    simp only [ρ, polynomialRepresentation_psi_single, hi, polynomialCrossing_self,
      LinearMap.neg_apply, polynomialRepresentation_y_apply, ← Pi.single_smul,
      smul_eq_mul, ← Pi.single_sub, transposition_eq_swap]
    rw [← sub_mul, mul_neg, X_sub_X_mul_demazure, ← transposition_eq_swap, hs, ← Pi.single_add]
    congr 1
    abel
  · simp [hi, ρ, mul_apply_eq_comp, polynomialCrossing_apply_of_ne,
      transposition_eq_swap]

private theorem eq_of_polynomialRepresentation_single_eq {x z : QuiverHeckeAlgebra P n}
    (h : ∀ [LinearOrder I] (i : Fin n → I) (p : MvPolynomial (Fin n) k),
      polynomialRepresentation P n P.crossingFactor
          (fun a b _ => P.crossingFactor_mul_rename_swap a b) x (Pi.single i p) =
        polynomialRepresentation P n P.crossingFactor
          (fun a b _ => P.crossingFactor_mul_rename_swap a b) z (Pi.single i p)) :
    x = z := by
  let : LinearOrder I := LinearOrder.lift' _ (Fintype.equivFin I).injective
  apply eq_of_forall_mul_e_eq
  intro i
  apply polynomialRepresentation_crossingFactor_injective
  apply LinearMap.ext
  intro f
  simpa only [map_mul, mul_apply_eq_comp, polynomialRepresentation_e_apply] using h i (f i)

/-- Moving a polynomial through the intertwiner transposes its dot variables. -/
theorem intertwiner_mul_orderedProdEval (r : Fin (n - 1)) (p : MvPolynomial (Fin n) k) :
    intertwiner P r * orderedProdEval y p =
      orderedProdEval y (rename (transposition r) p) * intertwiner P r := by
  apply eq_of_polynomialRepresentation_single_eq
  intro _ i f
  simp only [map_mul, mul_apply_eq_comp, polynomialRepresentation_orderedProdEval_y_apply,
    ← Pi.single_smul, polynomialRepresentation_intertwiner_single, smul_eq_mul]
  congr 1
  ac_rfl

/-- The coloured intertwiner has left support on the transposed sequence. -/
theorem e_mul_intertwiner_mul_e (r : Fin (n - 1)) (i : Fin n → I) :
    e (i ∘ transposition r) * (intertwiner P r * e i) = intertwiner P r * e i := by
  rw [intertwiner_mul_e]
  by_cases hi : i (strand r) = i (strandSucc r)
  · rw [ite_eq_left hi, transposition_eq_swap, show i ∘ Equiv.swap (strand r) (strandSucc r) = i
      from funext (Equiv.apply_swap_eq_self hi)]
    exact e_mul_reflection (by simpa only [mk_eq_strand, mk_eq_strandSucc] using hi)
  · rw [ite_eq_right hi]
    simpa only [mk_eq_strand, mk_eq_strandSucc, transposition_eq_swap] using
      e_mul_psi_mul_e (P := P) r i

/-- An idempotent passes through the intertwiner by transposing its sequence. -/
theorem intertwiner_mul_e_eq_e_mul (r : Fin (n - 1)) (i : Fin n → I) :
    intertwiner P r * e i = e (i ∘ transposition r) * intertwiner P r := by
  apply eq_of_forall_mul_e_eq
  intro j
  rw [mul_assoc, mul_assoc, e_mul_e, mul_ite, mul_zero]
  by_cases h : i = j
  · subst j
    simp only [ite_true, e_mul_intertwiner_mul_e]
  · rw [ite_eq_right h]
    have hs : i ∘ transposition r ≠ j ∘ transposition r :=
      (transposition r).surjective.injective_comp_right.ne h
    calc 0 = (e (i ∘ transposition r) * e (j ∘ transposition r)) *
          (intertwiner P r * e j) := by rw [e_mul_e, ite_eq_right hs, zero_mul]
      _ = _ := by rw [mul_assoc, e_mul_intertwiner_mul_e]

/-- On a fixed sequence the square is the idempotent on equal colours and the evaluated
quadratic parameter on distinct colours. -/
@[simp]
theorem intertwiner_sq_mul_e (r : Fin (n - 1)) (i : Fin n → I) :
    intertwiner P r ^ 2 * e i =
      if i (strand r) = i (strandSucc r) then e i else
        orderedProdEval ![y (strand r), y (strandSucc r)]
          (P.Q (i (strand r)) (i (strandSucc r))) * e i := by
  rw [pow_two, mul_assoc, ← e_mul_intertwiner_mul_e r i, ← mul_assoc]
  by_cases hi : i (strand r) = i (strandSucc r)
  · have hs : i ∘ transposition r = i := by
      rw [transposition_eq_swap]
      exact funext (Equiv.apply_swap_eq_self hi)
    rw [hs, intertwiner_mul_e, ite_eq_left hi, ite_eq_left hi]
    exact reflection_mul_self (by simpa only [mk_eq_strand, mk_eq_strandSucc] using hi)
  · have hs : (i ∘ transposition r) (strand r) ≠ (i ∘ transposition r) (strandSucc r) := by
      simpa only [Function.comp_apply, transposition_apply_strand,
        transposition_apply_strandSucc] using Ne.symm hi
    rw [intertwiner_mul_e, intertwiner_mul_e, ite_eq_right hi, ite_eq_right hi, ite_eq_right hs,
      mul_assoc]
    have he : e (i ∘ transposition r) * (psi (P := P) r * e i) = psi r * e i := by
      simpa only [transposition_eq_swap, mk_eq_strand, mk_eq_strandSucc] using
        e_mul_psi_mul_e (P := P) r i
    rw [he, ← mul_assoc]
    simpa only [mk_eq_strand, mk_eq_strandSucc] using psi_mul_self_mul_e (P := P) r i

/-- Adjacent crossing intertwiners satisfy the braid relation. -/
theorem intertwiner_braid {r s : Fin (n - 1)} (h : (r : ℕ) + 1 = s) :
    intertwiner P r * intertwiner P s * intertwiner P r =
      intertwiner P s * intertwiner P r * intertwiner P s := by
  apply eq_of_polynomialRepresentation_single_eq
  intro _ i f
  have hab := strand_ne_strandSucc r
  have hb := strand_eq_strandSucc_of_succ h
  have hbc : strandSucc r ≠ strandSucc s := hb ▸ strand_ne_strandSucc s
  have hac := strand_ne_strandSucc_of_succ h
  simp only [map_mul, mul_apply_eq_comp, polynomialRepresentation_intertwiner_single,
    transposition_eq_swap, hb, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
    Equiv.swap_apply_of_ne_of_ne hab hac, rename_rename, Matrix.comp_vec2]
  simp only [Function.comp_assoc, ← Equiv.Perm.coe_mul, ← mul_assoc, swap_braid hab hbc.symm]
  congr 1
  ring

/-- Crossing intertwiners on disjoint pairs of strands commute. -/
theorem commute_intertwiner {r s : Fin (n - 1)} (h : (r : ℕ) + 2 ≤ s ∨ (s : ℕ) + 2 ≤ r) :
    Commute (intertwiner P r) (intertwiner P s) := by
  rw [commute_iff_eq]
  apply eq_of_polynomialRepresentation_single_eq
  intro _ i f
  have hdisjoint := nodup_strand_strandSucc_strand_strandSucc h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    or_false, not_or, and_true] at hdisjoint
  obtain ⟨⟨_, hr₁, hr₂⟩, ⟨hr₃, hr₄⟩, _⟩ := hdisjoint
  simp only [map_mul, mul_apply_eq_comp, polynomialRepresentation_intertwiner_single,
    transposition_eq_swap, Function.comp_apply,
    Equiv.swap_apply_of_ne_of_ne (Ne.symm hr₁) (Ne.symm hr₃),
    Equiv.swap_apply_of_ne_of_ne (Ne.symm hr₂) (Ne.symm hr₄),
    Equiv.swap_apply_of_ne_of_ne hr₁ hr₂, Equiv.swap_apply_of_ne_of_ne hr₃ hr₄,
    rename_rename, Matrix.comp_vec2, Function.comp_assoc]
  simp only [← transposition_eq_swap, ← Equiv.Perm.coe_mul,
    transposition_mul_transposition_comm h]
  congr 1
  ring

/-- A product of crossing intertwiners along a reduced word depends only on its permutation. -/
theorem intertwiner_prod_eq_of_isReduced {ω ω' : List (Fin (n - 1))}
    (hω : (permCoxeterSystem n).IsReduced ω) (hω' : (permCoxeterSystem n).IsReduced ω')
    (h : (permCoxeterSystem n).wordProd ω = (permCoxeterSystem n).wordProd ω') :
    (ω.map (intertwiner P)).prod = (ω'.map (intertwiner P)).prod :=
  matsumoto (permCoxeterSystem n) (intertwiner P)
    (prod_map_braidWord_coxeterMatrixA _ (fun h => (commute_intertwiner h).eq)
      (fun h => h.elim intertwiner_braid fun h => (intertwiner_braid h).symm))
    hω hω' h

end TauCeti.KLR.QuiverHeckeAlgebra
