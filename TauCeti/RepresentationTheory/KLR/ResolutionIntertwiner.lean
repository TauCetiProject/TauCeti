/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.DotConjugation
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Intertwiners for the cyclotomic resolution

The elements `resolutionIntertwiner r` are the elements `g_r` of Kang–Kashiwara (4.14).
On different adjacent colours they are the crossing. On equal colours they are
`(yᵣ₊₁ - yᵣ) - (yᵣ₊₁ - yᵣ)² ψᵣ`, cut by the sequence idempotent.
They exchange the adjacent dots without a divided-difference correction, even on equal
colours. Products therefore transport polynomials by the corresponding permutation.

These elements enter the map in the reverse direction between the two presenting modules
of the cyclotomic induction module. Polynomial transport supplies its compatibility with
the extra polynomial variable. No homogeneity or domain assumption is needed.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.3, (4.14) and Lemma 4.12.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open _root_.MvPolynomial BraidGroup

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ}

variable (P) in
/-- The intertwiner `g_r` used in the cyclotomic resolution: the crossing on different
colours and the dot difference times the reflection on equal colours. -/
def resolutionIntertwiner (r : Fin (n - 1)) : QuiverHeckeAlgebra P n :=
  psi r * (1 - sameColorIdempotent P r) +
    ((y (strandSucc r) - y (strand r)) -
      (y (strandSucc r) - y (strand r)) ^ 2 * psi r) * sameColorIdempotent P r

/-- The defining expression in terms of the equal-colour projector. -/
theorem resolutionIntertwiner_def (r : Fin (n - 1)) :
    resolutionIntertwiner P r = psi r * (1 - sameColorIdempotent P r) +
      ((y (strandSucc r) - y (strand r)) -
        (y (strandSucc r) - y (strand r)) ^ 2 * psi r) * sameColorIdempotent P r := (rfl)

/-- The component on a sequence is a crossing or a dot difference times a reflection,
according to whether the adjacent colours differ or agree. -/
@[simp]
theorem resolutionIntertwiner_mul_e (r : Fin (n - 1)) (i : Fin n → I) :
    resolutionIntertwiner P r * e i =
      if i (strand r) = i (strandSucc r) then
        (y (strandSucc r) - y (strand r)) * reflection r i
      else psi r * e i := by
  rw [resolutionIntertwiner_def, add_mul, mul_assoc, sub_mul, one_mul,
    sameColorIdempotent_mul_e, mul_assoc, sameColorIdempotent_mul_e]
  simp only [mk_eq_strand, mk_eq_strandSucc]
  split_ifs
  · rw [reflection_def]
    simp only [mk_eq_strand, mk_eq_strandSucc]
    noncomm_ring
  · simp

/-- A sequence idempotent passes through a resolution intertwiner by exchanging its
adjacent colours. -/
theorem e_mul_resolutionIntertwiner (i : Fin n → I) (r : Fin (n - 1)) :
    e i * resolutionIntertwiner P r =
      resolutionIntertwiner P r * e (i ∘ Equiv.swap (strand r) (strandSucc r)) := by
  have hp (z : QuiverHeckeAlgebra P n) :
      e i * (psi r * z) = psi r *
        (e (i ∘ Equiv.swap (strand r) (strandSucc r)) * z) := by
    rw [← mul_assoc, e_mul_psi, mul_assoc]
    simp only [mk_eq_strand, mk_eq_strandSucc]
  by_cases hi : i (strand r) = i (strandSucc r)
  · have he : i ∘ Equiv.swap (strand r) (strandSucc r) = i :=
      funext (Equiv.apply_swap_eq_self hi)
    simp only [resolutionIntertwiner_def]
    noncomm_ring [hp, e_mul_psi, mk_eq_strand, mk_eq_strandSucc, he,
      (commute_y_e (P := P) (strand r) i).symm.left_comm,
      (commute_y_e (P := P) (strandSucc r) i).symm.left_comm,
      e_mul_sameColorIdempotent, sameColorIdempotent_mul_e, hi]
  · simp only [resolutionIntertwiner_def]
    noncomm_ring [hp, e_mul_psi, mk_eq_strand, mk_eq_strandSucc,
      (commute_y_e (P := P) (strand r) i).symm.left_comm,
      (commute_y_e (P := P) (strandSucc r) i).symm.left_comm,
      e_mul_sameColorIdempotent, sameColorIdempotent_mul_e, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right, hi, Ne.symm hi]

/-- A product of resolution intertwiners transports the colour idempotents by the same
permutation as a word of crossings. -/
theorem e_mul_resolutionIntertwiner_prod (ω : List (Fin (n - 1))) (i : Fin n → I) :
    e i * (ω.map (resolutionIntertwiner P)).prod =
      (ω.map (resolutionIntertwiner P)).prod * e (i ∘ (ω.map transposition).prod) := by
  induction ω generalizing i with
  | nil => simp
  | cons r ω ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← mul_assoc, e_mul_resolutionIntertwiner, mul_assoc, ih, ← mul_assoc]
    simp only [Equiv.Perm.coe_mul, transposition_eq_swap, Function.comp_assoc]

/-- The resolution intertwiner exchanges the two adjacent dots and commutes with all others.
This is the first identity of Kang–Kashiwara Lemma 4.12. -/
theorem resolutionIntertwiner_mul_y (r : Fin (n - 1)) (t : Fin n) :
    resolutionIntertwiner P r * y t =
      y (Equiv.swap (strand r) (strandSucc r) t) * resolutionIntertwiner P r := by
  apply eq_of_forall_mul_e_eq
  intro i
  rw [mul_assoc, (commute_y_e t i).eq, ← mul_assoc, resolutionIntertwiner_mul_e,
    mul_assoc, resolutionIntertwiner_mul_e]
  by_cases hi : i (strand r) = i (strandSucc r)
  · simp only [hi, ↓reduceIte]
    have hc : ∀ s, Commute (y (strandSucc r) - y (strand r)) (y (P := P) s) :=
      fun s => (commute_y _ _).sub_left (commute_y _ _)
    have hr := reflection_mul_y_swap (P := P) (r := r) (i := i)
      (by simpa only [mk_eq_strand, mk_eq_strandSucc] using hi) t
    simp only [mk_eq_strand, mk_eq_strandSucc] at hr
    rw [mul_assoc, hr, ← mul_assoc, (hc _).eq, mul_assoc]
  · simp only [hi, ↓reduceIte]
    rw [mul_assoc, ← (commute_y_e t i).eq, ← mul_assoc]
    by_cases ht : t = strand r
    · subst t
      rw [Equiv.swap_apply_left]
      simpa only [mk_eq_strand, mk_eq_strandSucc, mul_assoc] using
        (y_mul_psi_mul_e_of_ne (P := P) r i
          (by simpa only [mk_eq_strand, mk_eq_strandSucc] using hi)).symm
    · by_cases ht' : t = strandSucc r
      · subst t
        rw [Equiv.swap_apply_right]
        simpa only [mk_eq_strand, mk_eq_strandSucc, mul_assoc] using
          psi_mul_y_mul_e_of_ne (P := P) r i
            (by simpa only [mk_eq_strand, mk_eq_strandSucc] using hi)
      · rw [Equiv.swap_apply_of_ne_of_ne ht ht', (commute_psi_y r t
          (fun h => ht (Fin.ext (by simpa using h)))
          (fun h => ht' (Fin.ext (by simpa using h)))).eq,
          mul_assoc]

/-- Moving a polynomial through the resolution intertwiner only transposes its variables;
there is no Demazure correction. -/
theorem resolutionIntertwiner_mul_orderedProdEval (r : Fin (n - 1))
    (p : MvPolynomial (Fin n) k) :
    resolutionIntertwiner P r * orderedProdEval y p =
      orderedProdEval y (rename (Equiv.swap (strand r) (strandSucc r)) p) *
        resolutionIntertwiner P r := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [Algebra.commutes]
  | add p q hp hq => simp [mul_add, add_mul, hp, hq]
  | mul_X p t hp =>
    simp only [map_mul, rename_X, orderedProdEval_y_mul, orderedProdEval_X]
    rw [← mul_assoc, hp, mul_assoc, resolutionIntertwiner_mul_y, ← mul_assoc]

/-- A product of resolution intertwiners transports polynomials by its permutation of strands.
No reducedness assumption is needed. -/
theorem resolutionIntertwiner_prod_mul_orderedProdEval (ω : List (Fin (n - 1)))
    (p : MvPolynomial (Fin n) k) :
    (ω.map (resolutionIntertwiner P)).prod * orderedProdEval y p =
      orderedProdEval y (rename (ω.map transposition).prod p) *
        (ω.map (resolutionIntertwiner P)).prod := by
  induction ω generalizing p with
  | nil => simp
  | cons r ω ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [mul_assoc, ih, ← mul_assoc, resolutionIntertwiner_mul_orderedProdEval,
      mul_assoc]
    simp only [rename_rename, transposition_eq_swap, Equiv.Perm.coe_mul,
      Function.comp_def]

end TauCeti.KLR.QuiverHeckeAlgebra
