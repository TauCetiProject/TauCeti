/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.ResolutionIntertwiner.Basic
import TauCeti.Algebra.Polynomial.Semiconj
import TauCeti.RepresentationTheory.KLR.Scalars
import Mathlib.Algebra.Ring.Semiconj
import Mathlib.Tactic.NoncommRing

/-!
# Contracting a crossing with a resolution intertwiner

All formulas here are right-multiplied by the sequence idempotent `e i`, the identity of the
corner algebra at `i`; they are equalities in the KLR algebra between elements of the
principal left ideal `R e i`.

On unequal colours at strands `r` and `r + 1`, a crossing followed by a resolution
intertwiner, times `e i`, is the parameter polynomial in the two adjacent dots times `e i`
(`TauCeti.KLR.QuiverHeckeAlgebra.psi_mul_resolutionIntertwiner_mul_e_of_ne`).
On equal colours it is `e i` plus the equal-colour reflection. On equal colours, after left
multiplication by `p(yᵣ)`, subtracting the term `p(yᵣ) * e i` leaves the reflection times
`p(yᵣ₊₁)`.

On three strands, the braid relation moves the intertwiner `gᵤ` past the crossings
`ψᵤ ψᵤ₊₁` when the outer colours agree: on a different middle colour it leaves the braid defect,
and on three equal colours it splits into the dot difference and the braid-rotated crossings.

This is the local calculation in the composite of the presenting map `P` of the cyclotomic
induction resolution and its auxiliary near-inverse `Q`. It holds over every commutative
ring and for all parameters.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, Theorem 4.15, (4.26) and its equal-colour base case.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open Polynomial BraidGroup

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ}

/-- On unequal colours, the crossing–intertwiner contraction cut by the sequence idempotent
`e i` is the parameter polynomial `Q_(iᵣ,iᵣ₊₁)(yᵣ, yᵣ₊₁)` times `e i`. -/
@[simp]
theorem psi_mul_resolutionIntertwiner_mul_e_of_ne (r : Fin (n - 1)) (i : Fin n → I)
    (h : i (strand r) ≠ i (strandSucc r)) :
    psi (P := P) r * resolutionIntertwiner P r * e i =
      orderedProdEval ![y (strand r), y (strandSucc r)]
        (P.Q (i (strand r)) (i (strandSucc r))) * e i := by
  rw [mul_assoc, resolutionIntertwiner_mul_e, ite_eq_right h, ← mul_assoc, psi_mul_self_mul_e]
  simp only [mk_eq_strand, mk_eq_strandSucc]

/-- On equal colours, the crossing–intertwiner contraction cut by the sequence idempotent
`e i` is `e i` plus the equal-colour reflection. -/
@[simp]
theorem psi_mul_resolutionIntertwiner_mul_e_eq_add_reflection (r : Fin (n - 1))
    (i : Fin n → I) (h : i (strand r) = i (strandSucc r)) :
    psi (P := P) r * resolutionIntertwiner P r * e i = e i + reflection r i := by
  have hi : i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩ := by
    simpa only [mk_eq_strand, mk_eq_strandSucc] using h
  have hd := psi_mul_y_sub_mul_e (P := P) hi
  simp only [mk_eq_strand, mk_eq_strandSucc] at hd
  calc
    _ = (psi r * (y (strandSucc r) - y (strand r)) * e i) * reflection r i := by
      rw [mul_assoc, resolutionIntertwiner_mul_e, ite_eq_left h,
        mul_assoc, mul_assoc, e_mul_reflection hi]
    _ = e i + reflection r i := by
      rw [hd, add_mul, e_mul_reflection hi, reflection_mul_self hi, add_comm]

/-- On equal colours, a crossing followed by a resolution intertwiner, cut by the sequence
idempotent `e i`, is the crossing times the dot difference `yᵣ₊₁ - yᵣ` times `e i`, as in
Kang–Kashiwara (4.26). -/
theorem psi_mul_resolutionIntertwiner_mul_e_of_eq (r : Fin (n - 1)) (i : Fin n → I)
    (h : i (strand r) = i (strandSucc r)) :
    psi (P := P) r * resolutionIntertwiner P r * e i =
      psi r * (y (strandSucc r) - y (strand r)) * e i := by
  rw [psi_mul_resolutionIntertwiner_mul_e_eq_add_reflection r i h]
  symm
  simpa only [mk_eq_strand, mk_eq_strandSucc] using psi_mul_y_sub_mul_e (P := P) (r := r)
    (by simpa only [mk_eq_strand, mk_eq_strandSucc] using h)

/-- On equal colours, left multiplication by `p(yᵣ)` turns the crossing–intertwiner
contraction, cut by the sequence idempotent `e i`, into `p(yᵣ) * e i` plus a remainder: the
reflection times `p(yᵣ₊₁)`, divisible on the right by the same polynomial in the right dot.
In the equal-colour base calculation of Kang–Kashiwara's near-inverse, `p` is the monic
cyclotomic polynomial, which may have nonzero lower terms. Here `p` is arbitrary, so that
case and Tau Ceti's dot-power specialization are both instances. -/
theorem aeval_y_mul_psi_mul_resolutionIntertwiner_mul_e (r : Fin (n - 1))
    (i : Fin n → I) (h : i (strand r) = i (strandSucc r)) (p : k[X]) :
    aeval (y (P := P) (strand r)) p * psi r * resolutionIntertwiner P r * e i =
      aeval (y (strand r)) p * e i + reflection r i * aeval (y (strandSucc r)) p := by
  have hs : SemiconjBy (reflection (P := P) r i)
      (y (strandSucc r)) (y (strand r)) := by
    simpa only [SemiconjBy, mk_eq_strand, mk_eq_strandSucc] using
      reflection_mul_y_succ (P := P) (r := r) (i := i)
        (by simpa only [mk_eq_strand, mk_eq_strandSucc] using h)
  rw [mul_assoc (aeval _ p), mul_assoc (aeval _ p),
    psi_mul_resolutionIntertwiner_mul_e_eq_add_reflection r i h, mul_add,
    aeval_eq_smeval, aeval_eq_smeval, (hs.smeval_right p).eq]

/-- On three strands with equal outer colours and a different middle colour, the braid relation
moves the intertwiner `g_u` past the two crossings, leaving the braid defect. -/
theorem psi_mul_psi_mul_resolutionIntertwiner_mul_e_of_ne (u : ℕ) (hu : u + 2 ≤ n)
    (j : Fin (n + 1) → I) (hne : j ⟨u, by omega⟩ ≠ j ⟨u + 1, by omega⟩)
    (heq : j ⟨u, by omega⟩ = j ⟨u + 1 + 1, by omega⟩) :
    psi ⟨u, by omega⟩ * psi ⟨u + 1, by omega⟩ *
        (resolutionIntertwiner P ⟨u, by omega⟩ * e j) =
      psi ⟨u + 1, by omega⟩ * psi ⟨u, by omega⟩ * psi ⟨u + 1, by omega⟩ * e j -
        orderedProdEval ![y ⟨u, by omega⟩, y ⟨u + 1 + 1, by omega⟩, y ⟨u + 1, by omega⟩]
          (P.braidPolynomial (j ⟨u, by omega⟩) (j ⟨u + 1, by omega⟩)) * e j := by
  have hs := mk_eq_strand (n := n + 1) ⟨u, by omega⟩ (by omega)
  have hs' := mk_eq_strandSucc (n := n + 1) ⟨u, by omega⟩ (by omega)
  have hbr := psi_braid (P := P) (r := ⟨u, by omega⟩) (s := ⟨u + 1, by omega⟩) rfl j
  rw [ite_eq_left heq, sub_mul] at hbr
  rw [resolutionIntertwiner_mul_e, ← hs, ← hs',
    ite_eq_right hne,
    ← mul_assoc, ← hbr]
  abel

/-- On three strands of equal colour, the intertwiner `g_u` after the two crossings splits into
the dot difference `y_(u+1) - y_u` and the braid-rotated crossings times its square. -/
theorem psi_mul_psi_mul_resolutionIntertwiner_mul_e_of_eq (u : ℕ) (hu : u + 2 ≤ n)
    (j : Fin (n + 1) → I) (h1 : j ⟨u, by omega⟩ = j ⟨u + 1, by omega⟩)
    (h2 : j ⟨u, by omega⟩ = j ⟨u + 1 + 1, by omega⟩) :
    psi ⟨u, by omega⟩ * psi ⟨u + 1, by omega⟩ *
        (resolutionIntertwiner P ⟨u, by omega⟩ * e j) =
      psi ⟨u, by omega⟩ * psi ⟨u + 1, by omega⟩ * (orderedProdEval y
        (MvPolynomial.X ⟨u + 1, by omega⟩ - MvPolynomial.X ⟨u, by omega⟩ :
          MvPolynomial (Fin (n + 1)) k) * e j) -
      psi ⟨u + 1, by omega⟩ * psi ⟨u, by omega⟩ * psi ⟨u + 1, by omega⟩ * e j *
        orderedProdEval y ((MvPolynomial.X ⟨u + 1, by omega⟩ - MvPolynomial.X ⟨u, by omega⟩) ^ 2 :
          MvPolynomial (Fin (n + 1)) k) := by
  have hs := mk_eq_strand (n := n + 1) ⟨u, by omega⟩ (by omega)
  have hs' := mk_eq_strandSucc (n := n + 1) ⟨u, by omega⟩ (by omega)
  have hbr := psi_braid (P := P) (r := ⟨u, by omega⟩) (s := ⟨u + 1, by omega⟩) rfl j
  rw [ite_eq_left h2, ← h1, P.braidPolynomial_self, map_zero, zero_mul, sub_mul,
    sub_eq_zero] at hbr
  have hsym : Commute (psi ⟨u, by omega⟩) (orderedProdEval (y (P := P))
      ((MvPolynomial.X ⟨u + 1, by omega⟩ - MvPolynomial.X ⟨u, by omega⟩) ^ 2 :
        MvPolynomial (Fin (n + 1)) k)) :=
    commute_psi_orderedProdEval_of_rename_swap_eq _ (by
      rw [map_pow, map_sub, MvPolynomial.rename_X, MvPolynomial.rename_X,
        ← hs, ← hs', Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      ring)
  have hg : resolutionIntertwiner P ⟨u, by omega⟩ * e j =
      orderedProdEval y (MvPolynomial.X ⟨u + 1, by omega⟩ - MvPolynomial.X ⟨u, by omega⟩ :
        MvPolynomial (Fin (n + 1)) k) * e j -
      orderedProdEval y ((MvPolynomial.X ⟨u + 1, by omega⟩ - MvPolynomial.X ⟨u, by omega⟩) ^ 2 :
        MvPolynomial (Fin (n + 1)) k) * psi ⟨u, by omega⟩ * e j := by
    rw [resolutionIntertwiner_mul_e, ← hs, ← hs',
      ite_eq_left h1,
      reflection_def]
    simp only [← aevalOfCommute_y, map_pow, map_sub, MvPolynomial.aevalOfCommute_X]
    noncomm_ring
  rw [hg, mul_sub, ← hsym.eq]
  congr 1
  rw [mul_assoc (psi _) (orderedProdEval y _), ← (commute_e_orderedProdEval_y _ _).eq,
    ← mul_assoc, ← mul_assoc, ← hbr]

end TauCeti.KLR.QuiverHeckeAlgebra
