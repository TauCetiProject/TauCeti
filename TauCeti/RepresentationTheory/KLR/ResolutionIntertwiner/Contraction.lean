/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.ResolutionIntertwiner.Basic
import TauCeti.Algebra.Polynomial.Semiconj
import Mathlib.Algebra.Polynomial.Smeval
import Mathlib.Tactic.NoncommRing

/-!
# Contracting a crossing with a resolution intertwiner

A crossing followed by a resolution intertwiner contracts to the parameter polynomial on
unequal colours. On equal colours it is the identity plus the equal-colour reflection.
On equal colours, after multiplication by a polynomial in the left dot, its difference from
that polynomial is a left multiple of the same polynomial in the right dot.

This is the local calculation in the composite of the two maps of the cyclotomic
induction resolution. It holds over every commutative ring and for all parameters.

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

/-- On equal colours a crossing followed by a resolution intertwiner is a crossing times
the dot difference, as in Kang–Kashiwara (4.26). -/
theorem psi_mul_resolutionIntertwiner_mul_e_of_eq (r : Fin (n - 1)) (i : Fin n → I)
    (h : i (strand r) = i (strandSucc r)) :
    psi (P := P) r * resolutionIntertwiner P r * e i =
      psi r * (y (strandSucc r) - y (strand r)) * e i := by
  have hi : i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩ := by
    simpa only [mk_eq_strand, mk_eq_strandSucc] using h
  have h₁ := reflection_mul_y (P := P) hi
  have h₂ := reflection_mul_y_succ (P := P) hi
  have h₃ := psi_mul_reflection (P := P) hi
  have h₄ := (commute_y_e (P := P) (strand r) i).eq
  have h₅ := (commute_y_e (P := P) (strandSucc r) i).eq
  simp only [mk_eq_strand, mk_eq_strandSucc] at h₁ h₂
  rw [mul_assoc, resolutionIntertwiner_mul_e, ite_eq_left h]
  simp only [mul_sub, sub_mul]
  rw [← h₂, ← h₁]
  simp only [← mul_assoc]
  rw [h₃]
  noncomm_ring [h₄, h₅]

/-- On equal colours the crossing–intertwiner contraction is identity plus reflection. -/
theorem psi_mul_resolutionIntertwiner_mul_e_eq_add_reflection (r : Fin (n - 1))
    (i : Fin n → I) (h : i (strand r) = i (strandSucc r)) :
    psi (P := P) r * resolutionIntertwiner P r * e i = e i + reflection r i := by
  rw [psi_mul_resolutionIntertwiner_mul_e_of_eq r i h]
  simpa only [mk_eq_strand, mk_eq_strandSucc] using
    psi_mul_y_sub_mul_e (P := P) (r := r) (i := i)
      (by simpa only [mk_eq_strand, mk_eq_strandSucc] using h)

/-- On distinct colours the crossing–intertwiner contraction is the parameter polynomial. -/
theorem psi_mul_resolutionIntertwiner_mul_e_of_ne (r : Fin (n - 1)) (i : Fin n → I)
    (h : i (strand r) ≠ i (strandSucc r)) :
    psi (P := P) r * resolutionIntertwiner P r * e i =
      orderedProdEval ![y (strand r), y (strandSucc r)]
        (P.Q (i (strand r)) (i (strandSucc r))) * e i := by
  rw [mul_assoc, resolutionIntertwiner_mul_e, ite_eq_right h, ← mul_assoc]
  simpa only [mk_eq_strand, mk_eq_strandSucc] using psi_mul_self_mul_e (P := P) r i

/-- The equal-colour polynomial contraction has an explicit remainder divisible on the
right by the same polynomial in the right dot. This is the equal-colour base calculation
for the near-inverse in the cyclotomic resolution, with any polynomial in place of the
cyclotomic power. -/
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

end TauCeti.KLR.QuiverHeckeAlgebra
