/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.ResolutionIntertwiner.Basic
import TauCeti.Algebra.Polynomial.Semiconj
import Mathlib.Algebra.Ring.Semiconj
import Mathlib.Tactic.NoncommRing

/-!
# Contracting a crossing with a resolution intertwiner

All formulas here are right-multiplied by the sequence idempotent `e i`, the identity of the
corner algebra at `i`; they are equalities in the KLR algebra between elements of the
principal left ideal `R e i`.

On unequal colours at strands `r` and `r + 1`, a crossing followed by a resolution
intertwiner, times `e i`, is the parameter polynomial in the two adjacent dots times `e i`.
On equal colours it is `e i` plus the equal-colour reflection. On equal colours, after left
multiplication by `p(yᵣ)`, subtracting the term `p(yᵣ) * e i` leaves the reflection times
`p(yᵣ₊₁)`.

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

/-- On equal colours, a crossing followed by a resolution intertwiner, cut by the sequence
idempotent `e i`, is the crossing times the dot difference `yᵣ₊₁ - yᵣ` times `e i`, as in
Kang–Kashiwara (4.26). -/
theorem psi_mul_resolutionIntertwiner_mul_e_of_eq (r : Fin (n - 1)) (i : Fin n → I)
    (h : i (strand r) = i (strandSucc r)) :
    psi (P := P) r * resolutionIntertwiner P r * e i =
      psi r * (y (strandSucc r) - y (strand r)) * e i := by
  have hi : i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩ := by
    simpa only [mk_eq_strand, mk_eq_strandSucc] using h
  have hs := (SemiconjBy.sub_right (reflection_mul_y (P := P) hi)
    (reflection_mul_y_succ (P := P) hi)).eq
  simp only [mk_eq_strand, mk_eq_strandSucc] at hs
  have hc := ((commute_y_e (P := P) (strand r) i).sub_left
    (commute_y_e (P := P) (strandSucc r) i)).eq
  rw [mul_assoc, resolutionIntertwiner_mul_e, ite_eq_left h, ← hs,
    ← mul_assoc, psi_mul_reflection hi]
  convert congrArg (fun z => -(psi r * z)) hc.symm using 1 <;> noncomm_ring

/-- On equal colours, the crossing–intertwiner contraction cut by the sequence idempotent
`e i` is `e i` plus the equal-colour reflection. -/
theorem psi_mul_resolutionIntertwiner_mul_e_eq_add_reflection (r : Fin (n - 1))
    (i : Fin n → I) (h : i (strand r) = i (strandSucc r)) :
    psi (P := P) r * resolutionIntertwiner P r * e i = e i + reflection r i := by
  rw [psi_mul_resolutionIntertwiner_mul_e_of_eq r i h]
  simpa only [mk_eq_strand, mk_eq_strandSucc] using psi_mul_y_sub_mul_e (P := P) (r := r)
    (by simpa only [mk_eq_strand, mk_eq_strandSucc] using h)

/-- On distinct colours, the crossing–intertwiner contraction cut by the sequence idempotent
`e i` is the parameter polynomial `Q` of the two colours, evaluated at the two adjacent dots,
times `e i`. -/
theorem psi_mul_resolutionIntertwiner_mul_e_of_ne (r : Fin (n - 1)) (i : Fin n → I)
    (h : i (strand r) ≠ i (strandSucc r)) :
    psi (P := P) r * resolutionIntertwiner P r * e i =
      orderedProdEval ![y (strand r), y (strandSucc r)]
        (P.Q (i (strand r)) (i (strandSucc r))) * e i := by
  rw [mul_assoc, resolutionIntertwiner_mul_e, ite_eq_right h, ← mul_assoc]
  simpa only [mk_eq_strand, mk_eq_strandSucc] using psi_mul_self_mul_e (P := P) r i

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

end TauCeti.KLR.QuiverHeckeAlgebra
