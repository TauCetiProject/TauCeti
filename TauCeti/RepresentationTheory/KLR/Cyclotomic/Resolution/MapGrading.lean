/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Grading
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Differential
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.ReverseMap
public import TauCeti.RepresentationTheory.KLR.ResolutionIntertwiner.Grading
import TauCeti.Data.Fin.Basic

/-!
# Degrees of the cyclotomic resolution maps

The differential `P : K₁ → K₀` multiplies on the right by `a^Λ(y₁) ψ₁ ⋯ ψₙ`.
On a right colour summand with first colour `c`, its degree is
`2d_c Λ_c + ∑_(r > 0) -(α_c, α_(i_r))`.
The reverse map `Q : K₀ → K₁` moves the last colour `c` to the front. Its degree is the
sum of the resolution intertwiner degrees with the preceding colours: an equal colour
contributes `2d_c`, and a different colour contributes `-(α_c, α_(i_r))`.

This file proves these formulas both for the multiplying elements and for the induced maps
on homogeneous representatives in the partial cyclotomic quotients. The multiplying elements
belong to the prescribed coloured word spans for all parameters; the quotient degree statements
require homogeneous parameters. These shifts allow the presenting maps to be used in graded
cyclotomic induction resolutions.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.3, (4.11)–(4.15).
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open BraidGroup

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) {n : ℕ}

/-- The crossing word moves the last source colour past all preceding colours. -/
theorem resolutionCrossingWord_mul_e_mem_gradedPiece (i : Fin (n + 1) → I) :
    resolutionCrossingWord P n * e i ∈ gradedPiece P (n + 1)
      (∑ r : Fin n, A.crossingDegree (i r.castSucc) (i (Fin.last n))) := by
  simpa only [resolutionCrossingWord_def, SymmetrizableDatum.wordDegree_def,
    coloredWordDegree_finRange A.crossingDegree A.crossingDegree_comm] using
    psi_prod_mul_e_mem_gradedPiece P (List.finRange (n + 1 - 1)) i

/-- The reverse word moves the first source colour past all subsequent colours. -/
theorem resolutionIntertwinerWord_mul_e_mem_gradedPiece (i : Fin (n + 1) → I) :
    resolutionIntertwinerWord P n (by omega) * e i ∈ gradedPiece P (n + 1)
      (∑ r : Fin n, A.resolutionIntertwinerDegree (i 0) (i r.succ)) := by
  simpa only [resolutionIntertwinerWord_eq_prod_finRange,
    SymmetrizableDatum.resolutionIntertwinerWordDegree_def,
    coloredWordDegree_reverse_finRange] using
    resolutionIntertwiner_prod_mul_e_mem_gradedPiece P (List.finRange (n + 1 - 1)).reverse i

/-- The coloured element defining the differential has the dot degree of its cyclotomic
factor plus the degrees of the crossings of the last source strand. -/
theorem cyclotomicFactor_mul_resolutionCrossingWord_mul_e_mem_gradedPiece
    (i : Fin (n + 1) → I) :
    cyclotomicFactor P Λ n * resolutionCrossingWord P n * e i ∈ gradedPiece P (n + 1)
      (Λ (i (Fin.last n)) • (2 * (A.symmetrizer (i (Fin.last n)) : ℤ)) +
        ∑ r : Fin n, A.crossingDegree (i r.castSucc) (i (Fin.last n))) := by
  let j := i ∘ ((finRotate (n + 1))⁻¹ : Equiv.Perm (Fin (n + 1)))
  have he : e j * (resolutionCrossingWord P n * e i) =
      resolutionCrossingWord P n * e i := by
    rw [← mul_assoc, e_mul_resolutionCrossingWord, mul_assoc]
    have hj : j ∘ finRotate (n + 1) = i := by ext r; simp [j]
    rw [hj, e_mul_e, ite_eq_left rfl]
  have h := SetLike.mul_mem_graded
    (y_pow_mul_e_mem_gradedPiece P 0 j (Λ (j 0)))
    (resolutionCrossingWord_mul_e_mem_gradedPiece P i)
  have hj0 : j 0 = i (Fin.last n) := by
    simp only [j, Function.comp_apply, Equiv.Perm.inv_def, Fin.finRotate_symm_zero]
  rw [← cyclotomicFactor_mul_e] at h
  simpa only [mul_assoc, he, hj0] using h

/-- With the source idempotent on the left, the differential has degree determined by the
first colour, which becomes the last colour after multiplying by the crossing word. -/
theorem e_mul_cyclotomicFactor_mul_resolutionCrossingWord_mem_gradedPiece
    (i : Fin (n + 1) → I) :
    e i * (cyclotomicFactor P Λ n * resolutionCrossingWord P n) ∈ gradedPiece P (n + 1)
      (Λ (i 0) • (2 * (A.symmetrizer (i 0) : ℤ)) +
        ∑ r : Fin n, A.crossingDegree (i r.succ) (i 0)) := by
  have h := cyclotomicFactor_mul_resolutionCrossingWord_mul_e_mem_gradedPiece P Λ
    (i ∘ finRotate (n + 1))
  rw [mul_assoc, ← e_mul_resolutionCrossingWord, ← mul_assoc,
    (commute_cyclotomicFactor_e i).eq, mul_assoc] at h
  simpa only [Function.comp_apply, Fin.finRotate_castSucc, finRotate_last] using h

/-- With the source idempotent on the left, the reverse map has the sum of the local
intertwiner degrees between the last colour and each preceding colour. -/
theorem e_mul_resolutionIntertwinerWord_mem_gradedPiece (i : Fin (n + 1) → I) :
    e i * resolutionIntertwinerWord P n (by omega) ∈ gradedPiece P (n + 1)
      (∑ r : Fin n, A.resolutionIntertwinerDegree (i (Fin.last n)) (i r.castSucc)) := by
  rw [e_mul_resolutionIntertwinerWord]
  simpa only [Function.comp_apply, Equiv.Perm.inv_def, Fin.finRotate_symm_zero,
    Fin.finRotate_symm_succ] using
    resolutionIntertwinerWord_mul_e_mem_gradedPiece P
      (i ∘ ((finRotate (n + 1))⁻¹ : Equiv.Perm (Fin (n + 1))))

end TauCeti.KLR.QuiverHeckeAlgebra

namespace TauCeti.KLR.BlockCyclotomicModule

open QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) {n : ℕ}
  [Fact P.IsHomogeneous]

/-- The differential sends a homogeneous representative in a right colour summand to the
degree shifted by its cyclotomic dot factor and the crossings of its first strand. -/
theorem resolutionDifferential_mk_mul_e_mem_grading_piece {d : ℤ}
    {x : QuiverHeckeAlgebra P (n + 1)} (hx : x ∈ gradedPiece P (n + 1) d)
    (i : Fin (n + 1) → I) :
    resolutionDifferential P Λ n (mk P Λ 1 n (n + 1) (by omega) (x * e i)) ∈
      (grading P Λ 0 n (n + 1) (by omega)).piece
        (d + (Λ (i 0) • (2 * (A.symmetrizer (i 0) : ℤ)) +
          ∑ r : Fin n, A.crossingDegree (i r.succ) (i 0))) := by
  rw [resolutionDifferential_mk, mul_assoc]
  exact mk_mem_grading_piece P Λ 0 n (n + 1) _
    (SetLike.mul_mem_graded hx
      (e_mul_cyclotomicFactor_mul_resolutionCrossingWord_mem_gradedPiece P Λ i))

/-- The reverse map shifts the degree on a right colour summand by the sum of the local
intertwiner degrees between the last strand and the strands it passes. -/
theorem resolutionIntertwinerMap_mk_mul_e_mem_grading_piece {d : ℤ}
    {x : QuiverHeckeAlgebra P (n + 1)} (hx : x ∈ gradedPiece P (n + 1) d)
    (i : Fin (n + 1) → I) :
    resolutionIntertwinerMap P Λ n (mk P Λ 0 n (n + 1) (by omega) (x * e i)) ∈
      (grading P Λ 1 n (n + 1) (by omega)).piece
        (d + ∑ r : Fin n, A.resolutionIntertwinerDegree (i (Fin.last n)) (i r.castSucc)) := by
  rw [resolutionIntertwinerMap_mk, mul_assoc]
  exact mk_mem_grading_piece P Λ 1 n (n + 1) _
    (SetLike.mul_mem_graded hx (e_mul_resolutionIntertwinerWord_mem_gradedPiece P i))

end TauCeti.KLR.BlockCyclotomicModule
