/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.CellSet
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Skew.Schur

/-!
# Skew Schur functions depend only on the cells of the skew shape

The skew Schur function `s_(λ/μ)` in the ring `Λ_R` of symmetric functions over a commutative
ring `R` depends on the skew shape `λ/μ` only through its cell set `λ \ μ`, up to translations
and half turns of the plane, and it factors over a decomposition of that cell set into two pieces
with no row and no column in common. To compare the cells of different diagrams, the cell
`(i, j)` is placed at the point `(i, j)` of `ℤ × ℤ`. For skew shapes `μ ≤ λ`, `μ' ≤ λ'`,
`μ₁ ≤ λ₁` and `μ₂ ≤ λ₂`:

* if `λ' \ μ'` is the translate of `λ \ μ` by a vector of `ℤ × ℤ`, then `s_(λ'/μ') = s_(λ/μ)`;
* if `λ' \ μ'` is the image of `λ \ μ` under a half turn `c ↦ v - c` of the plane, then
  `s_(λ'/μ') = s_(λ/μ)`;
* if `λ \ μ` is the union of a translate of `λ₁ \ μ₁` and a translate of `λ₂ \ μ₂`, no cell of
  the first sharing a row or a column with a cell of the second, then
  `s_(λ/μ) = s_(λ₁/μ₁) s_(λ₂/μ₂)`.

A symmetric function is determined by its specializations to the finite alphabets
(`TauCeti.SymmetricFunction.ext_specialization`), and the specialization of `s_(λ/μ)` to `d`
variables is the skew Schur polynomial (`TauCeti.SymmetricFunction.specialization_skewSchur`). So
the three statements follow from their versions for skew Schur polynomials in
`TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.CellSet`. In finitely many variables a half turn
reverses the alphabet (`TauCeti.skewSchurPoly_eq_rename_rev_of_image_sub`); since a
specialization is symmetric (`TauCeti.SymmetricFunction.rename_specialization`), this reversal
is invisible in `Λ_R`.

## Main results

* `TauCeti.SymmetricFunction.skewSchur_eq_mul_of_image_add`: the skew Schur function of a union
  of translates with no common row or column is the product.
* `TauCeti.SymmetricFunction.skewSchur_eq_of_image_add`: skew Schur functions are invariant under
  translation of the cell set.
* `TauCeti.SymmetricFunction.skewSchur_eq_of_image_sub`: skew Schur functions are invariant under
  a half turn of the cell set.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 5.
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Section 7.10.
* D. Grinberg, V. Reiner, *Hopf algebras in combinatorics*, Exercise 2.3.4(b) (a half turn of
  the skew diagram) and Exercise 2.3.5 (the product of the parts of a skew diagram above and below
  a row `k` with `μ_k ≥ λ_(k+1)`, a case of the product rule).
-/

public section

open MvPolynomial

namespace TauCeti.SymmetricFunction

variable {R : Type*} [CommRing R]

/-- If the cells of the skew shape `outer / inner`, placed in `ℤ × ℤ`, are the union of the cells
of `outer₁ / inner₁` translated by `v₁` and those of `outer₂ / inner₂` translated by `v₂`, and no
cell of the first translate lies in the same row or column as a cell of the second, then the skew
Schur function of `outer / inner` is the product of the other two. -/
theorem skewSchur_eq_mul_of_image_add {inner outer inner₁ outer₁ inner₂ outer₂ : YoungDiagram}
    (hle : inner ≤ outer) (hle₁ : inner₁ ≤ outer₁) (hle₂ : inner₂ ≤ outer₂) (v₁ v₂ : ℤ × ℤ)
    (h : (outer.cells \ inner.cells).image (fun c => ((c.1 : ℤ), (c.2 : ℤ))) =
      (outer₁.cells \ inner₁.cells).image (fun c => ((c.1 : ℤ) + v₁.1, (c.2 : ℤ) + v₁.2)) ∪
        (outer₂.cells \ inner₂.cells).image (fun c => ((c.1 : ℤ) + v₂.1, (c.2 : ℤ) + v₂.2)))
    (hrow : ∀ c₁ ∈ outer₁.cells \ inner₁.cells, ∀ c₂ ∈ outer₂.cells \ inner₂.cells,
      (c₁.1 : ℤ) + v₁.1 ≠ c₂.1 + v₂.1)
    (hcol : ∀ c₁ ∈ outer₁.cells \ inner₁.cells, ∀ c₂ ∈ outer₂.cells \ inner₂.cells,
      (c₁.2 : ℤ) + v₁.2 ≠ c₂.2 + v₂.2) :
    skewSchur R inner outer = skewSchur R inner₁ outer₁ * skewSchur R inner₂ outer₂ :=
  ext_specialization fun d => by
    simpa only [map_mul, specialization_skewSchur] using
      skewSchurPoly_eq_mul_of_image_add hle hle₁ hle₂ v₁ v₂ h hrow hcol

/-- Skew Schur functions are invariant under translation of the cell set: if the cells of
`outer' / inner'`, placed in `ℤ × ℤ`, are those of `outer / inner` translated by `v`, the two skew
Schur functions are equal. -/
theorem skewSchur_eq_of_image_add {inner outer inner' outer' : YoungDiagram}
    (hle : inner ≤ outer) (hle' : inner' ≤ outer') (v : ℤ × ℤ)
    (h : (outer'.cells \ inner'.cells).image (fun c => ((c.1 : ℤ), (c.2 : ℤ))) =
      (outer.cells \ inner.cells).image (fun c => ((c.1 : ℤ) + v.1, (c.2 : ℤ) + v.2))) :
    skewSchur R inner' outer' = skewSchur R inner outer :=
  ext_specialization fun d => by
    simpa only [specialization_skewSchur] using skewSchurPoly_eq_of_image_add hle hle' v h

/-- Skew Schur functions are invariant under a half turn of the cell set: if the cells of
`outer' / inner'`, placed in `ℤ × ℤ`, are the images of those of `outer / inner` under the half
turn `c ↦ v - c`, the two skew Schur functions are equal. -/
theorem skewSchur_eq_of_image_sub {inner outer inner' outer' : YoungDiagram}
    (hle : inner ≤ outer) (hle' : inner' ≤ outer') (v : ℤ × ℤ)
    (h : (outer'.cells \ inner'.cells).image (fun c => ((c.1 : ℤ), (c.2 : ℤ))) =
      (outer.cells \ inner.cells).image (fun c => (v.1 - c.1, v.2 - c.2))) :
    skewSchur R inner' outer' = skewSchur R inner outer :=
  ext_specialization fun d => by
    -- `Fin.revPerm_apply` turns `rename Fin.rev` into a renaming along the permutation
    -- `Fin.revPerm`, which fixes every specialization.
    rw [specialization_skewSchur, skewSchurPoly_eq_rename_rev_of_image_sub hle hle' v h,
      ← specialization_skewSchur, ← funext (Fin.revPerm_apply (n := d)),
      rename_specialization]

end TauCeti.SymmetricFunction
