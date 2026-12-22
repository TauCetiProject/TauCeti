/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Ribbon
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Word
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Elementary
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Skew

/-!
# Ribbon Schur polynomials

The **ribbon Schur polynomial** `r_α` of a composition `α` of `n` is the skew Schur polynomial of
the ribbon of `α` (`Composition.ribbonOuter` / `Composition.ribbonInner`): the skew shape whose
rows, read from the bottom, have the lengths `α₀, α₁, …`, each row starting directly above the last
cell of the row below it. Ribbon Schur polynomials interpolate between `h_n = r_(n)` and
`e_n = r_(1, …, 1)`, and they are the images of the ribbon basis of the noncommutative symmetric
functions.

A semistandard tableau of a ribbon is the same as a word with descent composition `α`, that is,
with `Composition.ofDescentSet n (descentSet w) = α` (`Composition.ribbonTableauEquiv`), so `r_α`
is the sum of the monomials `x_(w 0) ⋯ x_(w (n-1))` over the words `w` that weakly increase within
each block of `α` and strictly decrease between consecutive blocks
(`TauCeti.ribbonSchurPoly_eq_sum_prod_X`). The words weakly increasing within each block of a
composition `β` are those whose descent composition `β` refines, and their monomials add up to
`h_β = h_(β₀) h_(β₁) ⋯` (`TauCeti.prod_hsymm_eq_sum_prod_X`, in
`TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Word`). Möbius inversion in the refinement
order (`Composition.sum_neg_one_pow_length_sub_length_right`) then expresses `r_α` in the `h_β`
for the compositions `β` that `α` refines.

## Main definitions

* `TauCeti.ribbonSchurPoly N R α`: the ribbon Schur polynomial of `α` in `N` variables.

## Main results

* `TauCeti.ribbonSchurPoly_eq_sum_prod_X`: the word model of `r_α`.
* `TauCeti.ribbonSchurPoly_single`, `TauCeti.ribbonSchurPoly_ones`: `r_(n) = h_n` and
  `r_(1, …, 1) = e_n`.
* `TauCeti.ribbonSchurPoly_eq_sum_neg_one_pow_mul_prod_hsymm`: **the expansion of ribbon Schur
  polynomials in the complete homogeneous products**,
  `r_α = ∑_β (-1)^(ℓ(α) - ℓ(β)) h_β`, the sum over the compositions `β` that `α` refines.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, second edition, Chapter I, §5,
  (5.4).
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  §7.16, Theorem 7.16.1, and §7.23.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, Exercise 2.9.14.
-/

public section

namespace TauCeti

open Finset MvPolynomial

variable {n : ℕ}

section CommSemiring

variable (N : ℕ) (R : Type*) [CommSemiring R]

/-- The **ribbon Schur polynomial** `r_α` of a composition `α` in `N` variables: the skew Schur
polynomial of the ribbon of `α`. -/
noncomputable def ribbonSchurPoly (α : Composition n) : MvPolynomial (Fin N) R :=
  skewSchurPoly N R α.ribbonInner α.ribbonOuter

/-- Unfolds `TauCeti.ribbonSchurPoly`. -/
theorem ribbonSchurPoly_def (α : Composition n) :
    ribbonSchurPoly N R α = skewSchurPoly N R α.ribbonInner α.ribbonOuter :=
  (rfl)

variable {N R}

/-- The weight of a ribbon tableau is the content of its word. -/
private theorem weight_eq_sum_single (α : Composition n)
    (T : BoundedSkewSSYT N α.ribbonInner α.ribbonOuter) :
    T.weight = ∑ t, Finsupp.single ((α.ribbonTableauEquiv N T).val t) 1 := by
  ext a
  rw [BoundedSkewSSYT.weight_apply, α.content_apply_eq_card_ribbonTableauEquiv,
    sum_apply, Finset.card_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Finsupp.single_apply, Fin.val_inj]
  exact if_congr eq_comm rfl rfl

/-- **The word model of ribbon Schur polynomials**: `r_α` is the sum of the monomials
`x_(w 0) ⋯ x_(w (n-1))` over the words `w` whose descent composition is `α`. -/
theorem ribbonSchurPoly_eq_sum_prod_X (α : Composition n) :
    ribbonSchurPoly N R α =
      ∑ w : Fin n → Fin N with Composition.ofDescentSet n (descentSet w) = α, ∏ t, X (w t) := by
  rw [ribbonSchurPoly_def, skewSchurPoly_eq_sum,
    Finset.sum_subtype (p := fun w => Composition.ofDescentSet n (descentSet w) = α) _
      fun w => by simp]
  exact Fintype.sum_equiv (α.ribbonTableauEquiv N) _ _ fun T => by
    simp only [weight_eq_sum_single, monomial_sum_one, ← X_pow_eq_monomial, pow_one]

/-- Ribbon Schur polynomials are homogeneous of degree `n`. -/
theorem isHomogeneous_ribbonSchurPoly (α : Composition n) :
    (ribbonSchurPoly N R α).IsHomogeneous n := by
  rw [ribbonSchurPoly_def]
  simpa only [α.card_ribbonOuter_sub_card_ribbonInner] using
    (isHomogeneous_skewSchurPoly : (skewSchurPoly N R α.ribbonInner α.ribbonOuter).IsHomogeneous _)

/-- Changing coefficients commutes with ribbon Schur polynomials. -/
@[simp]
theorem map_ribbonSchurPoly {S : Type*} [CommSemiring S] (f : R →+* S) (α : Composition n) :
    MvPolynomial.map f (ribbonSchurPoly N R α) = ribbonSchurPoly N S α :=
  map_skewSchurPoly f

/-- The ribbon of the composition `(n)` is a single row, so its ribbon Schur polynomial is the
complete homogeneous symmetric polynomial: `r_(n) = h_n`. -/
@[simp]
theorem ribbonSchurPoly_single (h : 0 < n) :
    ribbonSchurPoly N R (Composition.single n h) = hsymm (Fin N) R n := by
  rw [ribbonSchurPoly_def, Composition.ribbonInner_single, skewSchurPoly_bot,
    diagramSchurPoly_eq_hsymm_of_colLen_le_one (Composition.colLen_ribbonOuter_single_le h),
    Composition.card_ribbonOuter_of_ribbonInner_eq_bot _ (Composition.ribbonInner_single h)]

/-- The ribbon of the composition `(1, …, 1)` is a single column, so its ribbon Schur polynomial
is the elementary symmetric polynomial: `r_(1, …, 1) = e_n`. -/
@[simp]
theorem ribbonSchurPoly_ones : ribbonSchurPoly N R (Composition.ones n) = esymm (Fin N) R n := by
  rw [ribbonSchurPoly_def, Composition.ribbonInner_ones, skewSchurPoly_bot,
    diagramSchurPoly_eq_esymm_of_rowLen_le_one Composition.rowLen_ribbonOuter_ones_le,
    Composition.card_ribbonOuter_of_ribbonInner_eq_bot _ Composition.ribbonInner_ones]

end CommSemiring

/-! ### The expansion in complete homogeneous products -/

section CommRing

variable {N : ℕ} {R : Type*} [CommRing R]

/-- **The expansion of ribbon Schur polynomials in complete homogeneous products**:
`r_α = ∑_β (-1)^(ℓ(α) - ℓ(β)) h_β`, the sum over the compositions `β` that `α` refines, that is,
whose boundaries are boundaries of `α`, with `h_β = h_(β₀) h_(β₁) ⋯`. -/
theorem ribbonSchurPoly_eq_sum_neg_one_pow_mul_prod_hsymm (α : Composition n) :
    ribbonSchurPoly N R α =
      ∑ β : Composition n with β.boundaries ⊆ α.boundaries,
        (-1) ^ (α.length - β.length) * ∏ i, hsymm (Fin N) R (β.blocksFun i) := by
  -- Expand each `h_β` over the words whose descent composition `β` refines, and swap the sums.
  simp_rw [prod_hsymm_eq_sum_prod_X, ← Composition.boundaries_ofDescentSet_descentSet_subset_iff,
    Finset.mul_sum]
  rw [Finset.sum_comm' (t' := univ) (s' := fun w : Fin n → Fin N =>
      univ.filter fun β : Composition n =>
        (Composition.ofDescentSet n (descentSet w)).boundaries ⊆ β.boundaries ∧
          β.boundaries ⊆ α.boundaries)
      fun β w => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h₁, h₂⟩ => ⟨⟨h₂, h₁⟩, trivial⟩, fun ⟨⟨h₁, h₂⟩, _⟩ => ⟨h₂, h₁⟩⟩]
  simp_rw [← Finset.sum_mul, Composition.sum_neg_one_pow_length_sub_length_right, boole_mul]
  rw [ribbonSchurPoly_eq_sum_prod_X, Finset.sum_filter]

end CommRing

end TauCeti
