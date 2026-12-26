/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Coeff
public import TauCeti.RingTheory.FilteredAlgebra.AssociatedGraded.Basic
public import TauCeti.RingTheory.Prismatic.GoodFiltration

import Mathlib.Algebra.Polynomial.Degree.Support

/-!
# Divided Frobenius on the associated graded ring

For a decreasing multiplicative filtration `F` with `φ(Fⁿ) ⊆ (dⁿ)` and `d` regular, the
homogeneous maps `φ/dⁿ` modulo `d` assemble into a ring homomorphism from `gr F` to
`(B/(d))[X]`. This homomorphism is injective precisely when `F` is Nygaard. Its range is
characterized by a separate lifting condition on each polynomial coefficient.

This gives a multiplicative form of the recognition argument in Bhatt and Scholze,
*Prisms and prismatic cohomology*, §12.3. The variable records the degree, so that
symbols in different degrees remain distinct after reduction.
-/

public noncomputable section

namespace TauCeti.Prismatic.Nygaard

open Ideal Polynomial

variable {B : Type*} [CommRing B] (φ : B →+* B) {d : B} (hd : IsRegular d)
  (F : AlgFiltration B) (hF : ∀ n, F.ideal n ≤ fil φ (span {d}) n)

local notation "γ" => grDividedFrobeniusOfLE φ hd F.ideal hF

private def symbolTerm (n : ℕ) : F.GradedPiece n →+ (B ⧸ span {d})[X] :=
  (monomial n).toAddMonoidHom.comp (γ n).toAddMonoidHom

private theorem symbolTerm_mk {n : ℕ} (x : F.ideal n) :
    symbolTerm φ hd F hF n (x : F.GradedPiece n) =
      monomial n (Ideal.Quotient.mk _ (dividedFrobenius φ hd n ⟨x, hF n x.property⟩)) := by
  change monomial n (γ n (Submodule.Quotient.mk x)) = _
  rw [grDividedFrobeniusOfLE_mk]
  rfl

private theorem symbolTerm_one :
    symbolTerm φ hd F hF 0 GradedMonoid.GOne.one = 1 := by
  rw [AlgFiltration.gOne_def, AlgFiltration.gradedZeroMk_apply, symbolTerm_mk,
    dividedFrobenius_zero_apply, Subtype.coe_mk, map_one, monomial_zero_left, map_one, map_one]

private theorem symbolTerm_mul {i j : ℕ} (x : F.GradedPiece i) (y : F.GradedPiece j) :
    symbolTerm φ hd F hF (i + j) (GradedMonoid.GMul.mul x y) =
      symbolTerm φ hd F hF i x * symbolTerm φ hd F hF j y := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [AlgFiltration.gMul_def, AlgFiltration.gradedMul_mk_mk, symbolTerm_mk,
    symbolTerm_mk, symbolTerm_mk, monomial_mul_monomial, ← map_mul,
    ← dividedFrobenius_mul]

/-- The graded ring map sending the class of `x ∈ Fⁿ` to `(φ(x)/dⁿ mod d) Xⁿ`. -/
def gradedSymbol : F.AssociatedGraded →+* (B ⧸ span {d})[X] :=
  DirectSum.toSemiring (symbolTerm φ hd F hF) (symbolTerm_one φ hd F hF)
    (symbolTerm_mul φ hd F hF)

/-- The symbol on a homogeneous class records its degree and divided Frobenius. -/
@[simp]
theorem gradedSymbol_of (n : ℕ) (x : F.GradedPiece n) :
    gradedSymbol φ hd F hF (DirectSum.of F.GradedPiece n x) = monomial n (γ n x) := by
  rw [gradedSymbol, DirectSum.toSemiring_of]
  rfl

/-- The coefficient formula, including for nonhomogeneous elements of the graded ring. -/
@[simp]
theorem coeff_gradedSymbol (x : F.AssociatedGraded) (n : ℕ) :
    (gradedSymbol φ hd F hF x).coeff n = γ n (x n) := by
  induction x using DirectSum.induction_on with
  | zero =>
    rw [map_zero, coeff_zero]
    exact (map_zero (γ n)).symm
  | of i x =>
    rw [gradedSymbol_of, coeff_monomial]
    by_cases h : n = i
    · subst n
      rw [Finsupp.single_eq_same, DirectSum.of_eq_same]
    · rw [Finsupp.single_eq_of_ne h, DirectSum.of_eq_of_ne _ _ _ h]
      exact (map_zero (γ n)).symm
  | add x y hx hy =>
    rw [map_add, coeff_add, hx, hy, DFinsupp.add_apply]
    exact (map_add (γ n) (x n) (y n)).symm

/-- The symbol detects the entire Nygaard filtration by injectivity of a single ring map. -/
theorem gradedSymbol_injective_iff :
    Function.Injective (gradedSymbol φ hd F hF) ↔ F.ideal = fil φ (span {d}) := by
  rw [eq_fil_iff_grDividedFrobeniusOfLE_injective φ hd F.ideal hF F.ideal_zero]
  constructor
  · intro h n x y hxy
    apply DirectSum.of_injective (β := F.GradedPiece) n
    apply h
    exact (gradedSymbol_of φ hd F hF n x).trans ((congrArg (monomial n) hxy).trans
      (gradedSymbol_of φ hd F hF n y).symm)
  intro h x y hxy
  apply DirectSum.ext
  intro n
  apply h n
  rw [← coeff_gradedSymbol, ← coeff_gradedSymbol, hxy]

/-- A polynomial is in the image exactly when each coefficient comes from the
corresponding graded piece. No compatibility choices are needed across degrees. -/
theorem mem_range_gradedSymbol_iff (P : (B ⧸ span {d})[X]) :
    P ∈ (gradedSymbol φ hd F hF).range ↔ ∀ n, P.coeff n ∈ Set.range (γ n) := by
  constructor
  · rintro ⟨x, rfl⟩ n
    exact ⟨x n, (coeff_gradedSymbol φ hd F hF x n).symm⟩
  intro h
  rw [P.as_sum_support]
  refine sum_mem fun n _ ↦ ?_
  obtain ⟨x, hx⟩ := h n
  exact ⟨DirectSum.of F.GradedPiece n x,
    (gradedSymbol_of φ hd F hF n x).trans (congrArg (monomial n) hx)⟩

end TauCeti.Prismatic.Nygaard
