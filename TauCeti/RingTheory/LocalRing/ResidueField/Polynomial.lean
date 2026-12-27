/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Tower

/-!
# Polynomials over local rings and their residue fields

Over a local ring `R`, any finite family of polynomials in `R[X]` with nonzero reductions modulo
the maximal ideal whose total degree is strictly less than the cardinality of the residue field
simultaneously evaluates to units at some element of `R`. In particular, this holds for every
finite family when the residue field is infinite.

For a local ring `R` over a commutative ring `A`, a root of a polynomial over `A` whose residue is
a simple root passes to any factor of the polynomial that vanishes at the residue.

## Main results

* `Polynomial.exists_forall_isUnit_eval_of_sum_map_residue_natDegree_lt`: simultaneous unit
  evaluation when the sum of the degrees of the reductions is strictly less than
  `ENat.card (ResidueField R)`.
* `Polynomial.exists_forall_isUnit_eval`: the infinite-residue-field corollary.
* `TauCeti.aeval_eq_zero_of_dvd_of_aeval_residue_eq_zero`: for `g` dividing a polynomial `p`,
  a root of `p` whose residue is a root of `g`, and at which the derivative of `p` does not vanish
  in the residue field, is a root of `g`.
-/

public section

namespace Polynomial

/-- Over a local ring `R`, finitely many polynomials with nonzero reductions modulo the maximal
ideal whose total degree is strictly less than `ENat.card (ResidueField R)` simultaneously
evaluate to units at some ring element. -/
theorem exists_forall_isUnit_eval_of_sum_map_residue_natDegree_lt {R ι : Type*}
    [CommRing R] [IsLocalRing R]
    (s : Finset ι) (f : ι → R[X])
    (hf : ∀ j ∈ s, (f j).map (IsLocalRing.residue R) ≠ 0)
    (hcard : ((∑ j ∈ s, ((f j).map (IsLocalRing.residue R)).natDegree : ℕ) : ENat) <
      ENat.card (IsLocalRing.ResidueField R)) :
    ∃ u : R, ∀ j ∈ s, IsUnit ((f j).eval u) := by
  let P : (IsLocalRing.ResidueField R)[X] := ∏ j ∈ s, (f j).map (IsLocalRing.residue R)
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr hf
  have hdeg : (P.natDegree : Cardinal) < Cardinal.mk (IsLocalRing.ResidueField R) :=
    Cardinal.natCast_lt_toENat.mp ((Nat.cast_le.mpr (natDegree_prod_le s _)).trans_lt hcard)
  obtain ⟨y, hy⟩ := exists_eval_ne_zero_of_natDegree_lt_card P hP hdeg
  obtain ⟨u, rfl⟩ := IsLocalRing.residue_surjective y
  rw [eval_prod, Finset.prod_ne_zero_iff] at hy
  exact ⟨u, fun j hj ↦ by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, ← eval_map_apply]
    exact hy j hj⟩

/-- Over a local ring with infinite residue field, finitely many polynomials with nonzero
reduction modulo the maximal ideal simultaneously evaluate to units at some ring element. -/
theorem exists_forall_isUnit_eval {R ι : Type*} [CommRing R] [IsLocalRing R]
    [Infinite (IsLocalRing.ResidueField R)] (s : Finset ι) (f : ι → R[X])
    (hf : ∀ j ∈ s, (f j).map (IsLocalRing.residue R) ≠ 0) :
    ∃ u : R, ∀ j ∈ s, IsUnit ((f j).eval u) :=
  exists_forall_isUnit_eval_of_sum_map_residue_natDegree_lt s f hf
    (by rw [ENat.card_eq_top_of_infinite]; exact ENat.natCast_lt_top _)

end Polynomial

namespace TauCeti

open IsLocalRing Polynomial

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- Let `R` be a local ring over `A`, let `p` be a polynomial over `A`, and let `g` divide `p`.
A root `ξ` of `p` in `R` whose residue is a root of `g`, and at whose residue the derivative of `p`
does not vanish, is itself a root of `g`. -/
theorem aeval_eq_zero_of_dvd_of_aeval_residue_eq_zero {A : Type*} [CommRing A] [Algebra A R]
    {p g : A[X]} (hgp : g ∣ p) {ξ : R} (hder : aeval (residue R ξ) (derivative p) ≠ 0)
    (hξ : aeval ξ p = 0) (hres : aeval (residue R ξ) g = 0) : aeval ξ g = 0 := by
  obtain ⟨h, rfl⟩ := hgp
  have hhξ : IsUnit (aeval ξ h) := by
    rw [← residue_ne_zero_iff_isUnit]
    intro H
    have hhξ₀ : aeval (residue R ξ) h = 0 := by
      rwa [← ResidueField.algebraMap_eq, aeval_algebraMap_apply]
    -- Both `g` and `h` would vanish at the residue, which would make it a multiple root of `g h`.
    exact hder (by simp [derivative_mul, hres, hhξ₀])
  rwa [map_mul, hhξ.mul_left_eq_zero] at hξ

end TauCeti
