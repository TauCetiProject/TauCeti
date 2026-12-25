/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Scalars
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Affine dots in the quiver Hecke algebra

For scalars `a c` and slopes `b c` indexed by colours, the affine dot on strand `r`
restricts to `a c + b c • y r` on each sequence with colour `c` at `r`.
Affine dots commute with sequence idempotents, dots, and crossings on disjoint strands.
-/

public section

noncomputable section

open Polynomial
open scoped BigOperators

namespace TauCeti.KLR.QuiverHeckeAlgebra
open BraidGroup

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ}

private def affineDotFamily (r : Fin n) (a b : I → k) (i : Fin n → I) :
    MvPolynomial (Fin n) k :=
  MvPolynomial.C (a (i r)) + MvPolynomial.C (b (i r)) * MvPolynomial.X r

/-- The dot with affine coordinate `a c + b c • y` on the sequences of colour `c` at `r`.
The same expression also makes sense for nonunit slopes. -/
def affineDot (P : Parameters A k) (r : Fin n) (a b : I → k) : QuiverHeckeAlgebra P n :=
  polynomialFamilyMap P n (affineDotFamily r a b)

private theorem orderedProdEval_affineDotFamily (r : Fin n) (a b : I → k) (i : Fin n → I) :
    orderedProdEval (y (P := P)) (affineDotFamily r a b i) =
      algebraMap k _ (a (i r)) + b (i r) • y r := by
  simp only [affineDotFamily, map_add, orderedProdEval_y_mul, orderedProdEval_C,
    orderedProdEval_X, Algebra.smul_def]

/-- The affine dot is the sum of its affine expressions on the sequence idempotents. -/
theorem affineDot_eq_sum (r : Fin n) (a b : I → k) :
    affineDot P r a b =
      ∑ i : Fin n → I, (algebraMap k _ (a (i r)) + b (i r) • y r) * e i := by
  simp only [affineDot, polynomialFamilyMap_apply, orderedProdEval_affineDotFamily]

/-- The affine dot restricted to a sequence idempotent is the affine function of the ordinary dot
for that sequence's colour. -/
@[simp]
theorem affineDot_mul_e (r : Fin n) (a b : I → k) (i : Fin n → I) :
    affineDot P r a b * e i = (algebraMap k _ (a (i r)) + b (i r) • y r) * e i := by
  rw [affineDot, polynomialFamilyMap_mul_e, orderedProdEval_affineDotFamily]

/-- Affine dots commute with sequence idempotents. -/
theorem commute_affineDot_e (r : Fin n) (a b : I → k) (i : Fin n → I) :
    Commute (affineDot P r a b) (e i) :=
  commute_polynomialFamilyMap_e _ i

/-- Left multiplication by a sequence idempotent restricts the affine dot to that sequence. -/
@[simp]
theorem e_mul_affineDot (r : Fin n) (a b : I → k) (i : Fin n → I) :
    e i * affineDot P r a b = (algebraMap k _ (a (i r)) + b (i r) • y r) * e i := by
  rw [← (commute_affineDot_e r a b i).eq, affineDot_mul_e]

/-- Affine dots commute with ordinary dots on every strand. -/
theorem commute_affineDot_y (r s : Fin n) (a b : I → k) :
    Commute (affineDot P r a b) (y s) :=
  commute_polynomialFamilyMap_y _ s

/-- Affine dots for arbitrary strands and coefficient families commute. -/
theorem commute_affineDot_affineDot (r s : Fin n) (a b a' b' : I → k) :
    Commute (affineDot P r a b) (affineDot P s a' b') :=
  (Commute.all (affineDotFamily r a b) (affineDotFamily s a' b')).map (polynomialFamilyMap P n)

/-- A crossing commutes with the affine dot on a strand disjoint from the crossing. -/
theorem commute_psi_affineDot (s : Fin (n - 1)) (r : Fin n) (a b : I → k)
    (h₀ : r ≠ strand s) (h₁ : r ≠ strandSucc s) :
    Commute (psi s) (affineDot P r a b) := by
  have hs := Equiv.swap_apply_of_ne_of_ne h₀ h₁
  have hdem (i : Fin n → I) :
      demazure k (strand_ne_strandSucc s) (affineDotFamily r a b i) = 0 := by
    apply (demazure_eq_zero_iff _).mpr
    simp [affineDotFamily, hs]
  rw [commute_iff_eq, affineDot, psi_mul_polynomialFamilyMap]
  simp only [hdem, ite_self, ← Pi.zero_def, map_zero, sub_zero]
  congr 2
  funext i
  simp [affineDotFamily, hs]

/-- On each sequence idempotent, a polynomial in the affine dot evaluates at the affine
coordinate of that sequence's colour. This also holds after applying an algebra homomorphism. -/
@[simp]
theorem aeval_affineDot_mul_e {B : Type*} [Ring B] [Algebra k B]
    (f : QuiverHeckeAlgebra P n →ₐ[k] B) (r : Fin n) (a b : I → k) (i : Fin n → I)
    (p : k[X]) :
    aeval (f (affineDot P r a b)) p * f (e i) =
      aeval (algebraMap k B (a (i r)) + b (i r) • f (y r)) p * f (e i) := by
  simpa only [affineDot, orderedProdEval_affineDotFamily, map_add, AlgHom.commutes, map_smul] using
    aeval_polynomialFamilyMap_mul_e f (affineDotFamily r a b) i p

end TauCeti.KLR.QuiverHeckeAlgebra
