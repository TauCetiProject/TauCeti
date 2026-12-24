/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.BraidPolynomial

/-!
# Quiver parameters for quiver Hecke algebras

A directed adjacency relation specifies at most one arrow in each direction between distinct
vertices. It determines a symmetric Cartan datum with all symmetrizers equal to one. The
quadratic polynomial for distinct colours is the product of a factor v - u for an arrow
from the first colour to the second and a factor u - v for an arrow in the opposite direction.
In particular, opposite arrows give the negative square of the difference.

These homogeneous parameters, and the associated braid polynomials, give the KLR relations
for the oriented residue quivers used in the Brundan–Kleshchev isomorphism. No finiteness
condition is needed on the set of colours.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.4.
* J. Brundan and A. Kleshchev, *Blocks of cyclotomic Hecke algebras and Khovanov–Lauda
  algebras*, Main Theorem.
-/

public section

namespace TauCeti.KLR

open _root_.MvPolynomial

variable {I : Type*} [DecidableEq I] (arrow : I → I → Prop) [DecidableRel arrow]

/-- The Cartan datum of a directed adjacency relation. For distinct vertices the entry is
minus the total number of arrows between them, and the symmetrizer is one. -/
def quiverDatum : SymmetrizableDatum I where
  cartan := Matrix.of fun i j => if i = j then 2 else
    -((if arrow i j then 1 else 0) + (if arrow j i then 1 else 0))
  isGeneralizedCartan := by
    refine ⟨fun i => by simp, fun i j h => ?_, fun i j => ?_⟩
    · by_cases hij : arrow i j <;> by_cases hji : arrow j i <;> simp [h, hij, hji]
    · simp [eq_comm (a := i) (b := j), add_comm]
  symmetrizer := fun _ => 1
  symmetrizer_pos := fun _ => Nat.one_pos
  symmetrizes := fun i j => by simp [eq_comm (a := i) (b := j), add_comm]

/-- An off-diagonal Cartan entry counts arrows in both directions with a minus sign. -/
@[simp]
theorem quiverDatum_cartan_of_ne {i j : I} (h : i ≠ j) :
    (quiverDatum arrow).cartan i j =
      -((if arrow i j then 1 else 0) + (if arrow j i then 1 else 0)) := by
  simp [quiverDatum, h]

@[simp]
theorem quiverDatum_symmetrizer (i : I) : (quiverDatum arrow).symmetrizer i = 1 := (rfl)

/-- The leading exponent for distinct colours counts both arrows. -/
theorem edgeDegree_quiverDatum {i j : I} (h : i ≠ j) :
    edgeDegree (quiverDatum arrow) i j =
      (if arrow i j then 1 else 0) + (if arrow j i then 1 else 0) := by
  rw [edgeDegree_def, quiverDatum_cartan_of_ne arrow h, neg_neg]
  split <;> split <;> rfl

variable (k : Type*) [CommRing k]

/-- Rouquier's parameters for a directed adjacency relation. The leading unit is negative
in the direction of an arrow. The mixed coefficient for opposite arrows is two. -/
def quiverParameters : Parameters (quiverDatum arrow) k where
  t i j _ := if arrow i j then -1 else 1
  t_symm i j h hz := by
    rw [quiverDatum_cartan_of_ne arrow h] at hz
    by_cases hij : arrow i j <;> by_cases hji : arrow j i <;> simp_all
  s i j _ p q := if (arrow i j ∧ arrow j i) ∧ (p : ℕ) = 1 ∧ (q : ℕ) = 1 then 2 else 0
  s_symm _ _ _ _ _ := by simp [and_comm]

/-- The leading unit is the sign determined by the forward arrow. -/
@[simp]
theorem quiverParameters_t {i j : I} (h : i ≠ j) :
    (quiverParameters arrow k).t i j h = if arrow i j then -1 else 1 := (rfl)

/-- A lower coefficient is two at bidegree (1,1) for opposite arrows and zero otherwise. -/
@[simp]
theorem quiverParameters_s {i j : I} (h : i ≠ j)
    (p : Fin (edgeDegree (quiverDatum arrow) i j)) (q : Fin (edgeDegree (quiverDatum arrow) j i)) :
    (quiverParameters arrow k).s i j h p q =
      if (arrow i j ∧ arrow j i) ∧ (p : ℕ) = 1 ∧ (q : ℕ) = 1 then 2 else 0 := (rfl)

/-- The quiver parameters are homogeneous for the constant symmetrizer one. -/
@[simp]
theorem isHomogeneous_quiverParameters : (quiverParameters arrow k).IsHomogeneous := by
  rw [Parameters.isHomogeneous_iff]
  intro i j h p q hw
  rw [quiverParameters_s]
  split
  next ha =>
    obtain ⟨⟨hij, hji⟩, hp, hq⟩ := ha
    exact (hw (by simp [hp, hq, edgeDegree_quiverDatum arrow h, hij, hji])).elim
  next => rfl

/-- The quiver parameters induce the standard grading of the presented algebra. -/
instance : Fact (quiverParameters arrow k).IsHomogeneous :=
  ⟨isHomogeneous_quiverParameters arrow k⟩

/-- With no arrows in either direction, the quadratic polynomial is one. -/
theorem Q_quiverParameters_of_not_arrow {i j : I} (h : i ≠ j)
    (hij : ¬ arrow i j) (hji : ¬ arrow j i) :
    (quiverParameters arrow k).Q i j = 1 := by
  rw [Parameters.Q_of_cartan_eq_zero _ h]
  · simp [hij]
  · simp [quiverDatum_cartan_of_ne arrow h, hij, hji]

/-- A single forward arrow gives the quadratic polynomial v - u. -/
@[simp]
theorem Q_quiverParameters_of_arrow {i j : I} (h : i ≠ j)
    (hij : arrow i j) (hji : ¬ arrow j i) :
    (quiverParameters arrow k).Q i j = X 1 - X 0 := by
  rw [Parameters.Q_of_cartan_ne_zero _ h]
  · simp [quiverParameters_s, edgeDegree_quiverDatum arrow h,
      edgeDegree_quiverDatum arrow h.symm, hij, hji, sub_eq_add_neg, add_comm]
  · simp [quiverDatum_cartan_of_ne arrow h, hij, hji]

/-- A single backward arrow gives the quadratic polynomial u - v. -/
@[simp]
theorem Q_quiverParameters_of_reverse_arrow {i j : I} (h : i ≠ j)
    (hij : ¬ arrow i j) (hji : arrow j i) :
    (quiverParameters arrow k).Q i j = X 0 - X 1 := by
  rw [← Parameters.rename_swap_Q, Q_quiverParameters_of_arrow arrow k h.symm hji hij]
  simp

/-- Opposite arrows give the negative square of the difference of the dot variables. -/
@[simp]
theorem Q_quiverParameters_of_arrows {i j : I} (h : i ≠ j)
    (hij : arrow i j) (hji : arrow j i) :
    (quiverParameters arrow k).Q i j = -(X 0 - X 1) ^ 2 := by
  rw [Parameters.Q_of_cartan_ne_zero _ h]
  · have hsum (m n : ℕ) (hm : m = 2) (hn : n = 2) :
        (∑ p : Fin m, ∑ q : Fin n,
          C (if (p : ℕ) = 1 ∧ (q : ℕ) = 1 then (2 : k) else 0) * X (0 : Fin 2) ^ (p : ℕ) *
            X 1 ^ (q : ℕ)) = 2 * X 0 * X 1 := by
      subst m n
      simp [Fin.sum_univ_two, map_ofNat]
    have hi : edgeDegree (quiverDatum arrow) i j = 2 := by
      simp [edgeDegree_quiverDatum arrow h, hij, hji]
    have hj : edgeDegree (quiverDatum arrow) j i = 2 := by
      simp [edgeDegree_quiverDatum arrow h.symm, hij, hji]
    simp only [quiverParameters_t, hij, hji, ite_true, Units.val_neg, Units.val_one,
      map_neg, map_one, neg_one_mul, quiverParameters_s, true_and]
    rw [hsum _ _ hi hj, hi, hj]
    ring
  · simp [quiverDatum_cartan_of_ne arrow h, hij, hji]

/-- For distinct vertices, the quadratic polynomial is the product of the factors
contributed by the two possible arrows. -/
theorem Q_quiverParameters_of_ne {i j : I} (h : i ≠ j) :
    (quiverParameters arrow k).Q i j =
      (if arrow i j then X 1 - X 0 else 1) * (if arrow j i then X 0 - X 1 else 1) := by
  by_cases hij : arrow i j <;> by_cases hji : arrow j i <;> simp [h, hij, hji]
  ring

/-- The braid defect for distinct colours in variables u, u', v. With a single arrow it
is the leading sign, and with opposite arrows it is twice the middle dot minus the outer dots. -/
@[simp]
theorem braidPolynomial_quiverParameters_of_ne {i j : I} (h : i ≠ j) :
    (quiverParameters arrow k).braidPolynomial i j =
      if arrow i j then
        if arrow j i then 2 * X 2 - X 0 - X 1 else -1
      else if arrow j i then 1 else 0 := by
  rw [Parameters.braidPolynomial_eq_iff, Q_quiverParameters_of_ne arrow k h]
  by_cases hij : arrow i j <;> by_cases hji : arrow j i <;>
    simp [hij, hji, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Extending coefficients preserves the quiver parameters. -/
@[simp]
theorem map_quiverParameters {k' : Type*} [CommRing k'] (f : k →+* k') :
    (quiverParameters arrow k).map f = quiverParameters arrow k' := by
  apply Parameters.ext
  · funext i j h
    apply Units.ext
    by_cases hij : arrow i j <;> simp [hij]
  · funext i j h p q
    simp only [Parameters.map_s, quiverParameters_s]
    split_ifs
    · exact map_ofNat f 2
    · exact map_zero f

end TauCeti.KLR
