/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Symmetrizable
public import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Parameters for quiver Hecke algebras

For a symmetrizable Cartan datum, `TauCeti.KLR.Parameters` records Rouquier-style units and
bounded lower coefficients over an arbitrary commutative ring, without imposing homogeneity.
Its polynomial `Q i j` vanishes on the diagonal and satisfies `Q i j (u,v) = Q j i (v,u)`.
For disconnected colours it is the single constant unit, rather than the sum of two copies
of that unit.

The coefficients are indexed only where they occur in the polynomial, so the parameter
structure carries no unused diagonal or out-of-range data. The lower coefficients are ungraded:
no condition involving the symmetrizer is imposed. `Parameters.map` changes the
coefficient ring, and `Parameters.ofUnits` gives the family with no lower terms.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2–3.3.3.
* J. Brundan, *On the definition of Kac–Moody 2-category*, §1.
-/

public section

namespace TauCeti.KLR

open MvPolynomial

variable {I k k' k'' : Type*} [CommRing k] [CommRing k'] [CommRing k'']

/-- The leading exponent in the first variable for a pair of distinct colours. -/
def edgeDegree (A : SymmetrizableDatum I) (i j : I) : ℕ :=
  (-A.cartan i j).toNat

theorem edgeDegree_def (A : SymmetrizableDatum I) (i j : I) :
    edgeDegree A i j = (-A.cartan i j).toNat := (rfl)

/-- For distinct colours the leading exponent is the negative Cartan entry. -/
theorem natCast_edgeDegree (A : SymmetrizableDatum I) {i j : I} (h : i ≠ j) :
    (edgeDegree A i j : ℤ) = -A.cartan i j := by
  rw [edgeDegree_def]
  exact Int.toNat_of_nonneg (neg_nonneg.mpr (A.offDiag_nonpos i j h))

@[simp]
theorem edgeDegree_eq_zero_iff (A : SymmetrizableDatum I) {i j : I} (h : i ≠ j) :
    edgeDegree A i j = 0 ↔ A.cartan i j = 0 := by
  have := natCast_edgeDegree A h
  omega

/-- For a simply laced datum, the leading exponent of two connected colours is one. -/
theorem edgeDegree_eq_one (A : SymmetrizableDatum I) (hA : A.cartan.IsSimplyLaced) {i j : I}
    (h : i ≠ j) (hz : A.cartan i j ≠ 0) : edgeDegree A i j = 1 := by
  have := natCast_edgeDegree A h
  rcases hA h with hz' | hz'
  · exact absurd hz' hz
  · omega

/-- A Cartan entry `-1` has leading exponent `1`. -/
theorem edgeDegree_eq_one_of_cartan_eq_neg_one (A : SymmetrizableDatum I) {i j : I}
    (h : A.cartan i j = -1) : edgeDegree A i j = 1 := by
  rw [edgeDegree_def, h]
  rfl

/-- The two leading monomials have equal symmetrizer weight. -/
theorem symmetrizer_mul_edgeDegree (A : SymmetrizableDatum I) (i j : I) :
    A.symmetrizer i * edgeDegree A i j = A.symmetrizer j * edgeDegree A j i := by
  by_cases h : i = j
  · subst j; rfl
  have hs := A.symmetrizes i j
  have hi := natCast_edgeDegree A h
  have hj := natCast_edgeDegree A (Ne.symm h)
  have he : (A.symmetrizer i : ℤ) * (edgeDegree A i j : ℤ) =
      A.symmetrizer j * (edgeDegree A j i : ℤ) := by
    simpa only [hi, hj, mul_neg] using congrArg Neg.neg hs
  exact_mod_cast he

/-- Twice the missing symmetrizer weight of an oriented coefficient position. Subtraction
is truncated for positions above the filtered weight bound. -/
def coefficientDegree (A : SymmetrizableDatum I) (i j : I) (p q : ℕ) : ℕ :=
  2 * (A.symmetrizer i * edgeDegree A i j -
    (A.symmetrizer i * p + A.symmetrizer j * q))

/-- The defining formula for the missing degree. -/
theorem coefficientDegree_def (A : SymmetrizableDatum I) (i j : I) (p q : ℕ) :
    coefficientDegree A i j p q =
      2 * (A.symmetrizer i * edgeDegree A i j -
        (A.symmetrizer i * p + A.symmetrizer j * q)) := (rfl)

/-- The missing degree with exponents written before their symmetrizer weights, as in the
dot degrees of the quadratic relation. -/
theorem coefficientDegree_eq_mul_sub (A : SymmetrizableDatum I) (i j : I) (p q : ℕ) :
    coefficientDegree A i j p q =
      2 * (A.symmetrizer i * edgeDegree A i j -
        (p * A.symmetrizer i + q * A.symmetrizer j)) := by
  rw [coefficientDegree_def, mul_comm p, mul_comm q]

/-- The missing degree is also the difference of the doubled weights, the form produced by
weighted homogenization. -/
theorem coefficientDegree_eq_sub (A : SymmetrizableDatum I) (i j : I) (p q : ℕ) :
    coefficientDegree A i j p q =
      2 * (A.symmetrizer i * edgeDegree A i j) -
        (p * (2 * A.symmetrizer i) + q * (2 * A.symmetrizer j)) := by
  rw [coefficientDegree_eq_mul_sub, Nat.mul_sub_left_distrib]
  congr 1
  ring

/-- The missing degree is unchanged by exchanging the colours together with the exponents. -/
theorem coefficientDegree_symm (A : SymmetrizableDatum I) (i j : I) (p q : ℕ) :
    coefficientDegree A j i q p = coefficientDegree A i j p q := by
  rw [coefficientDegree_def, coefficientDegree_def, symmetrizer_mul_edgeDegree A j i, add_comm]

/-- The missing degree vanishes exactly when the monomial reaches or exceeds the leading
weight, including positions above the filtered bound. -/
theorem coefficientDegree_eq_zero_iff (A : SymmetrizableDatum I) (i j : I) (p q : ℕ) :
    coefficientDegree A i j p q = 0 ↔
      A.symmetrizer i * edgeDegree A i j ≤ A.symmetrizer i * p + A.symmetrizer j * q := by
  rw [coefficientDegree_def]
  omega

/-- The leading monomial has the full doubled leading weight, so it misses no degree. -/
@[simp]
theorem coefficientDegree_edgeDegree_zero (A : SymmetrizableDatum I) (i j : I) :
    coefficientDegree A i j (edgeDegree A i j) 0 = 0 := by
  simp [coefficientDegree_eq_zero_iff]

/-- Ungraded Rouquier-style parameters for a fixed Cartan datum: off-diagonal units and bounded
lower coefficients, symmetric under simultaneous exchange of colours and exponents.
No homogeneity condition is imposed on the lower coefficients. -/
@[ext]
structure Parameters (A : SymmetrizableDatum I) (k : Type*) [CommRing k] where
  /-- The leading unit, indexed only by distinct colours. -/
  t : ∀ i j : I, i ≠ j → kˣ
  /-- Disconnected colours share their leading unit. -/
  t_symm : ∀ i j (h : i ≠ j), A.cartan i j = 0 → t i j h = t j i (Ne.symm h)
  /-- The coefficients strictly below both leading exponents. -/
  s : ∀ i j : I, i ≠ j → Fin (edgeDegree A i j) → Fin (edgeDegree A j i) → k
  /-- Exchange of colours transposes the lower coefficients. -/
  s_symm : ∀ i j (h : i ≠ j) p q, s i j h p q = s j i (Ne.symm h) q p

namespace Parameters

variable {A : SymmetrizableDatum I} (P : Parameters A k)

/-- The polynomial controlling the square of a crossing of colours `i,j`.
The variables `0,1` are respectively `u,v`; the polynomial need not be homogeneous. -/
noncomputable def Q (i j : I) : MvPolynomial (Fin 2) k := by
  classical
  exact if h : i = j then 0 else
    if A.cartan i j = 0 then C (P.t i j h : k) else
      C (P.t i j h : k) * X 0 ^ edgeDegree A i j +
        (∑ p : Fin (edgeDegree A i j), ∑ q : Fin (edgeDegree A j i),
          C (P.s i j h p q) * X 0 ^ (p : ℕ) * X 1 ^ (q : ℕ)) +
        C (P.t j i (Ne.symm h) : k) * X 1 ^ edgeDegree A j i

@[simp]
theorem Q_self (i : I) : P.Q i i = 0 := by simp [Q]

/-- On disconnected colours the parameter polynomial is a constant unit. -/
@[simp]
theorem Q_of_cartan_eq_zero {i j : I} (h : i ≠ j) (hzero : A.cartan i j = 0) :
    P.Q i j = C (P.t i j h : k) := by simp [Q, h, hzero]

/-- The formula for a pair of connected, distinct colours. -/
theorem Q_of_cartan_ne_zero {i j : I} (h : i ≠ j) (hne : A.cartan i j ≠ 0) :
    P.Q i j = C (P.t i j h : k) * X 0 ^ edgeDegree A i j +
      (∑ p : Fin (edgeDegree A i j), ∑ q : Fin (edgeDegree A j i),
        C (P.s i j h p q) * X 0 ^ (p : ℕ) * X 1 ^ (q : ℕ)) +
      C (P.t j i (Ne.symm h) : k) * X 1 ^ edgeDegree A j i := by
  simp [Q, h, hne]

/-- Exchanging the colours exchanges the two variables. -/
@[simp]
theorem rename_swap_Q (i j : I) : rename (Equiv.swap (0 : Fin 2) 1) (P.Q i j) = P.Q j i := by
  classical
  by_cases h : i = j
  · subst j
    simp
  by_cases hz : A.cartan i j = 0
  · simp [Q_of_cartan_eq_zero P h hz,
      Q_of_cartan_eq_zero P (Ne.symm h) ((A.zero_comm i j).mp hz), P.t_symm i j h hz]
  have hz' : A.cartan j i ≠ 0 := fun hj => hz ((A.zero_comm i j).mpr hj)
  rw [Q_of_cartan_ne_zero P h hz, Q_of_cartan_ne_zero P (Ne.symm h) hz']
  simp only [map_add, map_mul, map_pow, rename_C, rename_X, map_sum,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hs : (∑ p : Fin (edgeDegree A i j), ∑ q : Fin (edgeDegree A j i),
      C (P.s i j h p q) * X 1 ^ (p : ℕ) * X 0 ^ (q : ℕ) :
        MvPolynomial (Fin 2) k) =
      ∑ q : Fin (edgeDegree A j i), ∑ p : Fin (edgeDegree A i j),
        C (P.s j i (Ne.symm h) q p) * X 0 ^ (q : ℕ) * X 1 ^ (p : ℕ) := by
    rw [Finset.sum_comm]
    congr 1
    funext q
    congr 1
    funext p
    rw [P.s_symm i j h p q]
    ring
  rw [hs]
  ring

/-- The leading coefficient in the first variable is the prescribed unit, even over a
ring with zero divisors. -/
@[simp]
theorem coeff_Q_leading {i j : I} (h : i ≠ j) :
    (P.Q i j).coeff (Finsupp.single 0 (edgeDegree A i j)) = (P.t i j h : k) := by
  classical
  by_cases hz : A.cartan i j = 0
  · simp [Q_of_cartan_eq_zero P h hz, (edgeDegree_eq_zero_iff A h).mpr hz]
  have hm : 0 < edgeDegree A i j :=
    Nat.pos_of_ne_zero (fun he => hz ((edgeDegree_eq_zero_iff A h).mp he))
  have hleft (p : Fin (edgeDegree A i j)) (q : Fin (edgeDegree A j i)) :
      Finsupp.single (0 : Fin 2) (edgeDegree A i j) ≠
        Finsupp.single 0 (p : ℕ) + Finsupp.single 1 (q : ℕ) := by
    intro he
    have he0 := congrArg (fun m : Fin 2 →₀ ℕ => m 0) he
    simp at he0
    exact (Nat.ne_of_lt p.isLt) he0.symm
  have hright : Finsupp.single (0 : Fin 2) (edgeDegree A i j) ≠
      Finsupp.single 1 (edgeDegree A j i) := by
    intro he
    have he0 := congrArg (fun m : Fin 2 →₀ ℕ => m 0) he
    simp at he0
    omega
  rw [Q_of_cartan_ne_zero P h hz]
  simp [C_mul_X_pow_eq_monomial, ← monomial_add_single, coeff_monomial,
    Ne.symm (hleft _ _), Ne.symm hright]

/-- Extracting a lower coefficient recovers the recorded parameter without interference
from the two leading terms. -/
@[simp]
theorem coeff_Q_lower {i j : I} (h : i ≠ j)
    (p : Fin (edgeDegree A i j)) (q : Fin (edgeDegree A j i)) :
    (P.Q i j).coeff (Finsupp.single 0 (p : ℕ) + Finsupp.single 1 (q : ℕ)) =
      P.s i j h p q := by
  classical
  have hz : A.cartan i j ≠ 0 := by
    intro hz
    have := (edgeDegree_eq_zero_iff A h).mpr hz
    have := p.isLt
    omega
  rw [Q_of_cartan_ne_zero P h hz]
  have hp : (p : ℕ) ≠ edgeDegree A i j := Nat.ne_of_lt p.isLt
  have hq : (q : ℕ) ≠ edgeDegree A j i := Nat.ne_of_lt q.isLt
  simp [C_mul_X_pow_eq_monomial, ← monomial_add_single, coeff_monomial,
    Finsupp.ext_iff, Fin.forall_fin_two, ← Fin.ext_iff, ite_and, hp.symm, hq.symm]

/-- A parameter polynomial for distinct colours cannot vanish over a nonzero ring. -/
theorem Q_ne_zero [Nontrivial k] {i j : I} (h : i ≠ j) : P.Q i j ≠ 0 := by
  intro hQ
  have hc := P.coeff_Q_leading h
  simp [hQ] at hc
  exact (Units.ne_zero (P.t i j h)) hc.symm

/-- Change the coefficient ring of a parameter family. -/
def map (f : k →+* k') : Parameters A k' where
  t i j h := Units.map f.toMonoidHom (P.t i j h)
  t_symm i j h hz := congrArg (Units.map f.toMonoidHom) (P.t_symm i j h hz)
  s i j h p q := f (P.s i j h p q)
  s_symm i j h p q := congrArg f (P.s_symm i j h p q)

@[simp]
theorem map_t (f : k →+* k') (i j : I) (h : i ≠ j) :
    (P.map f).t i j h = Units.map f.toMonoidHom (P.t i j h) := (rfl)

@[simp]
theorem map_s (f : k →+* k') (i j : I) (h : i ≠ j) (p q) :
    (P.map f).s i j h p q = f (P.s i j h p q) := (rfl)

@[simp]
theorem map_id : P.map (RingHom.id k) = P := by ext <;> rfl

@[simp]
theorem map_map (f : k →+* k') (g : k' →+* k'') :
    (P.map f).map g = P.map (g.comp f) := by ext <;> rfl

/-- The parameter polynomials commute with change of coefficient ring. -/
@[simp]
theorem Q_map (f : k →+* k') (i j : I) : (P.map f).Q i j = MvPolynomial.map f (P.Q i j) := by
  classical
  unfold Q
  split_ifs <;> simp

/-- Parameters with prescribed leading units and all lower coefficients zero. -/
def ofUnits (t : ∀ i j : I, i ≠ j → kˣ)
    (ht : ∀ i j (h : i ≠ j), A.cartan i j = 0 → t i j h = t j i (Ne.symm h)) : Parameters A k where
  t := t
  t_symm := ht
  s _ _ _ _ _ := 0
  s_symm _ _ _ _ _ := rfl

@[simp]
theorem ofUnits_t (t : ∀ i j : I, i ≠ j → kˣ) (ht) (i j : I) (h : i ≠ j) :
    (ofUnits t ht : Parameters A k).t i j h = t i j h := (rfl)

@[simp]
theorem ofUnits_s (t : ∀ i j : I, i ≠ j → kˣ) (ht) (i j : I) (h : i ≠ j) (p q) :
    (ofUnits t ht : Parameters A k).s i j h p q = 0 := (rfl)

/-- The connected parameter polynomial when there are no lower coefficients. -/
theorem Q_ofUnits (t : ∀ i j : I, i ≠ j → kˣ) (ht) {i j : I}
    (h : i ≠ j) (hne : A.cartan i j ≠ 0) :
    (ofUnits t ht : Parameters A k).Q i j =
      C (t i j h : k) * X 0 ^ edgeDegree A i j +
      C (t j i (Ne.symm h) : k) * X 1 ^ edgeDegree A j i := by
  simp [Q_of_cartan_ne_zero _ h hne]

end Parameters

end TauCeti.KLR
