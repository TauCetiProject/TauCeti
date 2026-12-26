/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.CrossingDegree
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
  exact Int.toNat_of_nonneg (neg_nonneg.mpr (A.isGeneralizedCartan.offDiag_nonpos i j h))

/-- For a Cartan entry `1 - m`, the leading exponent is `m - 1`. -/
theorem edgeDegree_eq_sub_one_of_cartan_eq_one_sub (A : SymmetrizableDatum I) {i j : I} {m : ℕ}
    (h : A.cartan i j = 1 - m) : edgeDegree A i j = m - 1 := by
  have := natCast_edgeDegree A (A.ne_of_cartan_eq_one_sub h)
  omega

/-- For distinct colours, the crossing degree is the symmetrizer times the edge degree. -/
theorem crossingDegree_eq_symmetrizer_mul_edgeDegree (A : SymmetrizableDatum I) {i j : I}
    (h : i ≠ j) : A.crossingDegree i j = (A.symmetrizer i * edgeDegree A i j : ℕ) := by
  rw [A.crossingDegree_eq_neg_symmetrizer_mul_cartan, Nat.cast_mul, natCast_edgeDegree A h]
  ring

@[simp]
theorem edgeDegree_eq_zero_iff (A : SymmetrizableDatum I) {i j : I} (h : i ≠ j) :
    edgeDegree A i j = 0 ↔ A.cartan i j = 0 := by
  have := natCast_edgeDegree A h
  omega

/-- Distinct colours with a nonzero Cartan entry have positive edge degree. -/
theorem edgeDegree_pos (A : SymmetrizableDatum I) {i j : I} (h : i ≠ j)
    (hz : A.cartan i j ≠ 0) : 0 < edgeDegree A i j :=
  Nat.pos_of_ne_zero ((edgeDegree_eq_zero_iff A h).not.mpr hz)

/-- The quadratic degree of a connected pair of colours is the braid degree plus one dot
degree of the first colour. -/
theorem two_mul_symmetrizer_mul_edgeDegree (A : SymmetrizableDatum I) {i j : I}
    (he : 0 < edgeDegree A i j) :
    2 * (A.symmetrizer i * edgeDegree A i j) =
      2 * (A.symmetrizer i * (edgeDegree A i j - 1)) + 2 * A.symmetrizer i := by
  have : edgeDegree A i j - 1 + 1 = edgeDegree A i j := by omega
  calc
    _ = 2 * (A.symmetrizer i * (edgeDegree A i j - 1 + 1)) := by rw [this]
    _ = _ := by ring

/-- For a simply laced datum, the leading exponent of two connected colours is one. -/
theorem edgeDegree_eq_one (A : SymmetrizableDatum I) (hA : A.cartan.IsSimplyLaced) {i j : I}
    (h : i ≠ j) (hz : A.cartan i j ≠ 0) : edgeDegree A i j = 1 := by
  have := natCast_edgeDegree A h
  rcases hA h with hz' | hz'
  · exact absurd hz' hz
  · omega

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
      Q_of_cartan_eq_zero P (Ne.symm h) ((A.isGeneralizedCartan.zero_comm i j).mp hz),
      P.t_symm i j h hz]
  have hz' : A.cartan j i ≠ 0 := fun hj => hz ((A.isGeneralizedCartan.zero_comm i j).mpr hj)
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
  have hm : 0 < edgeDegree A i j := edgeDegree_pos A h hz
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
  simp [C_mul_X_pow_eq_monomial, ← monomial_add_single, coeff_monomial, hleft, hright]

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
    Finsupp.ext_iff, Fin.forall_fin_two, ← Fin.ext_iff, ite_and, hp, hq]

/-- A parameter polynomial for distinct colours cannot vanish over a nonzero ring. -/
theorem Q_ne_zero [Nontrivial k] {i j : I} (h : i ≠ j) : P.Q i j ≠ 0 := by
  intro hQ
  have hc := P.coeff_Q_leading h
  simp [hQ] at hc
  exact (Units.ne_zero (P.t i j h)) hc.symm

/-- A linear map on two-variable polynomials which sees only the exponent `m - 1` of the first
variable, among exponents at most `m - 1`, picks out the leading unit of `Q_ij` for
`a_ij = 1 - m`. -/
theorem map_Q_eq_smul {M : Type*} [AddCommGroup M] [Module k M]
    (Φ : MvPolynomial (Fin 2) k →ₗ[k] M) (z : ℕ → M)
    {i j : I} {m : ℕ} (ha : A.cartan i j = 1 - m)
    (hΦ : ∀ a b, a ≤ m - 1 → Φ (X 0 ^ a * X 1 ^ b) = if a = m - 1 then z b else 0) :
    Φ (P.Q i j) = (P.t i j (A.ne_of_cartan_eq_one_sub ha) : k) • z 0 := by
  have hij := A.ne_of_cartan_eq_one_sub ha
  have hm := A.pos_of_cartan_eq_one_sub ha
  have hdeg := edgeDegree_eq_sub_one_of_cartan_eq_one_sub A ha
  rcases Nat.eq_or_lt_of_le (show 1 ≤ m from hm) with rfl | hm₁
  · have h := hΦ 0 0 le_rfl
    rw [P.Q_of_cartan_eq_zero hij (by simpa using ha), ← mul_one (C _), ← smul_eq_C_mul, map_smul]
    simpa using congrArg ((P.t i j (A.ne_of_cartan_eq_one_sub ha) : k) • ·) h
  · have hX (a : ℕ) (ha : a ≤ m - 1) : Φ (X 0 ^ a) = if a = m - 1 then z 0 else 0 := by
      simpa using hΦ a 0 ha
    have hY (b : ℕ) : Φ (X 1 ^ b) = 0 := by
      simpa [show 0 ≠ m - 1 by omega] using hΦ 0 b (Nat.zero_le _)
    rw [P.Q_of_cartan_ne_zero hij (by omega)]
    simp only [← smul_eq_C_mul, smul_mul_assoc, map_add, map_sum, map_smul, hdeg, hX _ le_rfl, hY,
      ite_true, smul_zero, add_zero, add_eq_left]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    have := p.isLt
    rw [hΦ _ _ (by omega), ite_eq_right (by omega), smul_zero]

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

/-- Equality of parameter polynomials along a colour map persists under coefficient change. -/
theorem Q_comp_eq_of_map_eq {P : Parameters A k} {J : Type*} {B : SymmetrizableDatum J}
    {P' : Parameters A k'} {Q : Parameters B k} {Q' : Parameters B k'}
    (g : k →+* k') (hP : P.map g = P') (hQ : Q.map g = Q')
    (f : J → I) (h : ∀ i j, P.Q (f i) (f j) = Q.Q i j) (i j : J) :
    P'.Q (f i) (f j) = Q'.Q i j := by
  rw [← hP, ← hQ, Q_map, Q_map, h]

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
