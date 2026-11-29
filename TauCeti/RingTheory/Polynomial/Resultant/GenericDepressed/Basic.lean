/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Resultant.WeightedHomogeneous
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# The generic depressed polynomial and its discriminant

The generic depressed polynomial of formal degree `m` is
`Xᵐ + a₂ Xᵐ⁻² + ⋯ + aₘ` over the polynomial ring `R[a₂, …, aₘ]`: the generic monic
polynomial of formal degree `m` with `nextCoeff = 0` (when `R` is nontrivial, it has `natDegree`
and degree `m`, and for `0 < m` this means the coefficient of `Xᵐ⁻¹` vanishes). The variable
`aⱼ` is `MvPolynomial.X (j - 2)`, indexed by `Fin (m - 1)`, and carries the weight `j`. These
weights come from the action `x ↦ t x` of the multiplicative group on the roots, under which `aⱼ`
is multiplied by `tʲ`.

The discriminant of the generic depressed polynomial is weighted homogeneous of weight
`m (m - 1)` (and `(m * (m - 1)) • u` in any additive commutative monoid), over every commutative
ring. In low formal degrees it is `1` for `m ≤ 1`, `-4 a₂` for `m = 2`, `-4 a₂³ - 27 a₃²` for
`m = 3`, and explicitly given for `m = 4`. Over any commutative ring `R` with `3 ≤ m`, every
constant divisor of `depressedDiscr R m` is a unit
(`TauCeti.isUnit_of_C_dvd_depressedDiscr_of_three_le`).

Primality results live in `TauCeti.RingTheory.Polynomial.Resultant.GenericDepressed.Prime`: over
a domain in which `2` is nonzero and `m ≥ 2` is invertible (`TauCeti.depressedDiscr_prime`,
characterized more generally by `TauCeti.prime_depressedDiscr_iff_of_isUnit`), and for `3 ≤ m` over
any integral domain with `(2 : R) ≠ 0` and `(m : R) ≠ 0`
(`TauCeti.prime_depressedDiscr_of_three_le`), the discriminant is prime.

## Main definitions

* `TauCeti.genericDepressed R m`: the generic depressed polynomial of formal degree `m` over
  `R[a₂, …, aₘ]`.
* `TauCeti.depressedWeight m`: the integer weights of the variables, `aⱼ` having weight `j`.
* `TauCeti.depressedDiscr R m`: the discriminant of `genericDepressed R m`.

## Main results

* `TauCeti.genericDepressed_def`, `TauCeti.coeff_genericDepressed_self`,
  `TauCeti.monic_genericDepressed`, `TauCeti.natDegree_genericDepressed`,
  `TauCeti.degree_genericDepressed`, `TauCeti.nextCoeff_genericDepressed`: defining equation and
  structural properties (monic with `nextCoeff = 0`, hence vanishing `Xᵐ⁻¹` coefficient for
  `0 < m`, and `natDegree` / degree `m` when `R` is nontrivial).
* `TauCeti.map_aeval_genericDepressed`: evaluating the coefficients of `genericDepressed R m` at an
  arbitrary tuple `a : Fin (m - 1) → S`.
* `Polynomial.Monic.map_genericDepressed_eq_iff`,
  `Polynomial.Monic.map_aeval_genericDepressed`, `TauCeti.map_algHom_genericDepressed_eq_iff`:
  every monic polynomial of `natDegree` `m` with `nextCoeff = 0` is a specialization of the generic
  one.
* `TauCeti.genericDepressed_zero`, `TauCeti.genericDepressed_one`,
  `TauCeti.genericDepressed_two`, `TauCeti.genericDepressed_three`,
  `TauCeti.genericDepressed_four`: explicit formulas for `genericDepressed` in formal degrees `0`
  through `4`.
* `TauCeti.discr_genericDepressed`, `TauCeti.aeval_depressedDiscr`,
  `Polynomial.Monic.discr_eq_aeval_depressedDiscr`: defining identity and specialization formulas
  for `depressedDiscr R m`.
* `TauCeti.depressedDiscr_mem`, `TauCeti.depressedDiscr_mem_smul`: the discriminant is weighted
  homogeneous of weight `m (m - 1)` (and `(m * (m - 1)) • u` for any additive commutative
  monoid element `u`).
* `TauCeti.depressedDiscr_three_mem_four_six`: for `m = 3` and the doubled weights `4, 6` of the
  short Weierstrass equation, the discriminant `-4 a³ - 27 b²` has weight `12`.
* `TauCeti.map_depressedDiscr`: the discriminant commutes with changing the coefficients.
* `TauCeti.isUnit_of_C_dvd_depressedDiscr_of_three_le`: over any commutative ring `R` with `3 ≤ m`,
  every constant divisor of `depressedDiscr R m` is a unit.
* `TauCeti.depressedDiscr_zero`, `TauCeti.depressedDiscr_one`, `TauCeti.depressedDiscr_two`,
  `TauCeti.depressedDiscr_three`, `TauCeti.depressedDiscr_four`: explicit discriminants in formal
  degrees `0` through `4`.
* `TauCeti.depressedDiscr_two_of_two_eq_zero`, `TauCeti.depressedDiscr_three_of_three_eq_zero`:
  reductions when `2 = 0` or `3 = 0`.
-/

public section

open Polynomial

namespace TauCeti

section Semiring

variable (R : Type*) [CommSemiring R] (m : ℕ)

/-- The generic depressed polynomial `Xᵐ + a₂ Xᵐ⁻² + ⋯ + aₘ` of formal degree `m`, over the
polynomial ring in the variables `aⱼ = MvPolynomial.X (j - 2)`, `j = 2, …, m`. -/
noncomputable def genericDepressed : (MvPolynomial (Fin (m - 1)) R)[X] :=
  X ^ m + ∑ j : Fin (m - 1), C (MvPolynomial.X j) * X ^ (m - 2 - j)

/-- Unfolding `TauCeti.genericDepressed` outside this module. -/
theorem genericDepressed_def :
    genericDepressed R m =
      X ^ m + ∑ j : Fin (m - 1), C (MvPolynomial.X j) * X ^ (m - 2 - j) :=
  (rfl)

/-- The weights of the variables of `genericDepressed R m`: the variable `j` is `aⱼ₊₂`, of weight
`j + 2`. -/
def depressedWeight : Fin (m - 1) → ℤ := fun j ↦ j + 2

@[simp]
theorem depressedWeight_apply (j : Fin (m - 1)) : depressedWeight m j = j + 2 := (rfl)

variable {R m}

/-- The coefficients of the generic depressed polynomial: `1` in degree `m`, the variable
`aₘ₋ₖ = MvPolynomial.X (m - 2 - k)` in degree `k ≤ m - 2`, and `0` otherwise. -/
theorem coeff_genericDepressed (k : ℕ) :
    (genericDepressed R m).coeff k =
      if k = m then 1 else if h : k + 2 ≤ m then MvPolynomial.X ⟨m - 2 - k, by omega⟩ else 0 := by
  simp only [genericDepressed, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow]
  split_ifs with hm hk
  · rw [Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by have := j.isLt; omega), add_zero]
  · rw [zero_add, Finset.sum_eq_single ⟨m - 2 - k, by omega⟩
      (fun j _ hj ↦ ite_eq_right fun h ↦ hj (Fin.ext (by simp only; omega))) (by simp)]
    exact ite_eq_left (by simp only; omega)
  · exact (zero_add _).trans
      (Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by have := j.isLt; omega))

/-- The variable `aⱼ₊₂` is the coefficient of `Xᵐ⁻²⁻ʲ` in the generic depressed polynomial. -/
@[simp]
theorem coeff_genericDepressed_sub_two_sub (j : Fin (m - 1)) :
    (genericDepressed R m).coeff (m - 2 - j) = MvPolynomial.X j := by
  have hj := j.isLt
  rw [coeff_genericDepressed, ite_eq_right (by omega), dite_eq_left (by omega)]
  congr 1
  ext
  simp only
  omega

/-- The coefficient of `X ^ m` in `TauCeti.genericDepressed R m` is `1`. -/
@[simp]
theorem coeff_genericDepressed_self (R : Type*) [CommSemiring R] (m : ℕ) :
    (genericDepressed R m).coeff m = 1 := by
  rw [coeff_genericDepressed, ite_eq_left rfl]

/-- The coefficients of the generic depressed polynomial are weighted homogeneous: the coefficient
of `Xⁱ` has weight `m - i` for the natural weights `j ↦ j + 2` of `depressedWeight`. -/
theorem isWeightedHomogeneous_coeff_genericDepressed (i : ℕ) :
    ((genericDepressed R m).coeff i).IsWeightedHomogeneous (fun j : Fin (m - 1) ↦ (j : ℕ) + 2)
      (m - i) := by
  rw [coeff_genericDepressed]
  split_ifs with hm hi
  · rw [hm, Nat.sub_self]
    exact MvPolynomial.isWeightedHomogeneous_one R _
  · convert MvPolynomial.isWeightedHomogeneous_X R _ _ using 1
    simp only
    omega
  · exact MvPolynomial.isWeightedHomogeneous_zero R _ _

/-- The lower terms of the generic depressed polynomial have degree less than `m`. -/
private theorem degree_sum_lt :
    (∑ j : Fin (m - 1), C (MvPolynomial.X j : MvPolynomial (Fin (m - 1)) R) *
      X ^ (m - 2 - j)).degree < (m : WithBot ℕ) := by
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe m)).2 fun j _ ↦ ?_)
  have hj := j.isLt
  refine (degree_C_mul_X_pow_le _ _).trans_lt ?_
  rw [Nat.cast_withBot]
  exact WithBot.coe_lt_coe.2 (by omega)

/-- The generic depressed polynomial is monic. -/
@[simp]
theorem monic_genericDepressed : (genericDepressed R m).Monic := by
  nontriviality R
  exact (monic_X_pow m).add_of_left (by rw [degree_X_pow]; exact degree_sum_lt)

/-- Over a nontrivial commutative semiring, the generic depressed polynomial has `natDegree` equal
to `m`. -/
@[simp]
theorem natDegree_genericDepressed [Nontrivial R] : (genericDepressed R m).natDegree = m := by
  rw [genericDepressed, natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact
    degree_sum_lt), natDegree_X_pow]

/-- Over a nontrivial commutative semiring, the generic depressed polynomial has degree `m`. -/
@[simp]
theorem degree_genericDepressed [Nontrivial R] : (genericDepressed R m).degree = m := by
  rw [degree_eq_natDegree monic_genericDepressed.ne_zero, natDegree_genericDepressed]

/-- The generic depressed polynomial is depressed: its subleading coefficient vanishes. -/
@[simp]
theorem nextCoeff_genericDepressed : (genericDepressed R m).nextCoeff = 0 := by
  nontriviality R
  rw [nextCoeff, natDegree_genericDepressed]
  split_ifs with hm
  · rfl
  rw [coeff_genericDepressed, ite_eq_right (by omega), dite_eq_right (by omega)]

/-- Changing the coefficients of the generic depressed polynomial along `φ : R →+* S` gives the
generic depressed polynomial over `S`. -/
@[simp]
theorem map_genericDepressed {S : Type*} [CommSemiring S] (φ : R →+* S) :
    (genericDepressed R m).map (MvPolynomial.map φ) = genericDepressed S m := by
  simp [genericDepressed, Polynomial.map_sum]

/-- Specializing `TauCeti.genericDepressed R m` at an arbitrary coefficient tuple
`a : Fin (m - 1) → S` over an `R`-algebra `S` gives `X ^ m + ∑ j, C (a j) * X ^ (m - 2 - j)`. -/
theorem map_aeval_genericDepressed {S : Type*} [CommSemiring S] [Algebra R S]
    (a : Fin (m - 1) → S) :
    (genericDepressed R m).map (MvPolynomial.aeval (R := R) a).toRingHom =
      X ^ m + ∑ j : Fin (m - 1), C (a j) * X ^ (m - 2 - j) := by
  simp [genericDepressed, Polynomial.map_sum]

/-- For `m = 0`, `TauCeti.genericDepressed R 0` is the constant polynomial `1`. -/
@[simp]
theorem genericDepressed_zero (R : Type*) [CommSemiring R] :
    genericDepressed R 0 = 1 := by
  ext k : 2
  rw [coeff_genericDepressed, Polynomial.coeff_one]
  split_ifs
  · simp
  · omega
  · simp

/-- For `m = 1`, `TauCeti.genericDepressed R 1` is `X`. -/
@[simp]
theorem genericDepressed_one (R : Type*) [CommSemiring R] :
    genericDepressed R 1 = Polynomial.X := by
  ext k : 2
  rw [coeff_genericDepressed, Polynomial.coeff_X]
  split_ifs <;> first | omega | rfl

/-- For `m = 2`, `TauCeti.genericDepressed R 2` is `X ^ 2 + C (X 0)`. -/
theorem genericDepressed_two (R : Type*) [CommSemiring R] :
    genericDepressed R 2 = Polynomial.X ^ 2 + Polynomial.C (MvPolynomial.X 0) := by
  ext k : 2
  rw [coeff_genericDepressed]
  rcases k with _ | _ | _ | k <;> simp [Fin.eq_zero]

/-- For `m = 3`, `TauCeti.genericDepressed R 3` is `X ^ 3 + C (X 0) * X + C (X 1)`. -/
theorem genericDepressed_three (R : Type*) [CommSemiring R] :
    genericDepressed R 3 =
      Polynomial.X ^ 3 + Polynomial.C (MvPolynomial.X 0) * Polynomial.X +
        Polynomial.C (MvPolynomial.X 1) := by
  ext k : 2
  rw [coeff_genericDepressed]
  rcases k with _ | _ | _ | _ | k <;> simp [Polynomial.coeff_X]

/-- For `m = 4`, `TauCeti.genericDepressed R 4` is
`X ^ 4 + C (X 0) * X ^ 2 + C (X 1) * X + C (X 2)`. -/
theorem genericDepressed_four (R : Type*) [CommSemiring R] :
    genericDepressed R 4 =
      Polynomial.X ^ 4 + Polynomial.C (MvPolynomial.X 0) * Polynomial.X ^ 2 +
        Polynomial.C (MvPolynomial.X 1) * Polynomial.X +
        Polynomial.C (MvPolynomial.X 2) := by
  ext k : 2
  rw [coeff_genericDepressed]
  rcases k with _ | _ | _ | _ | _ | k <;> simp [Polynomial.coeff_X]

end Semiring

end TauCeti

namespace Polynomial.Monic

/-- **Characteristic specialization property of `TauCeti.genericDepressed`.** For any monic
depressed polynomial `f : S[X]` of `natDegree` `m`, a ring homomorphism
`φ : MvPolynomial (Fin (m - 1)) R →+* S` realizes `f` from `TauCeti.genericDepressed R m` if and
only if it sends each variable `X i` to the coefficient `f.coeff (m - 2 - i)`. -/
theorem map_genericDepressed_eq_iff {R S : Type*} [CommSemiring R] [CommSemiring S]
    {f : S[X]} {m : ℕ} (hf : f.Monic) (hdeg : f.natDegree = m) (hnext : f.nextCoeff = 0)
    (φ : MvPolynomial (Fin (m - 1)) R →+* S) :
    (TauCeti.genericDepressed R m).map φ = f ↔
      ∀ i : Fin (m - 1), φ (MvPolynomial.X i) = f.coeff (m - 2 - (i : ℕ)) := by
  constructor
  · intro h i
    have hc := congrArg (fun p : S[X] ↦ p.coeff (m - 2 - (i : ℕ))) h
    simpa [Polynomial.coeff_map, TauCeti.coeff_genericDepressed_sub_two_sub] using hc
  · intro hφ
    ext k : 2
    rw [Polynomial.coeff_map, TauCeti.coeff_genericDepressed]
    split_ifs with hkm hk
    · rw [hkm, map_one, ← hdeg]
      exact hf.leadingCoeff.symm
    · have hk_eq : m - 2 - (m - 2 - k) = k := by omega
      simpa [hk_eq] using hφ ⟨m - 2 - k, by omega⟩
    · simp only [map_zero]
      rcases eq_or_ne k (m - 1) with rfl | hkne
      · have hm1 : 1 ≤ m := by omega
        have hpos : 0 < f.natDegree := by omega
        have hsub : m - 1 = f.natDegree - 1 := by omega
        rw [hsub, ← nextCoeff_of_natDegree_pos hpos, hnext]
      · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- **Universal property of the generic depressed polynomial.** A monic polynomial `p` of
`natDegree` `m` with `p.nextCoeff = 0` over an `R`-algebra `S` is the specialization of
`TauCeti.genericDepressed R m` at `aⱼ₊₂ = p.coeff (m - 2 - j)`. -/
theorem map_aeval_genericDepressed {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {p : S[X]} {m : ℕ} (hp : p.Monic) (hdeg : p.natDegree = m) (hnext : p.nextCoeff = 0) :
    (TauCeti.genericDepressed R m).map
        (MvPolynomial.aeval (R := R) fun j : Fin (m - 1) ↦ p.coeff (m - 2 - j)).toRingHom =
      p :=
  (hp.map_genericDepressed_eq_iff hdeg hnext _).mpr fun j ↦ by simp

end Polynomial.Monic

namespace TauCeti

/-- **Unique `R`-algebra specialization of `TauCeti.genericDepressed`.** For any monic depressed
polynomial `f : S[X]` of `natDegree` `m` over an `R`-algebra `S`, an `R`-algebra homomorphism
`φ : MvPolynomial (Fin (m - 1)) R →ₐ[R] S` maps `genericDepressed R m` to `f` if and only if
`φ = MvPolynomial.aeval fun i : Fin (m - 1) ↦ f.coeff (m - 2 - i)`. -/
theorem map_algHom_genericDepressed_eq_iff (R : Type*) [CommSemiring R] {S : Type*}
    [CommSemiring S] [Algebra R S] {f : S[X]} {m : ℕ} (hf : f.Monic) (hdeg : f.natDegree = m)
    (hnext : f.nextCoeff = 0) (φ : MvPolynomial (Fin (m - 1)) R →ₐ[R] S) :
    (genericDepressed R m).map φ.toRingHom = f ↔
      φ = MvPolynomial.aeval (R := R) fun i : Fin (m - 1) ↦ f.coeff (m - 2 - (i : ℕ)) := by
  rw [hf.map_genericDepressed_eq_iff hdeg hnext]
  exact ⟨fun h ↦ MvPolynomial.algHom_ext fun i ↦ by simpa using h i,
    fun h i ↦ by simp [h]⟩

section Ring

variable (R : Type*) [CommRing R] (m : ℕ)

/-- The discriminant of the generic depressed polynomial `Xᵐ + a₂ Xᵐ⁻² + ⋯ + aₘ`, a polynomial in
`a₂, …, aₘ`. -/
noncomputable def depressedDiscr : MvPolynomial (Fin (m - 1)) R :=
  (genericDepressed R m).discr

variable {R m}

/-- `depressedDiscr R m` is the discriminant of the generic depressed polynomial. -/
theorem discr_genericDepressed : (genericDepressed R m).discr = depressedDiscr R m := (rfl)

/-- Evaluating `TauCeti.depressedDiscr R m` at `a : Fin (m - 1) → S` computes the discriminant of
the specialized depressed polynomial `(genericDepressed R m).map (aeval a)`. -/
theorem aeval_depressedDiscr {S : Type*} [CommRing S] [Algebra R S] (a : Fin (m - 1) → S) :
    MvPolynomial.aeval a (depressedDiscr R m) =
      ((genericDepressed R m).map (MvPolynomial.aeval (R := R) a).toRingHom).discr := by
  have h := (monic_genericDepressed (R := R) (m := m)).discr_map
    (MvPolynomial.aeval (R := R) a).toRingHom
  rw [discr_genericDepressed] at h
  simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using h.symm

end Ring

end TauCeti

namespace Polynomial.Monic

/-- The discriminant of a monic polynomial `p` of `natDegree` `m` satisfying `p.nextCoeff = 0`
(which for positive `m` means `p.coeff (m - 1) = 0`, and for `m = 0` holds for `p = 1`) over an
`R`-algebra `S` is `TauCeti.depressedDiscr R m` evaluated at `aⱼ₊₂ = p.coeff (m - 2 - j)`. -/
theorem discr_eq_aeval_depressedDiscr {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {p : S[X]} {m : ℕ} (hp : p.Monic) (hdeg : p.natDegree = m) (hnext : p.nextCoeff = 0) :
    p.discr =
      MvPolynomial.aeval (R := R) (fun j : Fin (m - 1) ↦ p.coeff (m - 2 - j))
        (TauCeti.depressedDiscr R m) := by
  rw [TauCeti.aeval_depressedDiscr, hp.map_aeval_genericDepressed hdeg hnext]

end Polynomial.Monic

namespace TauCeti

section Ring

variable {R : Type*} [CommRing R] {m : ℕ}

/-- Changing the coefficients of the generic depressed discriminant along `φ : R →+* S` gives the
generic depressed discriminant over `S`. -/
@[simp]
theorem map_depressedDiscr {S : Type*} [CommRing S] (φ : R →+* S) :
    MvPolynomial.map φ (depressedDiscr R m) = depressedDiscr S m := by
  rw [← discr_genericDepressed, ← monic_genericDepressed.discr_map, map_genericDepressed,
    discr_genericDepressed]

/-- A constant divisor of `depressedDiscr R m` divides the discriminant of any monic depressed
polynomial of `natDegree` `m`. -/
private theorem dvd_discr_of_C_dvd_depressedDiscr {R : Type*} [CommRing R] {m : ℕ} {r : R}
    (hr : MvPolynomial.C r ∣ depressedDiscr R m) {f : R[X]} (hf_mon : f.Monic)
    (hf_deg : f.natDegree = m) (hf_next : f.nextCoeff = 0) : r ∣ f.discr := by
  have hmap := _root_.map_dvd (MvPolynomial.aeval (R := R) fun i : Fin (m - 1) ↦
    f.coeff (m - 2 - (i : ℕ))) hr
  simpa [← hf_mon.discr_eq_aeval_depressedDiscr hf_deg hf_next] using hmap

/-- Specializing `depressedDiscr R m` (`2 ≤ m`) to the depressed binomial `X ^ m - 1` shows that
any constant divisor `r` of `depressedDiscr R m` divides `m ^ m`. -/
private theorem dvd_pow_of_C_dvd_depressedDiscr_of_two_le {R : Type*} [CommRing R] [Nontrivial R]
    {m : ℕ} (hm : 2 ≤ m) {r : R} (hr : MvPolynomial.C r ∣ depressedDiscr R m) :
    r ∣ (m : R) ^ m := by
  let f : R[X] := Polynomial.X ^ m - Polynomial.C 1
  have hf_mon : f.Monic := monic_X_pow_sub_C 1 (by omega)
  have hf_deg : f.natDegree = m := natDegree_X_pow_sub_C (1 : R)
  have hf_next : f.nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by omega), hf_deg]
    simp [f, Polynomial.coeff_one, show m - 1 ≠ m by omega, show m - 1 ≠ 0 by omega]
  have hdvd : r ∣ f.discr := dvd_discr_of_C_dvd_depressedDiscr hr hf_mon hf_deg hf_next
  dsimp only [f] at hdvd
  rw [discr_X_pow_sub_C] at hdvd
  exact (isUnit_neg_one.pow _).dvd_mul_left.mp ((isUnit_neg_one.pow _).dvd_mul_right.mp hdvd)

/-- Specializing `depressedDiscr R m` (`3 ≤ m`) to the depressed polynomial
`X * (X ^ (m - 1) - 1) = X ^ m - X` shows that any constant divisor `r` of `depressedDiscr R m`
divides `(m - 1) ^ (m - 1)`. -/
private theorem dvd_sub_one_pow_of_C_dvd_depressedDiscr_of_three_le {R : Type*} [CommRing R]
    [Nontrivial R] {m : ℕ} (hm : 3 ≤ m) {r : R} (hr : MvPolynomial.C r ∣ depressedDiscr R m) :
    r ∣ ((m - 1 : ℕ) : R) ^ (m - 1) := by
  let g : R[X] := Polynomial.X ^ (m - 1) - Polynomial.C 1
  let f : R[X] := Polynomial.X * g
  have hg_mon : g.Monic := monic_X_pow_sub_C 1 (by omega)
  have hg_deg : g.natDegree = m - 1 := natDegree_X_pow_sub_C (1 : R)
  have hf_mon : f.Monic := monic_X.mul hg_mon
  have hf_deg : f.natDegree = m := by
    rw [monic_X.natDegree_mul hg_mon, natDegree_X, hg_deg]
    omega
  have hm_add : m - 1 + 1 = m := by omega
  have hf_eq : f = Polynomial.X ^ m - Polynomial.X := by
    dsimp only [f, g]
    rw [mul_sub, ← pow_succ', Polynomial.C_1, mul_one, hm_add]
  have hf_next : f.nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by omega), hf_deg, hf_eq]
    simp [Polynomial.coeff_X, show m - 1 ≠ m by omega, show 1 ≠ m - 1 by omega]
  have hdvd : r ∣ f.discr := dvd_discr_of_C_dvd_depressedDiscr hr hf_mon hf_deg hf_next
  rw [hf_eq, discr_X_pow_sub_X (by omega)] at hdvd
  exact (isUnit_neg_one.pow _).dvd_mul_left.mp hdvd

/-- For `3 ≤ m` over any commutative ring `R`, every constant divisor of `depressedDiscr R m`
is a unit: if `MvPolynomial.C r ∣ depressedDiscr R m`, then `IsUnit r`. -/
theorem isUnit_of_C_dvd_depressedDiscr_of_three_le {R : Type*} [CommRing R] {m : ℕ}
    (hm : 3 ≤ m) {r : R} (hr : MvPolynomial.C r ∣ depressedDiscr R m) : IsUnit r := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim r 1 ▸ isUnit_one
  -- Specializing to `X ^ m - 1` and `X ^ m - X` produces coprime powers of `m` and `m - 1`.
  have hdvd_m := dvd_pow_of_C_dvd_depressedDiscr_of_two_le (by omega) hr
  have hdvd_m1 := dvd_sub_one_pow_of_C_dvd_depressedDiscr_of_three_le hm hr
  have hcop : IsCoprime ((m : R) ^ m) (((m - 1 : ℕ) : R) ^ (m - 1)) := by
    refine IsCoprime.pow ⟨1, -1, ?_⟩
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    ring
  exact hcop.isUnit_of_dvd' hdvd_m hdvd_m1

variable (R m)

/-- **The generic depressed discriminant is isobaric.** The discriminant of
`Xᵐ + a₂ Xᵐ⁻² + ⋯ + aₘ` is weighted homogeneous of weight `m (m - 1)`, for the weights
`aⱼ ↦ j`. -/
theorem depressedDiscr_mem :
    depressedDiscr R m ∈
      MvPolynomial.weightedHomogeneousSubmodule R (depressedWeight m) (m * (m - 1)) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Subsingleton.elim (depressedDiscr R m) 0]
    exact zero_mem _
  have h := isWeightedHomogeneous_discr (p := genericDepressed R m) fun i ↦ by
    rw [natDegree_genericDepressed]
    exact isWeightedHomogeneous_coeff_genericDepressed i
  rw [natDegree_genericDepressed] at h
  have hw : (Nat.castAddMonoidHom ℤ) ∘ (fun j : Fin (m - 1) ↦ (j : ℕ) + 2) = depressedWeight m := by
    ext j
    simp
  have hm : Nat.castAddMonoidHom ℤ (m * (m - 1)) = (m * (m - 1) : ℤ) := by
    rcases m with _ | m <;> simp
  rw [← discr_genericDepressed, MvPolynomial.mem_weightedHomogeneousSubmodule, ← hw, ← hm]
  exact h.comp_weight _

/-- **The generic depressed discriminant is isobaric (general monoid weights).** For any element
`u` of an additive commutative monoid `M`, the discriminant of `Xᵐ + a₂ Xᵐ⁻² + ⋯ + aₘ` is
weighted homogeneous of weight `(m * (m - 1)) • u` when `aⱼ` is given weight `j • u`. -/
theorem depressedDiscr_mem_smul {M : Type*} [AddCommMonoid M] (u : M) :
    depressedDiscr R m ∈
      MvPolynomial.weightedHomogeneousSubmodule R (fun j : Fin (m - 1) ↦ ((j : ℕ) + 2) • u)
        ((m * (m - 1)) • u) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Subsingleton.elim (depressedDiscr R m) 0]
    exact zero_mem _
  rw [← discr_genericDepressed, MvPolynomial.mem_weightedHomogeneousSubmodule]
  have h := isWeightedHomogeneous_discr_smul u (p := genericDepressed R m) fun i ↦ by
    rw [natDegree_genericDepressed]
    have hi := (isWeightedHomogeneous_coeff_genericDepressed (R := R) (m := m) i).comp_weight
      (multiplesHom M u)
    simpa [Function.comp_def, multiplesHom_apply] using hi
  rwa [natDegree_genericDepressed] at h

/-- The discriminant `-4 a³ - 27 b²` of `X³ + a X + b` is weighted homogeneous of weight `12` for
the weights `4, 6` of `a, b`, those of the short Weierstrass equation `y² = x³ + a x + b`. -/
theorem depressedDiscr_three_mem_four_six :
    depressedDiscr R 3 ∈
      MvPolynomial.weightedHomogeneousSubmodule R (![4, 6] : Fin 2 → ℤ) 12 := by
  -- Doubling the weights `2, 3` of `depressedWeight 3` doubles the weight `6` of the discriminant.
  have h := ((MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).mp
    (depressedDiscr_mem R 3)).comp_weight (AddMonoidHom.mulLeft (2 : ℤ))
  rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
  convert h using 1
  · ext j
    fin_cases j <;> simp
  · simp

/-- For `m = 0`, `TauCeti.depressedDiscr R 0` is `1`. -/
@[simp]
theorem depressedDiscr_zero (R : Type*) [CommRing R] :
    depressedDiscr R 0 = 1 := by
  rw [← discr_genericDepressed, genericDepressed_zero]
  simpa only [Polynomial.C_1] using Polynomial.discr_C (1 : MvPolynomial (Fin 0) R)

/-- For `m = 1`, `TauCeti.depressedDiscr R 1` is `1`. -/
@[simp]
theorem depressedDiscr_one (R : Type*) [CommRing R] :
    depressedDiscr R 1 = 1 := by
  rw [← discr_genericDepressed, genericDepressed_one, discr_X]

/-- For `m = 2`, the discriminant of `X² + a₂` is `-4 a₂`. -/
theorem depressedDiscr_two : depressedDiscr R 2 = -4 * MvPolynomial.X 0 := by
  nontriviality R
  rw [← discr_genericDepressed, discr_of_degree_eq_two (by rw [degree_genericDepressed,
    Nat.cast_ofNat])]
  simp [genericDepressed]

/-- For `m = 3`, the discriminant of `X³ + a₂ X + a₃` is `-4 a₂³ - 27 a₃²`. -/
theorem depressedDiscr_three :
    depressedDiscr R 3 = -4 * MvPolynomial.X 0 ^ 3 - 27 * MvPolynomial.X 1 ^ 2 := by
  nontriviality R
  rw [← discr_genericDepressed, discr_of_degree_eq_three (by rw [degree_genericDepressed,
    Nat.cast_ofNat])]
  simp [genericDepressed, Fin.sum_univ_two, coeff_X]

/-- For `m = 4`, the discriminant of `X ^ 4 + a₂ X ^ 2 + a₃ X + a₄`. -/
theorem depressedDiscr_four (R : Type*) [CommRing R] :
    depressedDiscr R 4 =
      256 * MvPolynomial.X 2 ^ 3 - 128 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 ^ 2 +
        144 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 -
        27 * MvPolynomial.X 1 ^ 4 + 16 * MvPolynomial.X 0 ^ 4 * MvPolynomial.X 2 -
        4 * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 := by
  rw [← discr_genericDepressed, genericDepressed_four, discr_depressedQuartic]

/-- When `(2 : R) = 0`, `depressedDiscr R 2` vanishes identically. -/
theorem depressedDiscr_two_of_two_eq_zero {R : Type*} [CommRing R] (h2 : (2 : R) = 0) :
    depressedDiscr R 2 = 0 := by
  rw [depressedDiscr_two]
  have h2' : (2 : MvPolynomial (Fin 1) R) = 0 := by
    rw [← map_ofNat MvPolynomial.C 2, h2, map_zero]
  linear_combination -2 * MvPolynomial.X 0 * h2'

/-- When `(3 : R) = 0`, `depressedDiscr R 3` collapses to `-X 0 ^ 3`. -/
theorem depressedDiscr_three_of_three_eq_zero {R : Type*} [CommRing R] (h3 : (3 : R) = 0) :
    depressedDiscr R 3 = -MvPolynomial.X 0 ^ 3 := by
  rw [depressedDiscr_three]
  have h3' : (3 : MvPolynomial (Fin 2) R) = 0 := by
    rw [← map_ofNat MvPolynomial.C 3, h3, map_zero]
  linear_combination (-MvPolynomial.X 0 ^ 3 - 9 * MvPolynomial.X 1 ^ 2) * h3'

end Ring

end TauCeti
