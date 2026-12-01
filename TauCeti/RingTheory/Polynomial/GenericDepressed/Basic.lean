/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

import Mathlib.Algebra.Polynomial.Monic

/-!
# The generic depressed polynomial

The generic depressed polynomial of formal degree `m` is
`Xᵐ + a₂ Xᵐ⁻² + ⋯ + aₘ` over the polynomial ring `R[a₂, …, aₘ]`: the generic monic
polynomial of formal degree `m` with `nextCoeff = 0` (when `R` is nontrivial, it has `natDegree`
and degree `m`, and for `0 < m` this means the coefficient of `Xᵐ⁻¹` vanishes). The variable
`aⱼ` is `MvPolynomial.X (j - 2)`, indexed by `Fin (m - 1)`, and carries the natural weight `j`
(`TauCeti.depressedWeight`).

Over any commutative `R`-algebra `S`, every monic polynomial of `natDegree` `m` with
`nextCoeff = 0` is uniquely realized by an `R`-algebra homomorphism from
`MvPolynomial (Fin (m - 1)) R` to `S` acting coefficientwise on `TauCeti.genericDepressed R m`,
as characterized by `Polynomial.Monic.map_genericDepressed_eq_iff` (for ring homomorphisms) and
`TauCeti.map_algHom_genericDepressed_eq_iff` (uniquely among `R`-algebra homomorphisms).

## Main definitions

* `TauCeti.genericDepressed R m`: the generic depressed polynomial of formal degree `m` over
  `R[a₂, …, aₘ]`.
* `TauCeti.depressedWeight m`: the integer weights of the variables, `aⱼ` having weight `j`.

## Main results

* `TauCeti.genericDepressed_def`, `TauCeti.coeff_genericDepressed`,
  `TauCeti.coeff_genericDepressed_sub_two_sub`, `TauCeti.coeff_genericDepressed_self`,
  `TauCeti.monic_genericDepressed`, `TauCeti.natDegree_genericDepressed`,
  `TauCeti.degree_genericDepressed`, `TauCeti.nextCoeff_genericDepressed`: defining equation,
  coefficients, and structural properties (monic with `nextCoeff = 0`, hence vanishing `Xᵐ⁻¹`
  coefficient for `0 < m`, and `natDegree` / degree `m` when `R` is nontrivial).
* `TauCeti.isWeightedHomogeneous_coeff_genericDepressed`: the `Xⁱ` coefficient of
  `genericDepressed R m` is weighted homogeneous of weight `m - i` for weights `j ↦ j + 2`.
* `TauCeti.map_genericDepressed`, `TauCeti.map_aeval_genericDepressed`,
  `TauCeti.map_aeval_ite_genericDepressed`: base change, evaluation at an arbitrary tuple
  `a : Fin (m - 1) → S`, and single-variable binomial specialization.
* `Polynomial.Monic.map_genericDepressed_eq_iff`,
  `Polynomial.Monic.map_aeval_genericDepressed`, `TauCeti.map_algHom_genericDepressed_eq_iff`:
  every monic polynomial of `natDegree` `m` with `nextCoeff = 0` is a specialization of the generic
  one.
* `TauCeti.genericDepressed_zero`, `TauCeti.genericDepressed_one`,
  `TauCeti.genericDepressed_two`, `TauCeti.genericDepressed_three`,
  `TauCeti.genericDepressed_four`: explicit formulas for `genericDepressed` in formal degrees `0`
  through `4`.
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
`aₘ₋ₖ = MvPolynomial.X (m - 2 - k)` in degree `k + 2 ≤ m`, and `0` otherwise. -/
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

/-- Specializing `TauCeti.genericDepressed R m` by sending `j₀` to `a` and all other variables
to `0` gives the binomial-like polynomial `X ^ m + C a * X ^ (m - 2 - j₀)`. -/
theorem map_aeval_ite_genericDepressed {S : Type*} [CommSemiring S] [Algebra R S]
    (j₀ : Fin (m - 1)) (a : S) :
    (genericDepressed R m).map
        (MvPolynomial.aeval (R := R) fun j : Fin (m - 1) ↦ if j = j₀ then a else 0).toRingHom =
      X ^ m + C a * X ^ (m - 2 - (j₀ : ℕ)) := by
  rw [map_aeval_genericDepressed,
    Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hj]) (by simp)]
  simp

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

end TauCeti
