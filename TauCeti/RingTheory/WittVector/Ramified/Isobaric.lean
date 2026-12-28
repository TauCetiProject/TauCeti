/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.WittVector.Ramified.StructurePolynomial

/-!
# Isobaricity of the ramified Witt polynomials

Give the Witt coordinate `X_j` the weight `q ^ j`. The ramified Witt polynomial
`W_n = ∑_{i ≤ n} π ^ i X_i ^ (q ^ (n - i))` is then weighted homogeneous (*isobaric*) of weight
`q ^ n`, and so are the polynomials describing the operations on ramified Witt vectors: if `Φ` is
weighted homogeneous of weight `d` for weights `c i`, its `n`-th structure polynomial is weighted
homogeneous of weight `d * q ^ n` when `X_{(i, j)}` has weight `c i * q ^ j`.

For `π = q = p` these are the statements of `TauCeti.RingTheory.WittVector.Isobaric`. There the
structure polynomials are obtained by inverting `p`; here `π` is only a nonzerodivisor, and
isobaricity is read off from the ghost equation by induction on `n`.

Isobaricity turns bounds on the coordinates of Witt vectors into bounds on the coordinates of their
sums, which is how the Gauss norms on ramified Witt vectors are shown to be nonarchimedean.

## Main results

* `TauCeti.isWeightedHomogeneous_ramifiedWittPolynomial`: `W_n` is isobaric of weight `q ^ n`.
* `TauCeti.isWeightedHomogeneous_ramifiedWittStructure`: the ramified Witt structure polynomials of
  a weighted homogeneous polynomial are weighted homogeneous.
-/

public section

namespace TauCeti

open IsLocalRing MvPolynomial

variable {O : Type*} [CommRing O] {π : O} {ι : Type*}

/-- The ramified Witt polynomial `W_n = ∑_{i ≤ n} π ^ i X_i ^ (q ^ (n - i))` is isobaric of weight
`q ^ n` when `X_j` has weight `q ^ j`. -/
theorem isWeightedHomogeneous_ramifiedWittPolynomial (π : O) (q n : ℕ) :
    (ramifiedWittPolynomial π q n).IsWeightedHomogeneous (q ^ ·) (q ^ n) := by
  rw [ramifiedWittPolynomial_def]
  refine IsWeightedHomogeneous.sum _ _ _ fun i hi ↦ ?_
  have h := ((isWeightedHomogeneous_X O (q ^ ·) i).pow (q ^ (n - i))).C_mul (π ^ i)
  rwa [smul_eq_mul, ← pow_add,
    Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))] at h

variable [IsLocalRing O] [Finite (ResidueField O)]

local notation "q" => Nat.card (ResidueField O)

/-- **The ramified Witt structure polynomials are isobaric.** If `Φ` is weighted homogeneous of
weight `d` for the weights `c`, its `n`-th structure polynomial is weighted homogeneous of weight
`d * q ^ n` when `X_{(i, j)}` has weight `c i * q ^ j`. -/
theorem isWeightedHomogeneous_ramifiedWittStructure (hπ : maximalIdeal O = Ideal.span {π})
    (hreg : π ∈ nonZeroDivisors O) {c : ι → ℕ} {d : ℕ} {Φ : MvPolynomial ι O}
    (hΦ : Φ.IsWeightedHomogeneous c d) (n : ℕ) :
    (ramifiedWittStructure hπ hreg Φ n).IsWeightedHomogeneous (fun v ↦ c v.1 * q ^ v.2)
      (d * q ^ n) := by
  induction n using Nat.strong_induction_on with | _ n ih
  have hghost : (aeval (fun i ↦ ramifiedGhost π q n fun k ↦ X (i, k)) Φ :
      MvPolynomial (ι × ℕ) O).IsWeightedHomogeneous (fun v ↦ c v.1 * q ^ v.2) (d * q ^ n) := by
    refine (hΦ.mul_const_weight (q ^ n)).aeval fun i ↦ ?_
    have h := ((isWeightedHomogeneous_ramifiedWittPolynomial π q n).const_mul_weight (c i)).rename
      (v := fun v : ι × ℕ ↦ c v.1 * q ^ v.2) (fun k ↦ (i, k)) fun _ ↦ by simp
    rwa [rename_eq_aeval, aeval_ramifiedWittPolynomial] at h
  rw [← ramifiedGhost_ramifiedWittStructure hπ hreg, ramifiedGhost_def,
    Finset.sum_range_succ] at hghost
  have hlow : (∑ i ∈ Finset.range n, algebraMap O (MvPolynomial (ι × ℕ) O) π ^ i *
      ramifiedWittStructure hπ hreg Φ i ^ q ^ (n - i)).IsWeightedHomogeneous
        (fun v ↦ c v.1 * q ^ v.2) (d * q ^ n) := by
    refine IsWeightedHomogeneous.sum _ _ _ fun i hi ↦ ?_
    have hi := Finset.mem_range.mp hi
    have h := ((ih i hi).pow (q ^ (n - i))).C_mul (π ^ i)
    rwa [smul_eq_mul, mul_left_comm, ← pow_add, Nat.sub_add_cancel hi.le, C_pow,
      ← algebraMap_eq] at h
  have h := hghost.sub hlow
  rw [add_sub_cancel_left, Nat.sub_self, pow_zero, pow_one, algebraMap_eq, ← C_pow] at h
  intro s hs
  refine h (d := s) ?_
  rw [coeff_C_mul]
  exact fun h0 ↦ hs ((mul_left_mem_nonZeroDivisors_eq_zero_iff (pow_mem hreg n)).1 h0)

end TauCeti
