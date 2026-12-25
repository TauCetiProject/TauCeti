/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal

/-!
# Graded rings commutative up to a sign function

Let `R` be a ring graded by a monoid `ι`. A sign function is a map `ε : ι → ι → (𝒜 0)ˣ` which is
multiplicative in each variable and satisfies `ε m n * ε n m = 1`. The graded ring is
`ε`-commutative if `r * s = ε m n * (s * r)` for all `r` of degree `m` and `s` of degree `n`.
Commutative graded rings are the case `ε = 1`, and graded-commutative rings are the case
`ε m n = (-1) ^ (m * n)`. The graded endomorphism ring of the unit of a tensor triangulated
category, twisted by an invertible object `u`, has `ε m n = u' ^ (m * n)` for a unit `u'` with
`u' ^ 2 = 1`, the switch of `u ⊗ u`.

In an `ε`-commutative ring the elements of degree zero are central, so `𝒜 0` is commutative, and
every homogeneous left ideal is two-sided. These are the two properties on which the theory of
homogeneous prime ideals rests.

For the Koszul sign, `TauCeti.RingTheory.GradedAlgebra.Supercommutativity.Basic` proves the
analogous facts from the commutation rule as a hypothesis. There the degrees lie in a commutative
semiring, and centrality and squares are also treated for nonunital and nonassociative rings. Here
the sign is arbitrary and takes values in the units of `𝒜 0`, and the ring is an associative graded
ring with unit.

## Main declarations

* `TauCeti.IsEpsilonCommutative 𝒜 ε`: the graded ring is commutative up to the sign function `ε`.
* `TauCeti.IsEpsilonCommutative.commute_of_mem_zero`: elements of degree zero are central.
* `TauCeti.IsEpsilonCommutative.isMulCommutative_zero`: the degree-zero part is commutative.
* `TauCeti.IsEpsilonCommutative.isTwoSided_toIdeal`: homogeneous left ideals are two-sided.
* `TauCeti.isEpsilonCommutative_zpow`: the sign functions `u ^ (m * n)` for `u ^ 2 = 1`.
* `TauCeti.isEpsilonCommutative_intUnits` and `TauCeti.isEpsilonCommutative_neg_one_zpow`: the sign
  functions with values in `{1, -1}`, and in particular the Koszul sign.

## References

* P. Balmer, *Spectra, spectra, spectra – tensor triangular spectra versus Zariski spectra of
  endomorphism rings*, Algebr. Geom. Topol. 10 (2010), Section 3.
* I. Dell'Ambrogio, G. Stevenson, *Even more spectra: tensor triangular comparison maps via graded
  commutative 2-rings*, Appl. Categ. Structures 22 (2014), Example 2.4.
-/

public section

open DirectSum SetLike

namespace TauCeti

variable {ι σ R : Type*} [DecidableEq ι] [AddMonoid ι]

section Semiring

variable [Semiring R] [SetLike σ R] [AddSubmonoidClass σ R]

/-- A graded ring `R` is `ε`-commutative, for a sign function `ε : ι → ι → (𝒜 0)ˣ`, if
`r * s = ε m n * (s * r)` for all `r` of degree `m` and `s` of degree `n`. A sign function is
multiplicative in each variable and satisfies `ε m n * ε n m = 1`.

The grading does not determine the sign function: a commutative `ℤ`-graded ring concentrated in even
degrees is `ε`-commutative both for the trivial sign and for the Koszul sign. So `ε` is only a
semi-output parameter: instance search respects a given `ε`, and accepts any `ε` for consequences
that do not mention one, such as `TauCeti.IsEpsilonCommutative.isTwoSided_toIdeal`. -/
class IsEpsilonCommutative (𝒜 : ι → σ) [GradedRing 𝒜] (ε : semiOutParam (ι → ι → (𝒜 0)ˣ)) :
    Prop where
  sign_add_left (m m' n : ι) : ε (m + m') n = ε m n * ε m' n
  sign_add_right (m n n' : ι) : ε m (n + n') = ε m n * ε m n'
  sign_mul_sign_swap (m n : ι) : ε m n * ε n m = 1
  mul_eq_sign_mul {m n : ι} {r s : R} (hr : r ∈ 𝒜 m) (hs : s ∈ 𝒜 n) :
    r * s = ((ε m n : 𝒜 0) : R) * (s * r)

namespace IsEpsilonCommutative

variable (𝒜 : ι → σ) [GradedRing 𝒜] {ε : ι → ι → (𝒜 0)ˣ}

theorem sign_zero_left [IsEpsilonCommutative 𝒜 ε] (n : ι) : ε 0 n = 1 := by
  simpa using sign_add_left (𝒜 := 𝒜) (ε := ε) 0 0 n

theorem sign_zero_right [IsEpsilonCommutative 𝒜 ε] (m : ι) : ε m 0 = 1 := by
  simpa using sign_add_right (𝒜 := 𝒜) (ε := ε) m 0 0

theorem sign_swap [IsEpsilonCommutative 𝒜 ε] (m n : ι) : ε n m = (ε m n)⁻¹ :=
  eq_inv_of_mul_eq_one_right (sign_mul_sign_swap (𝒜 := 𝒜) m n)

/-- In an `ε`-commutative ring, elements of degree zero are central. The analogue for the Koszul
sign is `TauCeti.commute_of_mul_eq_uzpow_smul_mul_of_mem_zero`. -/
theorem commute_of_mem_zero [IsEpsilonCommutative 𝒜 ε] {r : R} (hr : r ∈ 𝒜 0) (s : R) :
    Commute r s := by
  induction s using Decomposition.inductionOn 𝒜 with
  | zero => exact Commute.zero_right r
  | homogeneous s =>
    simpa [commute_iff_eq, sign_zero_left 𝒜 (ε := ε)] using
      mul_eq_sign_mul (𝒜 := 𝒜) (ε := ε) hr s.property
  | add s t hs ht => exact hs.add_right ht

/-- The degree-zero part of an `ε`-commutative ring is commutative. -/
instance isMulCommutative_zero [IsEpsilonCommutative 𝒜 ε] : IsMulCommutative (𝒜 0) :=
  ⟨⟨fun r s ↦ Subtype.ext <| by
    simpa using (commute_of_mem_zero 𝒜 (ε := ε) r.property (s : R)).eq⟩⟩

/-- In an `ε`-commutative ring, every homogeneous left ideal is two-sided. The analogue for the
Koszul sign is `TauCeti.isTwoSided_span_of_mul_eq_negOnePow_smul_mul`. -/
instance isTwoSided_toIdeal [IsEpsilonCommutative 𝒜 ε] (I : HomogeneousIdeal 𝒜) :
    I.toIdeal.IsTwoSided where
  mul_mem_of_left {r} s hr := by
    classical
    rw [← sum_support_decompose 𝒜 r, ← sum_support_decompose 𝒜 s, Finset.sum_mul_sum]
    refine sum_mem fun m _ ↦ sum_mem fun n _ ↦ ?_
    rw [mul_eq_sign_mul (𝒜 := 𝒜) (ε := ε) (SetLike.coe_mem _) (SetLike.coe_mem _)]
    exact I.toIdeal.mul_mem_left _ (I.toIdeal.mul_mem_left _ (I.isHomogeneous m hr))

end IsEpsilonCommutative

end Semiring

/-- A commutative graded ring is `ε`-commutative for the trivial sign function. -/
theorem isEpsilonCommutative_one [CommSemiring R] [SetLike σ R] [AddSubmonoidClass σ R]
    (𝒜 : ι → σ) [GradedRing 𝒜] : IsEpsilonCommutative 𝒜 1 where
  sign_add_left := by simp
  sign_add_right := by simp
  sign_mul_sign_swap := by simp
  mul_eq_sign_mul {_ _ r s} _ _ := by simp [mul_comm r s]

/-- A `ℤ`-graded ring in which `r * s = u ^ (m * n) * (s * r)` for all `r` of degree `m` and `s` of
degree `n`, where `u` is a unit of degree zero with `u ^ 2 = 1`, is `ε`-commutative for the sign
function `ε m n = u ^ (m * n)`. -/
theorem isEpsilonCommutative_zpow [Semiring R] [SetLike σ R] [AddSubmonoidClass σ R] (𝒜 : ℤ → σ)
    [GradedRing 𝒜] (u : (𝒜 0)ˣ) (hu : u ^ 2 = 1)
    (hcomm : ∀ {m n : ℤ} {r s : R}, r ∈ 𝒜 m → s ∈ 𝒜 n →
      r * s = ((u ^ (m * n) : (𝒜 0)ˣ) : 𝒜 0) * (s * r)) :
    IsEpsilonCommutative 𝒜 fun m n ↦ u ^ (m * n) where
  sign_add_left m m' n := by rw [add_mul, zpow_add]
  sign_add_right m n n' := by rw [mul_add, zpow_add]
  sign_mul_sign_swap m n := by
    rw [mul_comm n m, ← zpow_add, ← two_mul]
    simp [zpow_mul, hu]
  mul_eq_sign_mul := hcomm

section Ring

variable [Ring R] [SetLike σ R] [AddSubgroupClass σ R]

/-- A graded ring in which `r * s = χ m n • (s * r)` for all `r` of degree `m` and `s` of degree
`n`, where `χ` is symmetric, multiplicative in each variable and takes values in `{1, -1}`, is
`ε`-commutative for the sign function given by the images of the `χ m n` in `𝒜 0`. -/
theorem isEpsilonCommutative_intUnits (𝒜 : ι → σ) [GradedRing 𝒜] (χ : ι → ι → ℤˣ)
    (hadd : ∀ m m' n, χ (m + m') n = χ m n * χ m' n) (hsymm : ∀ m n, χ m n = χ n m)
    (hcomm : ∀ {m n : ι} {r s : R}, r ∈ 𝒜 m → s ∈ 𝒜 n → r * s = χ m n • (s * r)) :
    IsEpsilonCommutative 𝒜 fun m n ↦ Units.map (Int.castRingHom (𝒜 0)).toMonoidHom (χ m n) where
  sign_add_left m m' n := by rw [hadd, map_mul]
  sign_add_right m n n' := by rw [hsymm, hadd, map_mul, hsymm n, hsymm n']
  sign_mul_sign_swap m n := by rw [hsymm n m, ← map_mul, Int.units_mul_self, map_one]
  mul_eq_sign_mul {m n r s} hr hs := by
    rw [hcomm hr hs]
    obtain h | h := Int.units_eq_one_or (χ m n) <;> simp [h]

/-- A graded-commutative `ℤ`-graded ring is `ε`-commutative for the Koszul sign function
`ε m n = (-1) ^ (m * n)`. -/
theorem isEpsilonCommutative_neg_one_zpow (𝒜 : ℤ → σ) [GradedRing 𝒜]
    (hcomm : ∀ {m n : ℤ} {r s : R}, r ∈ 𝒜 m → s ∈ 𝒜 n →
      r * s = (m * n).negOnePow • (s * r)) :
    IsEpsilonCommutative 𝒜 fun m n ↦ (-1 : (𝒜 0)ˣ) ^ (m * n) := by
  have h : Units.map (Int.castRingHom (𝒜 0)).toMonoidHom (-1) = -1 := by ext; simp
  simpa [Int.negOnePow_def, map_zpow, h] using
    isEpsilonCommutative_intUnits 𝒜 (fun m n ↦ (m * n).negOnePow)
      (by simp [add_mul, Int.negOnePow_add]) (fun m n ↦ by rw [mul_comm]) hcomm

namespace IsEpsilonCommutative

/-- In an `ε`-commutative ring, an element of a degree `m` with `ε m m = -1` squares to its own
negative. The analogue for the Koszul sign is `TauCeti.mul_self_eq_neg_of_mul_eq_uzpow_smul_mul`. -/
theorem mul_self_eq_neg (𝒜 : ι → σ) [GradedRing 𝒜] {ε : ι → ι → (𝒜 0)ˣ}
    [IsEpsilonCommutative 𝒜 ε] {m : ι} (hm : ε m m = -1) {r : R} (hr : r ∈ 𝒜 m) :
    r * r = -(r * r) := by
  simpa [hm] using mul_eq_sign_mul (𝒜 := 𝒜) (ε := ε) hr hr

end IsEpsilonCommutative

end Ring

end TauCeti
