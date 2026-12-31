/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Henselian
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.RingTheory.Jacobson.Polynomial

/-!
# Henselian rings

This file gathers the basic consequences of Henselianity that Mathlib does not provide.

Mathlib has both halves of the comparison between `HenselianRing R I`, which lifts a simple root
over `R ⧸ I`, and `HenselianLocalRing R`, which lifts a simple root over the residue field, except
for the step that produces the local class from the ideal-theoretic one at `I = 𝔪`. So
`IsAdicComplete.henselianRing` never reaches `HenselianLocalRing`, and the Henselian API is
unavailable for a complete local ring such as the integers of a complete discretely valued field.

The step is short: the two differ only in their simplicity hypothesis, `IsUnit (f' a₀)` against
`IsUnit (Ideal.Quotient.mk 𝔪 (f' a₀))`, and over a local ring a unit maps to a unit.

Mathlib's `HenselianRing.exists_isRoot` lifts a simple root modulo `J` of a polynomial that need
not be monic. This file adds that the lift is unique in its residue class modulo `J`, because two
roots congruent modulo the Jacobson radical at which the derivative is a unit coincide.

The second half of the file extracts roots. Let `R` be a ring that is Henselian at an ideal `J`,
and let `n` be a natural number that is invertible in `R`. Then every element `w` congruent to `1`
modulo an ideal `I ≤ J` has an `n`-th root that is itself congruent to `1` modulo `I`.

This is the standard source of `n`-th roots of principal units away from the residue
characteristic: over the integer ring of a local field it shows that each positive-depth step of
the unit filtration is carried onto itself by the `n`-th power map.

Without assuming `n` invertible, every element of `1 + n²J` is the `n`-th power of an element
of `1 + nJ`. The substitution `X = 1 + n Y` turns `Xⁿ - (1 + n² c)` into `n²` times a polynomial
`Y + Y² h(Y) - c` with the simple root `0` modulo `J`. For `n = 2` this says that every element of
`1 + 4J` is a square, which supplies deep square roots in residue characteristic two; it also
follows from solving `t² + t = c` for `c ∈ J`.

Finally, for a monic quadratic whose discriminant is a unit, any root modulo the Henselian ideal is
simple and lifts to a root in the ring; when it has such a root, all its roots in an algebra without
zero divisors, commutative or not, already lie in the ring.

## Main results

* `TauCeti.HenselianRing.henselianLocalRing`: a local ring that is Henselian at its maximal ideal
  is a Henselian local ring.
* `TauCeti.IsAdicComplete.henselianLocalRing`: a local ring that is complete for the adic topology
  of its maximal ideal is a Henselian local ring.
* `TauCeti.HenselianLocalRing.exists_pow_eq_of_residue_pow_eq`: a simple power root in the
  residue field lifts to a root with the same residue.
* `Polynomial.existsUnique_isRoot_sub_mem`: the root of Mathlib's `HenselianRing.exists_isRoot`,
  lifted from a simple root modulo `J` of a polynomial that need not be monic, is unique in its
  residue class modulo `J`.
* `TauCeti.HenselianLocalRing.exists_conic_eq`: a smooth conic perturbed by a cubic in the
  maximal ideal lifts each solution of its residue equation to a solution over the ring.
* `TauCeti.HenselianRing.existsUnique_mul_pow_sub_self_eq`: over a ring Henselian at an ideal
  `J`, for `1 < q` and `z ∈ J`, the equation `a * x ^ q - x = z` has a unique solution `x` in `J`.
* `TauCeti.HenselianLocalRing.existsUnique_pow_sub_self_eq`: its case `a = 1`, with `J` the
  maximal ideal.
* `TauCeti.HenselianLocalRing.exists_mul_sq_sub_self_sub`: its case `q = 2`, `z = a`, with `J`
  the maximal ideal.
* `TauCeti.HenselianRing.exists_pow_eq_and_sub_one_mem_of_sub_one_mem`: if `n` is invertible,
  `I ≤ J` and `w ≡ 1 mod I`, then `w = a ^ n` for some `a ≡ 1 mod I`.
* `TauCeti.HenselianRing.exists_le_pow_eq_one_add`: in a local ring Henselian at its maximal
  ideal, `1 + m` with `m ∈ 𝓂` is a `k`-th power for arbitrarily large `k : ℕ`.
* `TauCeti.HenselianRing.exists_pow_eq_one_add_sq_mul_of_mem`: for every natural number `n`, every
  element of `1 + n²J` is the `n`-th power of an element of `1 + nJ`.
* `TauCeti.HenselianRing.isSquare_one_add_four_mul_of_mem`: every element of `1 + 4J` is a square.
* `TauCeti.HenselianRing.exists_quadratic_root_of_isUnit_discrim`: a root modulo `I` of a monic
  quadratic `X ^ 2 + b X + c` with unit discriminant lifts to a root in `R` with unit derivative.
* `TauCeti.HenselianRing.mem_range_algebraMap_of_isUnit_discrim`: when such a quadratic has a root
  modulo `I`, all its roots in `R`-algebras without zero divisors already lie in `R`.
* `TauCeti.HenselianRing.mem_range_algebraMap_of_sq_add_mul_add_eq_zero_of_isUnit`: its case `b` a
  unit and `c ∈ I`, where the root modulo `I` is `0`.

## Implementation notes

Hensel's lemma applied to `X ^ n - w` at the approximate root `1` produces a root `a` with
`a ≡ 1` modulo `J` only. The congruence is then sharpened to `I` through the factorization
`a ^ n - 1 = (1 + a + ⋯ + a ^ (n - 1)) * (a - 1)`, whose first factor reduces to `n` modulo `J`
and is therefore a unit, `J` lying in the Jacobson radical.
-/

public section

open Polynomial

namespace TauCeti

open IsLocalRing

/-- A local ring that is Henselian at its maximal ideal is a Henselian local ring. The two
hypotheses differ only in their simplicity condition, which asks the derivative to be a unit in the
residue field rather than in the ring, and over a local ring the image of a unit is a unit.

This is not an instance: Mathlib already registers the converse implication as one, so the pair
would form an instance cycle. -/
theorem HenselianRing.henselianLocalRing (R : Type*) [CommRing R] [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)] : HenselianLocalRing R where
  is_henselian f hf a₀ h₁ h₂ :=
    HenselianRing.is_henselian (I := maximalIdeal R) f hf a₀ h₁ (h₂.map _)

/-- A local ring that is complete for the adic topology of its maximal ideal is a Henselian local
ring. This is Mathlib's `IsAdicComplete.henselianRing` at `I = 𝔪`, read through
`TauCeti.HenselianRing.henselianLocalRing`. -/
instance IsAdicComplete.henselianLocalRing (R : Type*) [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] : HenselianLocalRing R :=
  HenselianRing.henselianLocalRing R

namespace HenselianLocalRing

/-- If `n` is a unit, a unit residue root of `X ^ n - u` lifts to a root with the same residue. -/
theorem exists_pow_eq_of_residue_pow_eq {R : Type*} [CommRing R] [HenselianLocalRing R]
    {n : ℕ} (hn : IsUnit (n : R)) {x₀ u : R} (hx₀ : IsUnit x₀)
    (h : residue R x₀ ^ n = residue R u) :
    ∃ x : R, x ^ n = u ∧ residue R x = residue R x₀ := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  have heval : (X ^ n - C u).eval x₀ ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff]
    simp [map_sub, map_pow, h]
  have hder : IsUnit ((X ^ n - C u).derivative.eval x₀) := by
    have hd : (X ^ n - C u).derivative.eval x₀ = (n : R) * x₀ ^ (n - 1) := by
      simp [derivative_X_pow]
    exact hd ▸ hn.mul (hx₀.pow _)
  obtain ⟨x, hx, hres⟩ := HenselianLocalRing.is_henselian _
    (monic_X_pow_sub_C u hn0) x₀ heval hder
  refine ⟨x, by simpa [sub_eq_zero] using hx, ?_⟩
  exact (Ideal.Quotient.eq).mpr hres

end HenselianLocalRing

end TauCeti

namespace Polynomial

/-- **Uniqueness in Hensel's lemma.** Over a Henselian pair `(R, J)`, a simple root of a polynomial
modulo `J` lifts to a unique root with the same image in `R ⧸ J`, whether or not the polynomial is
monic. -/
theorem existsUnique_isRoot_sub_mem {R : Type*} [CommRing R] {J : Ideal R} [HenselianRing R J]
    (f : R[X]) {a₀ : R} (h₁ : f.eval a₀ ∈ J)
    (h₂ : IsUnit (Ideal.Quotient.mk J (f.derivative.eval a₀))) :
    ∃! a : R, f.IsRoot a ∧ a - a₀ ∈ J := by
  have := _root_.isLocalHom_of_le_jacobson (HenselianRing.jac (R := R) (I := J))
  obtain ⟨a, ha, ha₀⟩ := HenselianRing.exists_isRoot h₁ h₂
  refine ⟨a, ⟨ha, ha₀⟩, fun b ⟨hb, hb₀⟩ ↦ ?_⟩
  have hba : b - a ∈ J := by simpa using J.sub_mem hb₀ ha₀
  have hder : IsUnit (f.derivative.eval a) := by
    apply isUnit_of_map_unit (Ideal.Quotient.mk J)
    simpa [← eval_map_apply, Ideal.Quotient.eq.mpr ha₀] using h₂
  simpa [sub_eq_zero] using
    (f.eval_sub_eval_mem_iff_sub_mem (K := ⊥) (HenselianRing.jac hba) hder).mp
      (by simp [ha.eq_zero, hb.eq_zero])

end Polynomial

namespace TauCeti.HenselianRing

/-- **Simple-root form of Hensel's lemma for `a * x ^ q - x = z`.** Over a ring Henselian at an
ideal `J`, for `1 < q` and `z ∈ J`, the equation `a * x ^ q - x = z` has a unique solution `x`
in `J`, for every `a`. The derivative of `C a * X ^ q - X - C z` at `0` is `-1`, so Hensel's
lemma lifts the simple root `0` modulo `J`. -/
theorem existsUnique_mul_pow_sub_self_eq {R : Type*} [CommRing R] {J : Ideal R}
    [HenselianRing R J] {a : R} {q : ℕ} (hq : 1 < q) {z : R} (hz : z ∈ J) :
    ∃! x : R, a * x ^ q - x = z ∧ x ∈ J := by
  have hq0 : q ≠ 0 := by omega
  let f : R[X] := C a * X ^ q - X - C z
  have hder : f.derivative.eval 0 = -1 := by
    have hq1 : q - 1 ≠ 0 := by omega
    simp [f, derivative_X_pow, hq1]
  have hroot := Polynomial.existsUnique_isRoot_sub_mem (J := J) (f := f) (a₀ := 0)
    (by simpa [f, hq0] using J.neg_mem hz)
    (by rw [hder, map_neg, map_one]; exact isUnit_neg_one)
  obtain ⟨x, ⟨hxroot, hx0⟩, huniq⟩ := hroot
  refine ⟨x, ⟨?_, by simpa using hx0⟩, fun y ⟨hyroot, hy0⟩ ↦ huniq y ⟨?_, by simpa using hy0⟩⟩
  · have hx := hxroot.eq_zero
    simpa [f, sub_eq_zero] using hx
  · simp [f, hyroot]

end TauCeti.HenselianRing

namespace TauCeti.HenselianLocalRing

open IsLocalRing

/-- Over a Henselian local ring, suppose `a₁² + 4 a₂` and `A` are units and `z ∈ 𝔪`.
Every solution of `Y² + a₁ X Y − a₂ X² − z X³ = A` modulo `𝔪` lifts to a solution in the ring
with the same residues in both coordinates. -/
theorem exists_conic_eq {R : Type*} [CommRing R] [HenselianLocalRing R]
    {a₁ a₂ z A X₀ Y₀ : R} (hb₂ : IsUnit (a₁ ^ 2 + 4 * a₂)) (hz : z ∈ maximalIdeal R)
    (hA : IsUnit A) (h₀ : Y₀ ^ 2 + a₁ * X₀ * Y₀ - a₂ * X₀ ^ 2 - z * X₀ ^ 3 - A ∈ maximalIdeal R) :
    ∃ X Y : R, Y ^ 2 + a₁ * X * Y - a₂ * X ^ 2 - z * X ^ 3 - A = 0 ∧
      X - X₀ ∈ maximalIdeal R ∧ Y - Y₀ ∈ maximalIdeal R := by
  by_cases hY : IsUnit (2 * Y₀ + a₁ * X₀)
  · -- Hensel's lemma in `Y`
    obtain ⟨Y, hY', hYY₀⟩ := _root_.HenselianRing.exists_isRoot (I := maximalIdeal R)
      (f := X ^ 2 + C (a₁ * X₀) * X - C (a₂ * X₀ ^ 2 + z * X₀ ^ 3 + A)) (a₀ := Y₀)
      (by convert h₀ using 1; simp; ring) (by
        convert hY.map (Ideal.Quotient.mk (maximalIdeal R)) using 1
        simp [derivative_pow])
    refine ⟨X₀, Y, ?_, by simp, hYY₀⟩
    linear_combination (by simpa using hY'.eq_zero :
      Y ^ 2 + a₁ * X₀ * Y - (a₂ * X₀ ^ 2 + z * X₀ ^ 3 + A) = 0)
  · -- otherwise `∂/∂X` is a unit, since both partials in `𝔪` would force `X₀, Y₀, A ∈ 𝔪`
    have hX : IsUnit (-3 * z * X₀ ^ 2 - 2 * a₂ * X₀ + a₁ * Y₀) := by
      by_contra hX
      rw [← residue_ne_zero_iff_isUnit] at hb₂ hA
      rw [← residue_ne_zero_iff_isUnit, not_not] at hY hX
      have hz0 := (residue_eq_zero_iff _).2 hz
      have h00 := (residue_eq_zero_iff _).2 h₀
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] at hb₂ hY hX h00
      have hX₀ : residue R X₀ = 0 := by
        refine (mul_eq_zero.1 ?_).resolve_left hb₂
        linear_combination residue R a₁ * hY - 2 * hX - 6 * residue R X₀ ^ 2 * hz0
      have hY₀ : residue R Y₀ = 0 := by
        refine (mul_eq_zero.1 ?_).resolve_left hb₂
        linear_combination 2 * residue R a₂ * hY + residue R a₁ * hX +
          3 * residue R a₁ * residue R X₀ ^ 2 * hz0
      exact hA (by rw [hX₀, hY₀, hz0] at h00; linear_combination -h00)
    obtain ⟨X', hX', hXX₀⟩ := _root_.HenselianRing.exists_isRoot (I := maximalIdeal R)
      (f := -C z * X ^ 3 - C a₂ * X ^ 2 + C (a₁ * Y₀) * X + C (Y₀ ^ 2 - A)) (a₀ := X₀)
      (by convert h₀ using 1; simp; ring) (by
        convert hX.map (Ideal.Quotient.mk (maximalIdeal R)) using 1
        congr 1
        simp [derivative_pow]
        ring)
    refine ⟨X', Y₀, ?_, hXX₀, by simp⟩
    linear_combination (by simpa using hX'.eq_zero :
      -(z * X' ^ 3) - a₂ * X' ^ 2 + a₁ * Y₀ * X' + (Y₀ ^ 2 - A) = 0)

/-- In a Henselian local ring, every equation `x ^ q = x + z` with `1 < q` and `z` in the
maximal ideal has a unique solution `x` in the maximal ideal. -/
theorem existsUnique_pow_sub_self_eq {R : Type*} [CommRing R] [HenselianLocalRing R]
    {q : ℕ} (hq : 1 < q) {z : R} (hz : z ∈ maximalIdeal R) :
    ∃! x : R, x ^ q - x = z ∧ x ∈ maximalIdeal R := by
  obtain ⟨x, ⟨hx, hxJ⟩, huniq⟩ :=
    HenselianRing.existsUnique_mul_pow_sub_self_eq (J := maximalIdeal R) (a := 1) hq hz
  refine ⟨x, ⟨by simpa using hx, hxJ⟩, fun y ⟨hy, hyJ⟩ ↦ huniq y ⟨by simpa using hy, hyJ⟩⟩

/-- In a Henselian local ring, for `a` in the maximal ideal, the quadratic `a * z ^ 2 - z - a`
has a root `z` in the maximal ideal. -/
theorem exists_mul_sq_sub_self_sub {R : Type*} [CommRing R] [HenselianLocalRing R]
    {a : R} (ha : a ∈ maximalIdeal R) :
    ∃ z : R, z ∈ maximalIdeal R ∧ a * z ^ 2 - z - a = 0 := by
  obtain ⟨z, ⟨hz, hzJ⟩, -⟩ :=
    HenselianRing.existsUnique_mul_pow_sub_self_eq (J := maximalIdeal R) (a := a) (q := 2)
      (by norm_num) ha
  exact ⟨z, hzJ, by linear_combination hz⟩

end TauCeti.HenselianLocalRing

namespace TauCeti

namespace HenselianRing

variable {R : Type*} [CommRing R]

/-- In a ring Henselian at an ideal `J`, if `n` is invertible then every element congruent to `1`
modulo an ideal `I ≤ J` is the `n`-th power of an element congruent to `1` modulo `I`. -/
theorem exists_pow_eq_and_sub_one_mem_of_sub_one_mem {I J : Ideal R} [HenselianRing R J]
    (hI : I ≤ J) {n : ℕ} (hn : IsUnit (n : R)) {w : R} (hw : w - 1 ∈ I) :
    ∃ a : R, a ^ n = w ∧ a - 1 ∈ I := by
  -- Over the zero ring `IsUnit (n : R)` says nothing, so `n = 0` is not excluded there.
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨1, Subsingleton.elim _ _, by simp⟩
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  have heval : (X ^ n - C w).eval (1 : R) ∈ J := by
    simpa using J.neg_mem_iff.mpr (hI hw)
  obtain ⟨a, ha, ha1⟩ := HenselianRing.is_henselian (X ^ n - C w)
    (monic_X_pow_sub_C w hn0) 1 heval
    (by simpa [derivative_X_pow] using hn.map (Ideal.Quotient.mk J))
  have hpow : a ^ n = w := by simpa [sub_eq_zero] using ha
  refine ⟨a, hpow, ?_⟩
  -- The geometric sum `1 + a + ⋯ + a ^ (n - 1)` reduces to `n` modulo `J`, hence is a unit.
  have ha_quot : Ideal.Quotient.mk J a = 1 := (Ideal.Quotient.eq.2 ha1).trans (map_one _)
  have := _root_.isLocalHom_of_le_jacobson (HenselianRing.jac (R := R) (I := J))
  have hunit : IsUnit (∑ j ∈ Finset.range n, a ^ j) :=
    isUnit_of_map_unit (Ideal.Quotient.mk J) _
      (by simpa [ha_quot] using hn.map (Ideal.Quotient.mk J))
  -- Times `a - 1` it gives `a ^ n - 1 = w - 1 ∈ I`, so `a - 1 ∈ I`.
  rwa [← I.unit_mul_mem_iff_mem hunit, geom_sum_mul, hpow]

/-- In a local ring `R` that is Henselian at its maximal ideal, every element `1 + m` with
`m ∈ IsLocalRing.maximalIdeal R` is a `k`-th power for arbitrarily large `k : ℕ`, obtained from
primes exceeding the residue characteristic. -/
theorem exists_le_pow_eq_one_add [IsLocalRing R] [HenselianRing R (IsLocalRing.maximalIdeal R)]
    {m : R} (hm : m ∈ IsLocalRing.maximalIdeal R) (n : ℕ) :
    ∃ k ≥ n, ∃ a : R, a ^ k = 1 + m := by
  obtain ⟨k, hk, hkprime⟩ :=
    Nat.exists_infinite_primes (max n (ringChar (IsLocalRing.ResidueField R) + 1))
  have hkunit : IsUnit (k : R) :=
    IsLocalRing.isUnit_natCast_iff_not_dvd.2 fun hdvd ↦ by
      have := (hkprime.dvd_iff_eq CharP.ringChar_ne_one).1 hdvd
      omega
  obtain ⟨a, ha, -⟩ := exists_pow_eq_and_sub_one_mem_of_sub_one_mem
    (I := IsLocalRing.maximalIdeal R) (J := IsLocalRing.maximalIdeal R) le_rfl hkunit
    (w := 1 + m) (by simpa using hm)
  exact ⟨k, (le_max_left _ _).trans hk, a, ha⟩

/-- In a ring Henselian at `J`, an element `c ∈ J` has the form `t² + t` for some `t ∈ J`.
This is the simple-root form of Hensel's lemma that also works in residue characteristic two. -/
theorem exists_sq_add_eq_of_mem {J : Ideal R} [HenselianRing R J] {c : R} (hc : c ∈ J) :
    ∃ t ∈ J, t ^ 2 + t = c := by
  obtain ⟨t, ht, htJ⟩ := HenselianRing.is_henselian (X ^ 2 + X - C c)
    (by
      rw [add_sub_assoc]
      exact monic_X_pow_add (lt_of_le_of_lt (degree_X_sub_C_le c) (by decide)))
    0 (by simpa using J.neg_mem hc) (by simp)
  exact ⟨t, by simpa using htJ, by simpa [sub_eq_zero] using ht⟩

/-- In a ring Henselian at `J`, for every natural number `n`, every element `1 + n² c` with
`c ∈ J` is the `n`-th power of `1 + n t` for some `t ∈ J`. No invertibility assumption on `n` in
the ring or its residue rings is needed. -/
theorem exists_pow_eq_one_add_sq_mul_of_mem {J : Ideal R} [HenselianRing R J] (n : ℕ) {c : R}
    (hc : c ∈ J) : ∃ t ∈ J, (1 + n * t) ^ n = 1 + n ^ 2 * c := by
  -- `(1 + n X) ^ n = 1 + n² X + n² X² h` for a polynomial `h`.
  obtain ⟨h, hh⟩ := sq_dvd_add_pow_sub_sub (C (n : R) * X) 1 n
  obtain ⟨t, ht, htJ⟩ := _root_.HenselianRing.exists_isRoot (I := J)
    (f := X + X ^ 2 * h - C c) (a₀ := 0) (by simpa using J.neg_mem hc) (by simp)
  refine ⟨t, by simpa using htJ, ?_⟩
  have hht := congrArg (eval t) hh
  simp only [eval_sub, eval_pow, eval_add, eval_one, eval_mul, eval_C, eval_X, eval_natCast,
    one_pow, one_mul] at hht
  rw [IsRoot.def, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at ht
  linear_combination hht + (n : R) ^ 2 * ht

/-- In a ring Henselian at `J`, every element of `1 + 4J` is a square. No invertibility
assumption on `2` in the ring or its residue rings is needed. -/
theorem isSquare_one_add_four_mul_of_mem {J : Ideal R} [HenselianRing R J]
    {c : R} (hc : c ∈ J) : IsSquare (1 + 4 * c) := by
  obtain ⟨t, -, ht⟩ := exists_pow_eq_one_add_sq_mul_of_mem 2 hc
  refine ⟨1 + 2 * t, ?_⟩
  push_cast at ht
  linear_combination -ht

/-- A root modulo `I` of a monic quadratic `X ^ 2 + b X + c` over a ring Henselian along `I`
lifts to a root in `R` when the discriminant `b ^ 2 - 4 c` is a unit: the root is simple, since
`(2 t + b) ^ 2` is the discriminant modulo `I`. The lift has unit derivative `2 s + b`. -/
theorem exists_quadratic_root_of_isUnit_discrim {I : Ideal R} [HenselianRing R I] {b c t : R}
    (hd : IsUnit (b ^ 2 - 4 * c)) (ht : t ^ 2 + b * t + c ∈ I) :
    ∃ s : R, s ^ 2 + b * s + c = 0 ∧ s - t ∈ I ∧ IsUnit (2 * s + b) := by
  have hu : IsUnit (Ideal.Quotient.mk I (2 * t + b)) := by
    have h0 : Ideal.Quotient.mk I (t ^ 2 + b * t + c) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 ht
    simp only [map_add, map_mul, map_pow] at h0
    have key := discrim_eq_sq_of_quadratic_eq_zero (a := (1 : R ⧸ I)) (b := Ideal.Quotient.mk I b)
      (c := Ideal.Quotient.mk I c) (x := Ideal.Quotient.mk I t) (by linear_combination h0)
    refine (isUnit_pow_iff two_ne_zero).1 ?_
    rw [map_add, map_mul, map_ofNat, ← mul_one (2 : R ⧸ I), ← key]
    have := hd.map (Ideal.Quotient.mk I)
    simp only [map_sub, map_mul, map_pow, map_ofNat] at this
    simpa [discrim] using this
  let f : R[X] := X ^ 2 + C b * X + C c
  have hmon : f.Monic := by
    dsimp [f]
    monicity!
  have hf₀ : f.eval t ∈ I := by simpa [f] using ht
  have hder : f.derivative.eval t = 2 * t + b := by
    simp [f, one_add_one_eq_two]
  obtain ⟨s, hs, hst⟩ := HenselianRing.is_henselian f hmon t hf₀ (by rwa [hder])
  refine ⟨s, by simpa [f] using hs.eq_zero, hst, ?_⟩
  have := _root_.isLocalHom_of_le_jacobson (HenselianRing.jac (R := R) (I := I))
  refine IsUnit.of_map (Ideal.Quotient.mk I) _ ?_
  simpa [Ideal.Quotient.eq.2 hst] using hu

/-- A root, in an `R`-algebra without zero divisors, of `X ^ 2 + b X + c` already lies in `R`
when the Henselian ring `R` has a root `t` of the quadratic modulo `I` and the discriminant
`b ^ 2 - 4 c` is a unit: Hensel's lemma lifts `t` to a root `s ∈ R`, and then
`(x - s) (x + s + b) = 0`. -/
theorem mem_range_algebraMap_of_isUnit_discrim {S : Type*} {I : Ideal R} [HenselianRing R I]
    [Ring S] [NoZeroDivisors S] [Algebra R S] {b c t : R}
    (hd : IsUnit (b ^ 2 - 4 * c)) (ht : t ^ 2 + b * t + c ∈ I) {x : S}
    (hx : x ^ 2 + algebraMap R S b * x + algebraMap R S c = 0) :
    x ∈ Set.range (algebraMap R S) := by
  obtain ⟨s, hs, -⟩ := exists_quadratic_root_of_isUnit_discrim hd ht
  have hs' : algebraMap R S s ^ 2 + algebraMap R S b * algebraMap R S s +
      algebraMap R S c = 0 := by
    simpa using congrArg (algebraMap R S) hs
  -- `x` commutes with the image of `R`, so the difference of the two quadratics factors.
  have hfac : (x - algebraMap R S s) * (x + algebraMap R S s + algebraMap R S b) = 0 := by
    rw [← sub_eq_zero_of_eq (hx.trans hs'.symm)]
    simp only [mul_add, sub_mul, sq, ← Algebra.commutes s x, ← Algebra.commutes b x,
      ← map_mul, mul_comm s b]
    abel
  rcases mul_eq_zero.mp hfac with h | h
  · exact ⟨s, (sub_eq_zero.mp h).symm⟩
  · rw [add_assoc] at h
    exact ⟨-s - b, by rw [map_sub, map_neg, ← neg_add', ← eq_neg_of_add_eq_zero_left h]⟩

/-- A root, in an `R`-algebra without zero divisors, of `X ^ 2 + b X + c` with `b` a unit and
`c ∈ I` already lies in the Henselian ring `R`: the reduction `X (X + b)` has the simple
root `0`. -/
theorem mem_range_algebraMap_of_sq_add_mul_add_eq_zero_of_isUnit {S : Type*} {I : Ideal R}
    [HenselianRing R I] [Ring S] [NoZeroDivisors S] [Algebra R S] {b c : R}
    (hb : IsUnit b) (hc : c ∈ I) {x : S}
    (hx : x ^ 2 + algebraMap R S b * x + algebraMap R S c = 0) :
    x ∈ Set.range (algebraMap R S) := by
  have := _root_.isLocalHom_of_le_jacobson (HenselianRing.jac (R := R) (I := I))
  refine mem_range_algebraMap_of_isUnit_discrim (t := 0) ?_ (by simpa using hc) hx
  refine IsUnit.of_map (Ideal.Quotient.mk I) _ ?_
  simpa [Ideal.Quotient.eq_zero_iff_mem.2 hc] using (hb.map (Ideal.Quotient.mk I)).pow 2

end HenselianRing

end TauCeti
