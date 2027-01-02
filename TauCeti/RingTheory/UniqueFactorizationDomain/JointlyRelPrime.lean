/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Families without a common factor

A family `f : ι → M` of elements of a monoid is *jointly relatively prime* if every common divisor
of its members is a unit. For two elements this is `IsRelPrime`. For more than two it is weaker than
pairwise relative primality, as `6`, `10`, `15` in `ℤ` show, and in a ring it is weaker than the
members generating the unit ideal, as the variables of a polynomial ring show.

In a unique factorization monoid such a family behaves like the coordinates of a point in lowest
terms: a family proportional to it is a multiple of it, and every nonempty family is a multiple
of one. This is what makes the reduced forms of a rational map between projective spaces
exist and be unique up to a unit.

## Main definitions

* `TauCeti.IsJointlyRelPrime f`: the common divisors of the family `f` are units.

## Main results

* `TauCeti.isJointlyRelPrime_pair_iff`: for two elements this is `IsRelPrime`.
* `TauCeti.IsJointlyRelPrime.dvd_of_forall_dvd_mul`: if `a` divides `b * f i` for all `i`, then `a`
  divides `b`.
* `TauCeti.IsJointlyRelPrime.isUnit_of_forall_dvd_pow`: an element dividing a power of each member
  is a unit.
* `TauCeti.IsJointlyRelPrime.exists_eq_mul_of_mul_eq_mul`: a family `g` proportional to `f` is a
  multiple of `f`.
* `TauCeti.exists_isJointlyRelPrime_eq_mul`: a nonempty family is a multiple of a jointly
  relatively prime one.
-/

public section

namespace TauCeti

variable {ι M : Type*}

/-- A family of elements of a monoid is jointly relatively prime if its common divisors are
units. -/
def IsJointlyRelPrime [Monoid M] (f : ι → M) : Prop :=
  ∀ ⦃d⦄, (∀ i, d ∣ f i) → IsUnit d

section Monoid

variable [Monoid M] {f : ι → M}

/-- A family is jointly relatively prime if and only if its common divisors are units. -/
theorem isJointlyRelPrime_iff : IsJointlyRelPrime f ↔ ∀ d, (∀ i, d ∣ f i) → IsUnit d := .rfl

/-- The common divisors of a jointly relatively prime family are units. -/
theorem IsJointlyRelPrime.isUnit_of_forall_dvd {d : M} (hf : IsJointlyRelPrime f)
    (hd : ∀ i, d ∣ f i) : IsUnit d :=
  hf hd

/-- Two elements are jointly relatively prime if and only if they are relatively prime. -/
@[simp]
theorem isJointlyRelPrime_pair_iff {a b : M} : IsJointlyRelPrime ![a, b] ↔ IsRelPrime a b := by
  simp [isJointlyRelPrime_iff, IsRelPrime, Fin.forall_fin_two]

/-- A family with two relatively prime members is jointly relatively prime. -/
theorem isJointlyRelPrime_of_isRelPrime {i j : ι} (h : IsRelPrime (f i) (f j)) :
    IsJointlyRelPrime f := fun _ hd ↦ h (hd i) (hd j)

end Monoid

/-- A family with a member that is a unit is jointly relatively prime. -/
theorem isJointlyRelPrime_of_isUnit [CommMonoid M] {f : ι → M} {i : ι} (h : IsUnit (f i)) :
    IsJointlyRelPrime f :=
  fun _ hd ↦ isUnit_of_dvd_unit (hd i) h

/-- A jointly relatively prime family has a nonzero member. -/
theorem IsJointlyRelPrime.exists_ne_zero [MonoidWithZero M] [Nontrivial M] {f : ι → M}
    (hf : IsJointlyRelPrime f) : ∃ i, f i ≠ 0 := by
  by_contra! h
  exact not_isUnit_zero (hf fun i ↦ (h i).symm ▸ dvd_rfl)

section UniqueFactorizationMonoid

variable [CommMonoidWithZero M] [UniqueFactorizationMonoid M] {f g : ι → M}

/-- If the members of `f` have no common factor and `a` divides `b * f i` for all `i`, then `a`
divides `b`. -/
theorem IsJointlyRelPrime.dvd_of_forall_dvd_mul (hf : IsJointlyRelPrime f) {a b : M}
    (h : ∀ i, a ∣ b * f i) : a ∣ b := by
  cases subsingleton_or_nontrivial M
  · exact Subsingleton.elim a b ▸ dvd_rfl
  induction a using UniqueFactorizationMonoid.induction_on_prime generalizing b with
  | h₁ =>
    obtain ⟨i, hi⟩ := hf.exists_ne_zero
    exact zero_dvd_iff.mpr ((mul_eq_zero.mp (zero_dvd_iff.mp (h i))).resolve_right hi)
  | h₂ x hx => exact hx.dvd
  | h₃ a p ha hp ih =>
    obtain ⟨c, rfl⟩ := ih fun i ↦ (dvd_mul_left a p).trans (h i)
    have hc (i : ι) : p ∣ c * f i :=
      (mul_dvd_mul_iff_left ha).mp (by simpa only [mul_comm, mul_assoc, mul_left_comm] using h i)
    have : p ∣ c := by
      by_contra hpc
      exact hp.not_isUnit (hf fun i ↦ (hp.dvd_or_dvd (hc i)).resolve_left hpc)
    rw [mul_comm]
    exact mul_dvd_mul_left a this

/-- If the members of `f` have no common factor and `d` divides a power of each `f i`, then `d` is a
unit. -/
theorem IsJointlyRelPrime.isUnit_of_forall_dvd_pow (hf : IsJointlyRelPrime f) {d : M}
    (h : ∀ i, ∃ n, d ∣ f i ^ n) : IsUnit d := by
  cases subsingleton_or_nontrivial M
  · exact isUnit_of_subsingleton d
  by_contra hu
  obtain ⟨i, hi⟩ := hf.exists_ne_zero
  obtain ⟨n, hn⟩ := h i
  obtain ⟨p, hp, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hu
    (ne_zero_of_dvd_ne_zero (pow_ne_zero n hi) hn)
  refine hp.not_isUnit (hf.isUnit_of_forall_dvd fun j ↦ ?_)
  obtain ⟨m, hm⟩ := h j
  exact hp.prime.dvd_of_dvd_pow (hpd.trans hm)

/-- If the members of `f` have no common factor, a family `g` proportional to `f`, in the sense
that `f i * g j = f j * g i` for all `i` and `j`, is a multiple of `f`. -/
theorem IsJointlyRelPrime.exists_eq_mul_of_mul_eq_mul (hf : IsJointlyRelPrime f)
    (h : ∀ i j, f i * g j = f j * g i) : ∃ c, ∀ i, g i = c * f i := by
  cases subsingleton_or_nontrivial M
  · exact ⟨0, fun _ ↦ Subsingleton.elim _ _⟩
  obtain ⟨i, hi⟩ := hf.exists_ne_zero
  obtain ⟨c, hc⟩ := hf.dvd_of_forall_dvd_mul (a := f i) (b := g i) fun j ↦
    ⟨g j, by rw [h i j, mul_comm]⟩
  refine ⟨c, fun j ↦ mul_left_cancel₀ hi ?_⟩
  rw [h i j, hc, mul_comm c, mul_left_comm]

/-- Two proportional families, neither with a common factor, differ by a unit. -/
theorem IsJointlyRelPrime.exists_units_eq_mul_of_mul_eq_mul
    (hf : IsJointlyRelPrime f) (hg : IsJointlyRelPrime g) (h : ∀ i j, f i * g j = f j * g i) :
    ∃ u : Mˣ, ∀ i, g i = u * f i := by
  obtain ⟨c, hc⟩ := hf.exists_eq_mul_of_mul_eq_mul h
  exact ⟨(hg fun i ↦ ⟨f i, hc i⟩).unit, hc⟩

end UniqueFactorizationMonoid

/-- A nonempty family is a multiple of a family without a common factor. -/
theorem exists_isJointlyRelPrime_eq_mul [CommMonoidWithZero M] [WfDvdMonoid M] [Nonempty ι]
    (f : ι → M) :
    ∃ c g, IsJointlyRelPrime g ∧ ∀ i, f i = c * g i := by
  by_cases hf : f = 0
  · exact ⟨0, 1, isJointlyRelPrime_of_isUnit (i := Classical.arbitrary ι) isUnit_one,
      fun i ↦ by rw [hf, Pi.zero_apply, zero_mul]⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hf
  -- Among the families `g` with `f = c * g`, take one whose `i`-th member is minimal for
  -- divisibility.
  obtain ⟨g, ⟨c, hc⟩, hmin⟩ := (InvImage.wf (fun g : ι → M ↦ g i)
    (wellFounded_dvdNotUnit (α := M))).has_min {g | ∃ c, ∀ j, f j = c * g j}
      ⟨f, 1, fun j ↦ (one_mul _).symm⟩
  refine ⟨c, g, fun d hd ↦ ?_, hc⟩
  by_contra hu
  choose g' hg' using hd
  have hg'i : g' i ≠ 0 := fun h ↦ hi (by rw [hc, hg', h, mul_zero, mul_zero, Pi.zero_apply])
  exact hmin g' ⟨c * d, fun j ↦ by rw [hc, hg', mul_assoc]⟩
    ⟨hg'i, d, hu, (hg' i).trans (mul_comm _ _)⟩

end TauCeti
