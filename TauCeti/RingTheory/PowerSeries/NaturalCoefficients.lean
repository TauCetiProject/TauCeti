/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subsemiring.Basic
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.Tactic.LinearCombination

/-!
# Natural coefficients of power series

Power series whose coefficients are all natural-number casts form a subsemiring: the range
of `PowerSeries.map (Nat.castRingHom R)`. This coefficientwise criterion is preserved by
semiring operations and valid substitution. If `C * (1 - B) = A`, natural coefficients of
`A` and `B` and a nilpotent constant coefficient of `B` give natural coefficients of `C`.
Colored Euler factors and finite denominators are developed in `ColoredEuler.lean`.
-/

public section

open PowerSeries
open scoped BigOperators

namespace PowerSeries

noncomputable section

/-- Every coefficient of a power series is the cast of a natural number. -/
def HasNaturalCoefficients {R : Type*} [Semiring R] (F : PowerSeries R) : Prop :=
  F ∈ (PowerSeries.map (Nat.castRingHom R)).rangeS

/-- Membership in `HasNaturalCoefficients` is witnessed by a power series over `ℕ`. -/
theorem hasNaturalCoefficients_iff {R : Type*} [Semiring R] (F : PowerSeries R) :
    HasNaturalCoefficients F ↔
      ∃ G : PowerSeries ℕ, G.map (Nat.castRingHom R) = F := by
  exact RingHom.mem_rangeS

/-- A series has natural coefficients iff each coefficient is the cast of a natural number. -/
theorem hasNaturalCoefficients_iff_coeff {R : Type*} [Semiring R] (F : PowerSeries R) :
    HasNaturalCoefficients F ↔ ∀ n : ℕ, ∃ m : ℕ, coeff n F = (m : R) := by
  constructor
  · intro hF
    obtain ⟨G, rfl⟩ := (hasNaturalCoefficients_iff F).mp hF
    intro n
    exact ⟨coeff n G, by simp⟩
  · intro hF
    let a : ℕ → ℕ := fun n ↦ Classical.choose (hF n)
    apply (hasNaturalCoefficients_iff F).mpr
    refine ⟨PowerSeries.mk a, ?_⟩
    ext n
    simpa [a] using (Classical.choose_spec (hF n)).symm

/-- Mapping a series over `ℕ` to a semiring gives natural coefficients. -/
@[simp]
theorem hasNaturalCoefficients_map_nat {R : Type*} [Semiring R] (F : PowerSeries ℕ) :
    HasNaturalCoefficients (F.map (Nat.castRingHom R)) := by
  exact RingHom.mem_rangeS_self (PowerSeries.map (Nat.castRingHom R)) F

/-- The constant series one has natural coefficients. -/
@[simp]
theorem hasNaturalCoefficients_one {R : Type*} [Semiring R] :
    HasNaturalCoefficients (1 : PowerSeries R) := by
  exact (PowerSeries.map (Nat.castRingHom R)).rangeS.one_mem

/-- The zero series has natural coefficients. -/
@[simp]
theorem hasNaturalCoefficients_zero {R : Type*} [Semiring R] :
    HasNaturalCoefficients (0 : PowerSeries R) := by
  exact (PowerSeries.map (Nat.castRingHom R)).rangeS.zero_mem

/-- The indeterminate has natural coefficients. -/
@[simp]
theorem hasNaturalCoefficients_X {R : Type*} [Semiring R] :
    HasNaturalCoefficients (X : PowerSeries R) := by
  simpa using hasNaturalCoefficients_map_nat (X : PowerSeries ℕ)

/-- Every natural-number constant series has natural coefficients. -/
@[simp]
theorem hasNaturalCoefficients_natCast {R : Type*} [Semiring R] (n : ℕ) :
    HasNaturalCoefficients (n : PowerSeries R) := by
  simpa using hasNaturalCoefficients_map_nat (n : PowerSeries ℕ)

/-- Numeric literal series have natural coefficients. -/
@[simp]
theorem hasNaturalCoefficients_ofNat {R : Type*} [Semiring R] (n : ℕ) [n.AtLeastTwo] :
    HasNaturalCoefficients (ofNat(n) : PowerSeries R) := by
  simpa only [Nat.cast_ofNat] using
    hasNaturalCoefficients_natCast (R := R) (ofNat(n) : ℕ)

/-- Coefficient change along a semiring homomorphism preserves natural coefficients. -/
theorem HasNaturalCoefficients.map {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) {F : PowerSeries R} (hF : HasNaturalCoefficients F) :
    HasNaturalCoefficients (F.map f) := by
  obtain ⟨G, rfl⟩ := (hasNaturalCoefficients_iff F).mp hF
  apply (hasNaturalCoefficients_iff _).mpr
  refine ⟨G, ?_⟩
  have hcomp : f.comp (Nat.castRingHom R) = Nat.castRingHom S := Subsingleton.elim _ _
  rw [← RingHom.comp_apply, ← PowerSeries.map_comp, hcomp]

/-- A finite sum of series with natural coefficients again has natural coefficients. -/
theorem HasNaturalCoefficients.sum {R : Type*} [Semiring R] {ι : Type*}
    {s : Finset ι} {F : ι → PowerSeries R} (hF : ∀ i ∈ s, HasNaturalCoefficients (F i)) :
    HasNaturalCoefficients (∑ i ∈ s, F i) := by
  exact (PowerSeries.map (Nat.castRingHom R)).rangeS.sum_mem hF

/-- A sum of two series with natural coefficients again has natural coefficients. -/
theorem HasNaturalCoefficients.add {R : Type*} [Semiring R] {F G : PowerSeries R}
    (hF : HasNaturalCoefficients F) (hG : HasNaturalCoefficients G) :
    HasNaturalCoefficients (F + G) := by
  exact (PowerSeries.map (Nat.castRingHom R)).rangeS.add_mem hF hG

/-- A product of two series with natural coefficients again has natural coefficients. -/
theorem HasNaturalCoefficients.mul {R : Type*} [Semiring R] {F G : PowerSeries R}
    (hF : HasNaturalCoefficients F) (hG : HasNaturalCoefficients G) :
    HasNaturalCoefficients (F * G) := by
  exact (PowerSeries.map (Nat.castRingHom R)).rangeS.mul_mem hF hG

/-- Natural coefficients are preserved by natural powers. -/
theorem HasNaturalCoefficients.pow {R : Type*} [Semiring R] {F : PowerSeries R}
    (hF : HasNaturalCoefficients F) (n : ℕ) : HasNaturalCoefficients (F ^ n) := by
  exact (PowerSeries.map (Nat.castRingHom R)).rangeS.pow_mem hF n

/-- A finite product of naturally coefficiented series has natural coefficients. -/
theorem HasNaturalCoefficients.prod {R : Type*} [CommSemiring R] {ι : Type*}
    {s : Finset ι} {F : ι → PowerSeries R} (hF : ∀ i ∈ s, HasNaturalCoefficients (F i)) :
    HasNaturalCoefficients (∏ i ∈ s, F i) := by
  exact (PowerSeries.map (Nat.castRingHom R)).rangeS.prod_mem hF

/-- Each coefficient of a series with natural coefficients is a natural-number cast. -/
theorem HasNaturalCoefficients.coeff {R : Type*} [Semiring R] {F : PowerSeries R}
    (hF : HasNaturalCoefficients F)
    (n : ℕ) : ∃ m : ℕ, coeff n F = (m : R) := by
  exact (hasNaturalCoefficients_iff_coeff F).mp hF n


/-- Substitution of a naturally coefficiented series into another such series preserves
natural coefficients whenever the substitution is defined. -/
theorem HasNaturalCoefficients.subst {R : Type*} [CommRing R]
    {F G : PowerSeries R} (hF : HasNaturalCoefficients F) (hG : HasNaturalCoefficients G)
    (hsubst : PowerSeries.HasSubst G) : HasNaturalCoefficients (F.subst G) := by
  apply (hasNaturalCoefficients_iff_coeff _).2
  intro n
  have hf := PowerSeries.coeff_subst_finite' hsubst F n
  let a : ℕ → ℕ := fun d ↦ Classical.choose (hF.coeff d)
  let b : ℕ → ℕ := fun d ↦ Classical.choose ((hG.pow d).coeff n)
  have ha (d : ℕ) : PowerSeries.coeff d F = (a d : R) := Classical.choose_spec (hF.coeff d)
  have hb (d : ℕ) : PowerSeries.coeff n (G ^ d) = (b d : R) :=
    Classical.choose_spec ((hG.pow d).coeff n)
  refine ⟨∑ d ∈ hf.toFinset, a d * b d, ?_⟩
  rw [PowerSeries.coeff_subst' hsubst, finsum_eq_sum _ hf]
  push_cast
  exact Finset.sum_congr rfl fun d _ ↦ by rw [smul_eq_mul, ha, hb]



end

end PowerSeries

namespace PowerSeries

noncomputable section

/-- If `C * (1 - B) = A`, natural coefficients of `A` and `B`, together with a nilpotent
constant coefficient of `B`, imply natural coefficients of `C`. -/
theorem hasNaturalCoefficients_of_mul_one_sub_eq {R : Type*} [CommRing R]
    {A B C : PowerSeries R} (hA : HasNaturalCoefficients A) (hB : HasNaturalCoefficients B)
    (hsubst : PowerSeries.HasSubst B) (hC : C * (1 - B) = A) :
    HasNaturalCoefficients C := by
  let G : PowerSeries R := (PowerSeries.mk (1 : ℕ → R)).subst B
  have hgeom : G * (1 - B) = 1 := by
    dsimp [G]
    rw [← PowerSeries.coe_substAlgHom hsubst]
    have h := congrArg (PowerSeries.substAlgHom hsubst)
      (PowerSeries.mk_one_mul_one_sub_eq_one R)
    simpa [PowerSeries.substAlgHom_X] using h
  have hones : HasNaturalCoefficients (PowerSeries.mk (1 : ℕ → R)) := by
    apply (hasNaturalCoefficients_iff_coeff _).2
    intro n
    exact ⟨1, by simp⟩
  have hG : HasNaturalCoefficients G := hones.subst hB hsubst
  have hCeq : C = A * G := by
    linear_combination G * hC - C * hgeom
  rw [hCeq]
  exact hA.mul hG

end

end PowerSeries
