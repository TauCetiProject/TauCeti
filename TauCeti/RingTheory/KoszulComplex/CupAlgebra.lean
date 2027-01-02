/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.CochainGrading
public import TauCeti.RingTheory.KoszulComplex.CupDifferential
public import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The graded algebra of twisted Koszul cochains

The underlying module is the module of cochains, with the twisted cup
product in place of pointwise multiplication. The grading is by exterior
degree, using the same submodules as the integer-indexed cochain complex.
-/

public section

noncomputable section

open Finset Function

namespace TauCeti

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A]
  (γ : ι → A ≃ₐ[R] A) (hγ : Pairwise (Commute on γ))

/-- Cochains with the twisted Koszul multiplication. -/
@[expose]
def KoszulCupAlgebra (_ : Pairwise (Commute on γ)) := Finset ι → A

namespace KoszulCupAlgebra

instance : AddCommGroup (KoszulCupAlgebra γ hγ) :=
  inferInstanceAs (AddCommGroup (Finset ι → A))

instance : Module R (KoszulCupAlgebra γ hγ) :=
  inferInstanceAs (Module R (Finset ι → A))

/-- Forget the multiplication and read the underlying Koszul cochain. -/
def cochain : KoszulCupAlgebra γ hγ ≃ₗ[R] (Finset ι → A) := LinearEquiv.refl R _

variable [LinearOrder ι] [Fintype ι]

instance : Ring (KoszulCupAlgebra γ hγ) where
  mul a b := koszulCup γ hγ a b
  one := Pi.single ∅ 1
  mul_assoc := koszulCup_assoc γ hγ
  one_mul := koszulCup_unit_left γ hγ
  mul_one := koszulCup_unit_right γ hγ
  left_distrib a b c := map_add (koszulCup γ hγ a) b c
  right_distrib a b c := LinearMap.congr_fun (map_add (koszulCup γ hγ) a b) c
  mul_zero a := map_zero (koszulCup γ hγ a)
  zero_mul a := LinearMap.congr_fun (map_zero (koszulCup γ hγ)) a

instance : Algebra R (KoszulCupAlgebra γ hγ) :=
  Algebra.ofModule (fun r a b ↦ LinearMap.congr_fun (map_smul (koszulCup γ hγ) r a) b)
    (fun r a b ↦ map_smul (koszulCup γ hγ a) r b)

lemma cochain_mul (a b : KoszulCupAlgebra γ hγ) :
    cochain γ hγ (a * b) = koszulCup γ hγ (cochain γ hγ a) (cochain γ hγ b) :=
  (rfl)

lemma cochain_one : cochain γ hγ 1 = Pi.single ∅ 1 :=
  (rfl)

/-- The integer grading of the twisted algebra. -/
@[expose]
def grading : ℤ → Submodule R (KoszulCupAlgebra γ hγ) := koszulCochainsInt R ι A

lemma mem_grading {a : KoszulCupAlgebra γ hγ} {n : ℤ} :
    a ∈ grading γ hγ n ↔ cochain γ hγ a ∈ koszulCochainsInt R ι A n :=
  (Iff.rfl)

instance : GradedAlgebra (grading γ hγ) where
  toDecomposition := (isInternal_koszulCochainsInt R ι A).chooseDecomposition
  one_mem := by
    rw [mem_grading, cochain_one]
    simp
  mul_mem := by
    intro p q a b ha hb
    rw [mem_grading] at ha hb ⊢
    rw [cochain_mul]
    rcases lt_or_ge p 0 with hp | hp
    · rw [koszulCochainsInt_eq_bot hp, Submodule.mem_bot] at ha
      simp [ha]
    rcases lt_or_ge q 0 with hq | hq
    · rw [koszulCochainsInt_eq_bot hq, Submodule.mem_bot] at hb
      simp [hb]
    lift p to ℕ using hp
    lift q to ℕ using hq
    rw [← Nat.cast_add, koszulCochainsInt_natCast]
    rw [koszulCochainsInt_natCast] at ha hb
    exact koszulCup_mem γ hγ ha hb

end KoszulCupAlgebra

end TauCeti
