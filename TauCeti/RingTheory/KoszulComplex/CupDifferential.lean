/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.CupGenerator

/-!
# The Koszul differential as a graded commutator

For commuting automorphisms, the differential associated to the operators
`γ i - 1` is the graded commutator with the sum of the degree-one generators.
In particular the twisted product satisfies the signed Leibniz rule for
the existing Koszul differential.
-/

public section

noncomputable section

open Finset Function TauCeti.ExteriorAlgebra

namespace TauCeti

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A]
  (γ : ι → A ≃ₐ[R] A) (hγ : Pairwise (Commute on γ))

/-- The family of difference operators of a family of automorphisms. -/
def koszulDifference (i : ι) : Module.End R A := (γ i).toLinearMap - LinearMap.id

@[simp]
lemma koszulDifference_apply (i : ι) (a : A) : koszulDifference γ i a = γ i a - a :=
  (rfl)

include hγ in
lemma koszulDifference_commute : Pairwise (Commute on koszulDifference γ) := by
  intro i j hij
  change koszulDifference γ i * koszulDifference γ j =
    koszulDifference γ j * koszulDifference γ i
  ext a
  have h := DFunLike.congr_fun (hγ hij).eq a
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply] at h
  simp only [mul_apply_eq_comp, koszulDifference_apply, map_sub, h]
  abel

variable [LinearOrder ι] [Fintype ι]

omit [Fintype ι] in
lemma koszulCochainDifferential_generator (i : ι) :
    koszulCochainDifferential (koszulDifference γ) (koszulGenerator A i) = 0 := by
  funext J
  rw [koszulCochainDifferential_apply]
  refine sum_eq_zero fun j _ ↦ ?_
  simp only [koszulGenerator_apply]
  split <;> simp

theorem koszulCochainDifferential_eq_commutator {p : ℕ} {a : Finset ι → A}
    (ha : a ∈ koszulCochains R ι A p) :
    koszulCochainDifferential (koszulDifference γ) a =
      ∑ i, (koszulCup γ hγ (koszulGenerator A i) a -
        (-1 : ℤˣ) ^ p • koszulCup γ hγ a (koszulGenerator A i)) := by
  funext J
  rw [koszulCochainDifferential_apply, Finset.sum_apply (M := fun _ : Finset ι ↦ A) J,
    ← sum_subset (subset_univ J) (f := fun i ↦ (koszulCup γ hγ (koszulGenerator A i) a -
      (-1 : ℤˣ) ^ p • koszulCup γ hγ a (koszulGenerator A i)) J)]
  · refine sum_congr rfl fun i hi ↦ ?_
    rw [Pi.sub_apply, koszulCup_generator_left, koszulCup_generator_right γ hγ i ha,
      ite_eq_left hi, ite_eq_left hi, koszulDifference_apply, smul_sub]
  · intro i _ hi
    rw [Pi.sub_apply, koszulCup_generator_left, koszulCup_generator_right γ hγ i ha,
      ite_eq_right hi, ite_eq_right hi, sub_self]

theorem koszulCup_leibniz {p q : ℕ} {a b : Finset ι → A}
    (ha : a ∈ koszulCochains R ι A p) (hb : b ∈ koszulCochains R ι A q) :
    koszulCochainDifferential (koszulDifference γ) (koszulCup γ hγ a b) =
      koszulCup γ hγ (koszulCochainDifferential (koszulDifference γ) a) b +
        (-1 : ℤˣ) ^ p • koszulCup γ hγ a (koszulCochainDifferential (koszulDifference γ) b) := by
  rw [koszulCochainDifferential_eq_commutator γ hγ (koszulCup_mem γ hγ ha hb),
    koszulCochainDifferential_eq_commutator γ hγ ha,
    koszulCochainDifferential_eq_commutator γ hγ hb, map_sum, LinearMap.sum_apply,
    map_sum, Finset.smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [map_sub, LinearMap.sub_apply, koszulCup_units_smul_left,
    koszulCup_units_smul_right, smul_sub, smul_smul, pow_add, koszulCup_assoc]
  abel

lemma koszulCochainDifferential_scalar (a : A) :
    koszulCochainDifferential (koszulDifference γ) (Pi.single ∅ a) =
      ∑ i, koszulCup γ hγ (Pi.single ∅ (γ i a - a)) (koszulGenerator A i) := by
  have ha : Pi.single (∅ : Finset ι) a ∈ koszulCochains R ι A 0 := by
    rw [mem_koszulCochains]
    intro J hJ
    exact Pi.single_eq_of_ne (fun h ↦ hJ (by rw [h, card_empty])) _
  rw [koszulCochainDifferential_eq_commutator γ hγ ha]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [koszulCup_generator_scalar, pow_zero, one_smul, Pi.single_sub, map_sub,
    LinearMap.sub_apply]

end TauCeti
