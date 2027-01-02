/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Cup

/-!
# Koszul generators and the twist relation

Left multiplication by the generator indexed by `i` acts on coefficients
through `γ i`. Right multiplication introduces only the exterior sign.
The square of each generator vanishes even in characteristic two.
-/

public section

noncomputable section

open Finset Function TauCeti.ExteriorAlgebra

namespace TauCeti

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A] [LinearOrder ι]
  (γ : ι → A ≃ₐ[R] A) (hγ : Pairwise (Commute on γ)) [Fintype ι]

/-- The exterior generator in direction `i` with coefficient one. -/
def koszulGenerator (A : Type*) [One A] [Zero A] (i : ι) : Finset ι → A :=
  Pi.single {i} 1

omit [Fintype ι] in
lemma koszulGenerator_apply (i : ι) (S : Finset ι) :
    koszulGenerator A i S = if S = {i} then 1 else 0 :=
  Pi.single_apply _ _ _

omit [Fintype ι] in
lemma koszulGenerator_mem (R A : Type*) [CommRing R] [Ring A] [Algebra R A] (i : ι) :
    koszulGenerator A i ∈ koszulCochains R ι A 1 := by
  rw [mem_koszulCochains]
  intro J hJ
  exact Pi.single_eq_of_ne (fun e ↦ hJ (by rw [e, card_singleton])) _

theorem koszulCup_generator_self (i : ι) :
    koszulCup γ hγ (koszulGenerator A i) (koszulGenerator A i) = 0 := by
  simp [koszulGenerator, koszulCup_single_single]

theorem koszulCup_generator_swap (i j : ι) :
    koszulCup γ hγ (koszulGenerator A i) (koszulGenerator A j) =
      -koszulCup γ hγ (koszulGenerator A j) (koszulGenerator A i) := by
  by_cases h : i = j
  · simp [h, koszulCup_generator_self]
  have he := koszulCupSign_singleton_swap (i := i) (S := {j}) (by simpa)
  rw [card_singleton, pow_one, neg_one_mul] at he
  simp only [koszulGenerator, koszulCup_single_single, disjoint_singleton_left, mem_singleton,
    h, Ne.symm h, not_false_eq_true, ite_true, map_one, one_mul, he, Units.neg_smul,
    union_comm ({i} : Finset ι)]

theorem koszulCup_generator_scalar (i : ι) (a : A) :
    koszulCup γ hγ (koszulGenerator A i) (Pi.single ∅ a) =
      koszulCup γ hγ (Pi.single ∅ (γ i a)) (koszulGenerator A i) := by
  simp [koszulGenerator, koszulCup_single_single]

private lemma sum_insert_single (i : ι) (f : Finset ι → A) (J : Finset ι) :
    (∑ S : Finset ι, if i ∉ S then (Pi.single (insert i S) (f S) : Finset ι → A) else 0) J =
      if i ∈ J then f (J.erase i) else 0 := by
  rw [Finset.sum_apply (M := fun _ : Finset ι ↦ A) J, sum_eq_single (J.erase i)]
  · by_cases h : i ∈ J
    · simp [h, insert_erase h]
    · simp [h]
  · intro S _ hS
    split
    · rename_i hi
      exact Pi.single_eq_of_ne (fun e ↦ hS (by rw [e, erase_insert hi])) _
    · rfl
  · simp

lemma koszulCup_generator_left (i : ι) (a : Finset ι → A) (J : Finset ι) :
    koszulCup γ hγ (koszulGenerator A i) a J =
      if i ∈ J then basisEraseSign i J • γ i (a (J.erase i)) else 0 := by
  conv_lhs => rw [← univ_sum_single a]
  rw [map_sum]
  simp only [koszulGenerator, koszulCup_single_single, disjoint_singleton_left,
    koszulCupSign_singleton_left, singleton_union, koszulAction_singleton, one_mul,
    ← Pi.single_smul']
  rw [sum_insert_single i (fun S ↦ basisEraseSign i S • γ i (a S))]
  simp [basisEraseSign_eq_neg_one_pow_card_filter_lt, filter_erase]

lemma koszulCup_generator_right (i : ι) {p : ℕ} {a : Finset ι → A}
    (ha : a ∈ koszulCochains R ι A p) (J : Finset ι) :
    ((-1 : ℤˣ) ^ p • koszulCup γ hγ a (koszulGenerator A i)) J =
      if i ∈ J then basisEraseSign i J • a (J.erase i) else 0 := by
  have h : (-1 : ℤˣ) ^ p • koszulCup γ hγ a (koszulGenerator A i) =
      ∑ S : Finset ι, if i ∉ S then
        (Pi.single (insert i S) (basisEraseSign i S • a S) : Finset ι → A) else 0 := by
    conv_lhs => rw [← univ_sum_single a]
    rw [map_sum, LinearMap.sum_apply, Finset.smul_sum]
    refine sum_congr rfl fun S _ ↦ ?_
    by_cases hi : i ∈ S
    · simp [koszulGenerator, koszulCup_single_single, hi]
    by_cases hs : S.card = p
    · have he := koszulCupSign_singleton_swap hi
      rw [hs, koszulCupSign_singleton_left] at he
      simp only [koszulGenerator, koszulCup_single_single, disjoint_singleton_right, hi,
        not_false_eq_true, ite_true, map_one, mul_one, smul_smul, ← he, Pi.single_smul',
        union_singleton]
    · simp [mem_koszulCochains.mp ha S hs]
  rw [h, sum_insert_single i (fun S ↦ basisEraseSign i S • a S)]
  simp [basisEraseSign_eq_neg_one_pow_card_filter_lt, filter_erase]

end TauCeti
