/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Commuting
public import TauCeti.RingTheory.KoszulComplex.CupSign

/-!
# Twisted products of Koszul cochains

For commuting automorphisms of an algebra, possibly noncommutative, multiply
exterior monomials by the shuffle sign and let the left indices act on the
right coefficient. Repeated indices give zero in all characteristics.
-/

public section

noncomputable section

open Finset Function

namespace TauCeti

open TauCeti.ExteriorAlgebra

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A]
  (γ : ι → A ≃ₐ[R] A) (hγ : Pairwise (Commute on γ))

/-- The automorphism indexed by a finite set of directions. -/
def koszulAction (S : Finset ι) : A ≃ₐ[R] A :=
  S.noncommProd γ (hγ.set_pairwise _)

@[simp]
lemma koszulAction_empty : koszulAction γ hγ ∅ = 1 :=
  noncommProd_empty γ _

@[simp]
lemma koszulAction_singleton (i : ι) : koszulAction γ hγ {i} = γ i :=
  noncommProd_singleton _ _

variable [LinearOrder ι]

lemma koszulAction_union {S T : Finset ι} (h : Disjoint S T) :
    koszulAction γ hγ (S ∪ T) = koszulAction γ hγ S * koszulAction γ hγ T :=
  noncommProd_union_of_disjoint h γ _

variable [Fintype ι]

/-- The twisted cup product on the underlying Koszul cochains. -/
def koszulCup : (Finset ι → A) →ₗ[R] (Finset ι → A) →ₗ[R] (Finset ι → A) :=
  ∑ S : Finset ι, ∑ T : Finset ι, if Disjoint S T then
    koszulCupSign S T • (((LinearMap.mul R A).compl₁₂ (LinearMap.proj S)
      ((koszulAction γ hγ S).toLinearMap ∘ₗ LinearMap.proj T)).compr₂
        (LinearMap.single R (fun _ : Finset ι ↦ A) (S ∪ T)))
    else 0

theorem koszulCup_apply (a b : Finset ι → A) :
    koszulCup γ hγ a b = ∑ S : Finset ι, ∑ T : Finset ι, if Disjoint S T then
      koszulCupSign S T • Pi.single (S ∪ T) (a S * koszulAction γ hγ S (b T)) else 0 := by
  simp only [koszulCup, LinearMap.sum_apply]
  refine sum_congr rfl fun S _ ↦ sum_congr rfl fun T _ ↦ ?_
  split <;> rfl

theorem koszulCup_single_single (S T : Finset ι) (a b : A) :
    koszulCup γ hγ (Pi.single S a) (Pi.single T b) =
      if Disjoint S T then
        koszulCupSign S T • Pi.single (S ∪ T) (a * koszulAction γ hγ S b) else 0 := by
  rw [koszulCup_apply, sum_eq_single S, sum_eq_single T]
  · simp
  · intro U _ hU
    simp [Pi.single_eq_of_ne hU]
  · simp
  · intro U _ hU
    simp [Pi.single_eq_of_ne hU]
  · simp

theorem koszulCup_unit_left (a : Finset ι → A) :
    koszulCup γ hγ (Pi.single ∅ 1) a = a := by
  conv_lhs => arg 2; rw [← univ_sum_single a]
  rw [map_sum]
  simp [koszulCup_single_single, univ_sum_single]

theorem koszulCup_unit_right (a : Finset ι → A) :
    koszulCup γ hγ a (Pi.single ∅ 1) = a := by
  conv_lhs => arg 1; arg 2; rw [← univ_sum_single a]
  rw [map_sum, LinearMap.sum_apply]
  simp [koszulCup_single_single, univ_sum_single]

lemma koszulCup_units_smul_left (u : ℤˣ) (a b : Finset ι → A) :
    koszulCup γ hγ (u • a) b = u • koszulCup γ hγ a b := by
  simp only [Units.smul_def, map_zsmul, LinearMap.smul_apply]

lemma koszulCup_units_smul_right (u : ℤˣ) (a b : Finset ι → A) :
    koszulCup γ hγ a (u • b) = u • koszulCup γ hγ a b := by
  simp only [Units.smul_def, map_zsmul]

private theorem koszulCup_assoc_single (S T U : Finset ι) (a b c : A) :
    koszulCup γ hγ (koszulCup γ hγ (Pi.single S a) (Pi.single T b)) (Pi.single U c) =
      koszulCup γ hγ (Pi.single S a) (koszulCup γ hγ (Pi.single T b) (Pi.single U c)) := by
  by_cases h : Disjoint S T
  · by_cases k : Disjoint T U
    · by_cases l : Disjoint S U
      · simp only [koszulCup_single_single, h, k, ite_true, koszulCup_units_smul_left,
          koszulCup_units_smul_right, disjoint_union_left, disjoint_union_right, l,
          and_self, smul_smul, koszulCupSign_cocycle h k, koszulAction_union γ hγ h,
          AlgEquiv.mul_apply, map_mul, mul_assoc, union_assoc]
      · simp [koszulCup_single_single, h, k, l]
    · simp [koszulCup_single_single, h, k]
  · by_cases k : Disjoint T U <;>
      simp [koszulCup_single_single, h, k]

theorem koszulCup_assoc (a b c : Finset ι → A) :
    koszulCup γ hγ (koszulCup γ hγ a b) c = koszulCup γ hγ a (koszulCup γ hγ b c) := by
  rw [← univ_sum_single a, ← univ_sum_single b, ← univ_sum_single c]
  simp only [map_sum, LinearMap.sum_apply, koszulCup_assoc_single]

theorem koszulCup_mem {p q : ℕ} {a b : Finset ι → A}
    (ha : a ∈ koszulCochains R ι A p) (hb : b ∈ koszulCochains R ι A q) :
    koszulCup γ hγ a b ∈ koszulCochains R ι A (p + q) := by
  rw [koszulCup_apply]
  refine Submodule.sum_mem _ fun S _ ↦ Submodule.sum_mem _ fun T _ ↦ ?_
  split
  · rename_i h
    by_cases hs : S.card = p
    · by_cases ht : T.card = q
      · rw [mem_koszulCochains]
        intro J hJ
        have hj : J ≠ S ∪ T := fun he ↦ hJ (by rw [he, card_union_of_disjoint h, hs, ht])
        simp [Pi.single_eq_of_ne hj]
      · simp [(mem_koszulCochains.mp hb) T ht]
    · simp [(mem_koszulCochains.mp ha) S hs]
  · exact Submodule.zero_mem _

end TauCeti
