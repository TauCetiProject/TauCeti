/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Commuting

/-!
# Exactness of Koszul cochains by successive integration

Suppose each operator is surjective on the joint kernel of any set of
other operators. Then every positive-degree Koszul cocycle is exact.
The proof kills contractions one at a time and does not require
compatible linear splittings of the surjections.
-/

public section

namespace TauCeti

open Finset

variable {ι R M : Type*} [LinearOrder ι] [Ring R] [AddCommGroup M] [Module R M]
  (D : ι → Module.End R M) {q : ℕ}

variable (R) in
theorem koszulCochainContraction_eq_zero_iff (i : ι) (ω : Finset ι → M) :
    koszulCochainContraction R i ω = 0 ↔ ∀ J, i ∈ J → ω J = 0 := by
  constructor
  · intro h J hi
    have e := congrFun h (J.erase i)
    rw [koszulCochainContraction_apply, ite_eq_right (notMem_erase _ _), insert_erase hi] at e
    exact (smul_eq_zero_iff_eq _).mp e
  · intro h
    funext J
    simp [h]

private theorem contract_d_of_zero (i : ι) {β : Finset ι → M}
    (h : koszulCochainContraction R i β = 0) :
    koszulCochainContraction R i (koszulCochainDifferential D β) = D i ∘ β := by
  simpa only [h, map_zero, zero_add] using
    koszulCochainDifferential_koszulCochainContraction_add D i β

variable (hs : ∀ (S : Finset ι) (i : ι), i ∉ S → ∀ x : M, (∀ j ∈ S, D j x = 0) →
    ∃ y, D i y = x ∧ ∀ j ∈ S, D j y = 0)

include hs in
private theorem kill_next (S : Finset ι) (i : ι) (hi : i ∉ S)
    {ω : Finset ι → M} (hω : ω ∈ koszulCocycles D (q + 1))
    (hz : ∀ j ∈ S, koszulCochainContraction R j ω = 0) :
    ∃ β ∈ koszulCochains R ι M q, ∀ j ∈ insert i S,
      koszulCochainContraction R j (ω - koszulCochainDifferential D β) = 0 := by
  rw [mem_koszulCocycles] at hω
  let α := koszulCochainContraction R i ω
  have hz' (j : ι) (hj : j ∈ S) : D j ∘ ω = 0 := by
    rw [← koszulCochainDifferential_koszulCochainContraction_of_eq_zero D j hω.2,
      hz j hj, map_zero]
  have lift (J : Finset ι) :
      ∃ y, D i y = α J ∧ (∀ j ∈ S, D j y = 0) ∧ (α J = 0 → y = 0) := by
    by_cases e : α J = 0
    · exact ⟨0, by simp [e]⟩
    have ha (j : ι) (hj : j ∈ S) : D j (α J) = 0 := by
      have h := koszulCochainContraction_comp i (D j) ω
      rw [hz' j hj, map_zero] at h
      exact congrFun h.symm J
    obtain ⟨y, hy, hy'⟩ := hs S i hi (α J) ha
    exact ⟨y, hy, hy', fun h ↦ (e h).elim⟩
  choose β hβ hb h0 using lift
  have ha : α ∈ koszulCochains R ι M q := koszulCochainContraction_mem_koszulCochains i hω.1
  refine ⟨β, mem_koszulCochains.mpr fun J h ↦ h0 J (mem_koszulCochains.mp ha J h), ?_⟩
  intro j hj
  have h : koszulCochainContraction R j β = 0 := by
    refine (koszulCochainContraction_eq_zero_iff R j β).mpr fun J hJ ↦ h0 J ?_
    rcases mem_insert.mp hj with rfl | hj
    · exact koszulCochainContraction_apply_of_mem hJ ω
    · have he := (koszulCochainContraction_eq_zero_iff R j ω).mp (hz j hj)
      simp [α, he _ (mem_insert_of_mem hJ)]
  rw [map_sub, contract_d_of_zero D j h, sub_eq_zero]
  rcases mem_insert.mp hj with rfl | hj
  · exact (funext hβ).symm
  · rw [hz j hj]
    exact (funext fun J ↦ hb J j hj).symm

include hs in
theorem koszulCoboundaries_eq_cocycles_of_surjective [Finite ι]
    (hD : Pairwise fun i j ↦ Commute (D i) (D j)) (q : ℕ) :
    koszulCoboundaries D (q + 1) = koszulCocycles D (q + 1) := by
  refine le_antisymm (koszulCoboundaries_le_koszulCocycles D hD _) ?_
  intro ω hω
  have step (S : Finset ι) : ∃ γ ∈ koszulCoboundaries D (q + 1),
      ∀ i ∈ S, koszulCochainContraction R i (ω - γ) = 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, zero_mem _, by simp⟩
    | @insert i S hi ih =>
      obtain ⟨γ, hγ, hz⟩ := ih
      have h := (koszulCocycles D (q + 1)).sub_mem hω
        (koszulCoboundaries_le_koszulCocycles D hD _ hγ)
      obtain ⟨β, hβ, hb⟩ := kill_next D hs S i hi h hz
      refine ⟨γ + koszulCochainDifferential D β, Submodule.add_mem _ hγ
        ((mem_koszulCoboundaries_succ D).mpr ⟨β, hβ, rfl⟩), ?_⟩
      rw [← sub_sub]
      exact hb
  have := Fintype.ofFinite ι
  obtain ⟨γ, hγ, hz⟩ := step univ
  have e : ω - γ = 0 := by
    funext J
    by_cases he : J = ∅
    · have h := (koszulCochains R ι M (q + 1)).sub_mem ((mem_koszulCocycles D).mp hω).1
        (koszulCoboundaries_le_koszulCochains D _ hγ)
      exact mem_koszulCochains.mp h J (by simp [he])
    · obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.mp he
      exact (koszulCochainContraction_eq_zero_iff R i _).mp (hz i (mem_univ i)) J hi
  rwa [sub_eq_zero.mp e]

end TauCeti
