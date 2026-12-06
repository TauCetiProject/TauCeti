/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Basic

/-!
# The Hall-primary image of corestriction

When a subgroup's order and index are coprime, the image of its positive-degree homology is
the part of the ambient homology killed by powers of the subgroup order. The proof of
`Subgroup.mem_range_groupHomology_map_subtype_iff_exists_pow_nsmul_eq_zero` uses annihilation
by the group order and the formula for corestriction after transfer (Löh, *Group Cohomology*,
Theorem 1.7.15).
-/

public section

universe u

open CategoryTheory TauCeti.groupHomology

namespace Subgroup

variable {R G : Type u} [CommRing R] [Group G]

/-- For a subgroup `S` whose order and index are coprime, a positive-degree homology class lies
in the image of corestriction from `S` if and only if a power of `Nat.card S` kills it.
The coefficients on `S` are obtained by restricting the ambient representation. -/
theorem mem_range_groupHomology_map_subtype_iff_exists_pow_nsmul_eq_zero
    {A : Rep R G} (S : Subgroup G)
    (hS : Nat.Coprime (Nat.card S) S.index) {n : ℕ} {x : groupHomology A (n + 1)} :
    x ∈ LinearMap.range (groupHomology.map S.subtype (𝟙 (Rep.res S.subtype A)) (n + 1)).hom ↔
      ∃ j : ℕ, Nat.card S ^ j • x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨1, ?_⟩
    rw [pow_one, ← map_nsmul]
    have hy : Nat.card S • y = 0 := by
      cases finite_or_infinite S with
      | inl h => exact _root_.groupHomology.natCard_nsmul_eq_zero y
      | inr h => simp only [Nat.card_eq_zero_of_infinite, zero_nsmul]
    rw [hy, map_zero]
  · rintro ⟨j, hj⟩
    -- Modulo the image, the subgroup index and the subgroup-order power both kill the class.
    let I := LinearMap.range (groupHomology.map S.subtype (𝟙 (Rep.res S.subtype A)) (n + 1)).hom
    have hi : S.index • x ∈ I := by
      by_cases h : S.index = 0
      · rw [h, zero_nsmul]
        exact I.zero_mem
      have : S.FiniteIndex := ⟨h⟩
      exact ⟨transfer A S (n + 1) x, transfer_comp_map_subtype_id_apply A S (n + 1) x⟩
    have hjq : Nat.card S ^ j • I.mkQ x = 0 := by
      rw [← map_nsmul, hj, map_zero]
    have hiq : S.index • I.mkQ x = 0 := by
      rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hi
    have hx : I.mkQ x = 0 := (nsmul_eq_zero_iff_of_coprime (hS.pow_left j)).mp ⟨hjq, hiq⟩
    exact (Submodule.Quotient.mk_eq_zero (p := I)).mp hx

end Subgroup
