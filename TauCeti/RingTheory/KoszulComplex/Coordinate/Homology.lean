/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Coordinate.Sequence

/-!
# Exactness for coordinates with division

After all coordinates have been visited, the composite substitution kills each
positive-degree basis product. In degree zero its kernel is the equation ideal.
These statements allow both repeated coordinates and an empty family.
-/

public section

noncomputable section

namespace TauCeti.koszulComplex.CoordinateDivision

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {b : Module.Basis ι R M} {φ : Module.Dual R M}
  (p : ∀ i, CoordinateDivision b φ i)

private theorem projectList_basis_eq_zero [LinearOrder ι] {n : ℕ}
    (s : Set.powersetCard ι n) (l : List ι) (h : ∃ i ∈ l, i ∈ s.val) :
    projectList p n l (b.exteriorPower n s) = 0 := by
  induction l with
  | nil => simp at h
  | cons i l ih =>
    rw [projectList_cons]
    by_cases hi : i ∈ s.val
    · rw [(p i).project_basis_of_mem hi, map_zero]
    · rw [(p i).project_basis_of_notMem hi]
      obtain ⟨j, hj, hj'⟩ := h
      exact ih ⟨j, (List.mem_cons.mp hj).resolve_left (fun he ↦ hi (he ▸ hj')), hj'⟩

/-- Every exterior basis product of positive degree has a factor erased by the list. -/
theorem projectList_eq_zero (l : List ι) (hl : ∀ i, i ∈ l) (n : ℕ)
    (x : ⋀[R]^(n + 1) M) : projectList p (n + 1) l x = 0 := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  rw [← (b.exteriorPower (n + 1)).linearCombination_repr x, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum]
  apply Finset.sum_eq_zero
  intro s _
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < s.val.card by rw [s.property]; simp)
  rw [projectList_smul, projectList_basis_eq_zero p s l ⟨i, hl i, hi⟩, smul_zero]

/-- The homotopy gives a primitive for every positive-degree cycle. -/
theorem differential_homotopyList_of_cycle (l : List ι) (hl : ∀ i, i ∈ l) (n : ℕ)
    {x : ⋀[R]^(n + 1) M} (hx : koszulDifferential φ n x = 0) :
    koszulDifferential φ (n + 1) (homotopyList p (n + 1) l x) = x := by
  simpa only [hx, map_zero, zero_add, projectList_eq_zero p l hl, sub_zero]
    using homotopyList_identity p n l x

include p in
/-- Division in finitely many coordinates implies positive-degree exactness. -/
theorem exactAt_succ [Finite ι] (n : ℕ) : (koszulComplex φ).ExactAt (n + 1) := by
  let _ := Fintype.ofFinite ι
  rw [exactAt_succ_iff]
  intro x
  constructor
  · intro hx
    exact ⟨_, differential_homotopyList_of_cycle p Finset.univ.toList (by simp) n hx⟩
  · rintro ⟨y, rfl⟩
    exact koszulDifferential_koszulDifferential φ n y

/-- The coefficient lost under any list of substitutions belongs to the equation ideal. -/
theorem sub_restrictList_mem_range (l : List ι) (r : R) :
    r - restrictList p l r ∈ LinearMap.range φ := by
  let x := (exteriorPower.zeroEquiv R M).symm r
  refine ⟨exteriorPower.oneEquiv R M (homotopyList p 0 l x), ?_⟩
  rw [← zeroEquiv_koszulDifferential_zero, differential_homotopyList_zero, map_sub,
    zeroEquiv_projectList]
  simp [x]

/-- The kernel of substitution at all coordinates is precisely the equation ideal. -/
theorem range_eq_ker_restrictList (l : List ι) (hl : ∀ i, i ∈ l) :
    LinearMap.range φ = RingHom.ker (restrictList p l) := by
  ext r
  rw [RingHom.mem_ker]
  constructor
  · rintro ⟨m, rfl⟩
    let x := (exteriorPower.oneEquiv R M).symm m
    have h : φ m = exteriorPower.zeroEquiv R M (koszulDifferential φ 0 x) := by
      simp [x]
    rw [h, ← zeroEquiv_projectList, ← differential_projectList,
      projectList_eq_zero p l hl, map_zero, map_zero]
  · intro hr
    simpa only [hr, sub_zero] using sub_restrictList_mem_range p l r

end TauCeti.koszulComplex.CoordinateDivision
