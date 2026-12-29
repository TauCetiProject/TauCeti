/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Coordinate.Sequence

/-!
# Exactness for coordinates with division

Coordinate division gives positive-degree exactness for any basis. Each element
has a finite expansion, and a list meeting every product in it eliminates that
element. For a list containing every index the kernel of the composite
substitution is the equation ideal when coefficient differences are divisible
by the corresponding equations. The list may repeat indices, and the family
may be empty.
-/

public section

noncomputable section

namespace TauCeti.koszulComplex.CoordinateProjection

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {b : Module.Basis ι R M} {φ : Module.Dual R M}
  (p : ∀ i, CoordinateProjection b φ i)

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

/-- It suffices for the list to meet every basis product in the support. -/
theorem projectList_eq_zero_of_support [LinearOrder ι] {n : ℕ} (l : List ι)
    (x : ⋀[R]^n M)
    (hl : ∀ s ∈ ((b.exteriorPower n).repr x).support, ∃ i ∈ l, i ∈ s.val) :
    projectList p n l x = 0 := by
  rw [← (b.exteriorPower n).linearCombination_repr x, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum]
  apply Finset.sum_eq_zero
  intro s hs
  rw [projectList_smul, projectList_basis_eq_zero p s l (hl s hs), smul_zero]

/-- A finite list kills any given positive-degree element, with no bound on the basis. -/
theorem exists_projectList_eq_zero (n : ℕ) (x : ⋀[R]^(n + 1) M) :
    ∃ l : List ι, projectList p (n + 1) l x = 0 := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let t := ((b.exteriorPower (n + 1)).repr x).support
  refine ⟨(t.biUnion fun s ↦ s.val).toList, projectList_eq_zero_of_support p _ x ?_⟩
  intro s hs
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < s.val.card by rw [s.property]; simp)
  exact ⟨i, Finset.mem_toList.mpr (Finset.mem_biUnion.mpr ⟨s, hs, hi⟩), hi⟩

/-- If the list contains every index, the composite projection vanishes in positive degrees. -/
theorem projectList_eq_zero (l : List ι) (hl : ∀ i, i ∈ l) (n : ℕ)
    (x : ⋀[R]^(n + 1) M) : projectList p (n + 1) l x = 0 := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  apply projectList_eq_zero_of_support p
  intro s _
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < s.val.card by rw [s.property]; simp)
  exact ⟨i, hl i, hi⟩

variable (hdvd : ∀ i r, φ (b i) ∣ r - (p i).subst r)

include hdvd in
/-- Divisibility of the individual differences puts their sum in the equation ideal. -/
theorem sub_restrictList_mem_range (l : List ι) (r : R) :
    r - restrictList p l r ∈ LinearMap.range φ := by
  induction l generalizing r with
  | nil => simp
  | cons i l ih =>
    obtain ⟨q, hq⟩ := hdvd i r
    rw [restrictList_cons, ← sub_add_sub_cancel r ((p i).subst r), hq]
    exact Submodule.add_mem _ ⟨q • b i, by rw [map_smul, smul_eq_mul, mul_comm]⟩ (ih _)

include hdvd in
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
    rw [h, ← zeroEquiv_projectList, ← koszulDifferential_projectList,
      projectList_eq_zero p l hl, map_zero, map_zero]
  · intro hr
    simpa only [hr, sub_zero] using sub_restrictList_mem_range p hdvd l r

end TauCeti.koszulComplex.CoordinateProjection

namespace TauCeti.koszulComplex.CoordinateDivision

open CoordinateProjection

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {b : Module.Basis ι R M} {φ : Module.Dual R M}
  (p : ∀ i, CoordinateDivision b φ i)

/-- The homotopy gives a primitive for every positive-degree cycle. -/
theorem koszulDifferential_homotopyList_of_cycle (l : List ι) (hl : ∀ i, i ∈ l) (n : ℕ)
    {x : ⋀[R]^(n + 1) M} (hx : koszulDifferential φ n x = 0) :
    koszulDifferential φ (n + 1) (homotopyList p (n + 1) l x) = x := by
  simpa only [hx, map_zero, zero_add, projectList_eq_zero (projections p) l hl, sub_zero]
    using homotopyList_koszulDifferential_add p n l x

include p in
/-- Coordinate division implies positive-degree exactness for an arbitrary basis. -/
theorem exactAt_succ (n : ℕ) : (koszulComplex φ).ExactAt (n + 1) := by
  rw [exactAt_succ_iff]
  intro x
  constructor
  · intro hx
    obtain ⟨l, hl⟩ := exists_projectList_eq_zero (projections p) n x
    refine ⟨homotopyList p (n + 1) l x, ?_⟩
    simpa only [hx, map_zero, zero_add, hl, sub_zero] using
      homotopyList_koszulDifferential_add p n l x
  · rintro ⟨y, rfl⟩
    exact koszulDifferential_koszulDifferential φ n y

end TauCeti.koszulComplex.CoordinateDivision
