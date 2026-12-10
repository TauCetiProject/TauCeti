/-
Copyright (c) 2026 The TauCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The TauCeti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.HyperplaneSum

/-!
# Rank-one hyperplane sums on the trivial-character projection

In rank one a zero row contributes just the identity. At a nonzero row the determinant
identifies the hyperplane fixing subgroup with the full unit group of the residue field.
Thus the action on the trivial-character projection is given by the product of the local
character sums, with a factor of `1` at each zero row.

This is the scalar computation behind `New.Rows.hyperplaneSum_apply_eq_zero_of_rank_one` in
`New/OneLift/FalseLifts/PeriodsOfFalseLifts.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh).
For the vanishing result, see `TauCeti.piHyperplaneSum_mul_charIdempotent_one_eq_zero_of_ne_zero`.
-/

public section

open MonoidAlgebra TauCeti.Matrix.GeneralLinearGroup

namespace TauCeti

variable {O r : Type*} [CommRing O] [Fintype r] [DecidableEq r] [Subsingleton r]

/-- At a nonzero row in rank one, the hyperplane sum runs over the entire general linear group. -/
theorem hyperplaneSum_eq_sum_of_subsingleton_of_ne_zero {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] (ψ : Kˣ →* Oˣ) {l : r → K} (hl : l ≠ 0) :
    hyperplaneSum ψ l = ∑ g : GL r K,
      ((ψ⁻¹ (_root_.Matrix.GeneralLinearGroup.det g) : Oˣ) : O) • of O (GL r K) g := by
  have htop : hyperplaneFixingSubgroup l = ⊤ := by
    rw [eq_top_iff]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hl
    intro g _
    refine mem_hyperplaneFixingSubgroup_iff.mpr ⟨fun _ ↦ (g.val i i - 1) / l i, ?_⟩
    ext j k
    obtain rfl := Subsingleton.elim i j
    obtain rfl := Subsingleton.elim i k
    simp [Matrix.vecMulVec_apply, div_mul_cancel₀ _ hi]
  rw [hyperplaneSum_def, subgroupCharSum_eq_sum_of_eq_top _ _ htop]
  simp only [MonoidHom.comp_apply, Units.coeHom_apply]

/-- The augmentation of a rank-one hyperplane sum is `1` at the zero row, and otherwise is
the inverse-character sum over all units. -/
theorem augmentation_hyperplaneSum_of_subsingleton {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] (ψ : Kˣ →* Oˣ) (l : r → K) :
    augmentation O (GL r K) (hyperplaneSum ψ l) =
      if l = 0 then 1 else ∑ u : Kˣ, ((ψ⁻¹ u : Oˣ) : O) := by
  by_cases hl : l = 0
  · simp [hl]
  rw [ite_eq_right hl, hyperplaneSum_eq_sum_of_subsingleton_of_ne_zero ψ hl]
  simp only [map_sum, augmentation_smul, of_apply, augmentation_single, mul_one]
  obtain ⟨i, _⟩ := Function.ne_iff.mp hl
  let d := _root_.Matrix.GeneralLinearGroup.det (n := r) (R := K)
  have hinj : Function.Injective d := by
    intro a b hab
    have he := congrArg Units.val hab
    simp only [d, _root_.Matrix.GeneralLinearGroup.det,
      _root_.Matrix.det_eq_elem_of_subsingleton _ i] at he
    exact Units.ext (funext fun j ↦ funext fun k ↦
      Subsingleton.elim i j ▸ Subsingleton.elim i k ▸ he)
  have hsurj : Function.Surjective d := by
    let := uniqueOfSubsingleton i
    intro u
    exact ⟨_root_.Matrix.GeneralLinearGroup.scalar r u, by
      simp [d, _root_.Matrix.GeneralLinearGroup.det_scalar, Fintype.card_unique]⟩
  exact Fintype.sum_bijective d ⟨hinj, hsurj⟩ _ _ fun _ ↦ rfl

/-- The product of rank-one hyperplane sums acts on the trivial-character idempotent by the
product of the inverse-character sums over the unit groups, using `1` at every zero row. -/
theorem piHyperplaneSum_mul_charIdempotent_one_of_subsingleton
    {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ι → Type*} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    [∀ i, DecidableEq (K i)] (ψ : ∀ i, (K i)ˣ →* Oˣ) (l : ∀ i, r → K i) :
    piHyperplaneSum ψ l * charIdempotent (1 : (∀ i, GL r (K i)) →* Oˣ) =
      (∏ i : ι, if l i = 0 then 1 else ∑ u : (K i)ˣ, ((ψ i)⁻¹ u : O)) •
        charIdempotent (1 : (∀ i, GL r (K i)) →* Oˣ) := by
  rw [piHyperplaneSum_def, mul_charIdempotent_one, augmentation_piTensor]
  simp only [augmentation_hyperplaneSum_of_subsingleton]

end TauCeti
