/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.HyperplaneSubgroup
public import TauCeti.RepresentationTheory.GroupAlgebra.CharIdempotent

/-!
# Determinant-weighted hyperplane sums

For a finite commutative ring `K`, a row `l : r → K` and a character `ψ : Kˣ →* Oˣ`, the invertible
matrices `s = 1 + v l` fix the hyperplane `{x | l ⬝ᵥ x = 0}` pointwise and form the subgroup
`TauCeti.Matrix.GeneralLinearGroup.hyperplaneFixingSubgroup l` of `GL_r(K)`. The **hyperplane
sum** `TauCeti.hyperplaneSum ψ l` is the element `∑_s ψ(det s)⁻¹ s` of `O[GL_r(K)]`.

For finite families `K i`, `l i`, `ψ i`, the product over `i` of the hyperplane sums, pushed to
`O[∏_i GL_r(K i)]` (where the factors commute), is `TauCeti.piHyperplaneSum ψ l`, written as one
sum over the product of the hyperplane-fixing subgroups. It acts on the averaging idempotent `e_1`
of `∏_i GL_r(K i)` by the product of the augmentations `∑_s ψ_i(det s)⁻¹` of the hyperplane sums.
When one row `l i` is unimodular (over a field: nonzero) and `ψ i` is nontrivial, that factor
vanishes, so `piHyperplaneSum ψ l` kills `e_1`.

## Main definitions

* `TauCeti.hyperplaneSum ψ l`: the sum `∑_s ψ(det s)⁻¹ s` over the hyperplane-fixing subgroup
  of `l`.
* `TauCeti.piHyperplaneSum ψ l`: the product over `i` of the hyperplane sums of `(ψ i, l i)` in
  `O[∏_i GL_r(K i)]`.

## Main results

* `TauCeti.lift_one_hyperplaneSum`: the augmentation of a hyperplane sum.
* `TauCeti.piHyperplaneSum_mul_charIdempotent_one`: `piHyperplaneSum ψ l` acts on `e_1` by the
  product of the augmentations.
* `TauCeti.piHyperplaneSum_mul_charIdempotent_one_eq_zero`: it kills `e_1` as soon as one row
  is unimodular with a nontrivial character.
* `TauCeti.piHyperplaneSum_mul_charIdempotent_one_eq_zero_of_ne_zero`: the same over fields, for
  a nonzero row.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC): the hyperplane sums of `New.DescentPair.HyperplaneSumsAnnihilate`
in `grh/src/New/OneLift/FalseLifts/BottomOfTower.lean`, and the rank-one vanishing
`New.Rows.hyperplaneSum_apply_eq_zero_of_rank_one` in
`grh/src/New/OneLift/FalseLifts/PeriodsOfFalseLifts.lean`, generalised from `GL_1` over fields to
`GL_r` over finite commutative rings with a unimodular row.
-/

public section

open MonoidAlgebra TauCeti.Matrix.GeneralLinearGroup

namespace TauCeti

section OnePlace

variable {O K r : Type*} [CommRing O] [CommRing K] [Fintype K] [DecidableEq K] [Fintype r]
  [DecidableEq r]

/-- The **hyperplane sum** `∑_s ψ(det s)⁻¹ s` in `O[GL_r(K)]`, over the invertible matrices
`s = 1 + v l` that fix the hyperplane `{x | l ⬝ᵥ x = 0}` pointwise. -/
noncomputable def hyperplaneSum (ψ : Kˣ →* Oˣ) (l : r → K) : MonoidAlgebra O (GL r K) :=
  subgroupCharSum ((Units.coeHom O).comp (ψ⁻¹.comp _root_.Matrix.GeneralLinearGroup.det))
    (hyperplaneFixingSubgroup l)

/-- The hyperplane sum as the `ψ(det ·)⁻¹`-weighted sum of the elements of the subgroup. -/
theorem hyperplaneSum_def (ψ : Kˣ →* Oˣ) (l : r → K) :
    hyperplaneSum ψ l = ∑ s : hyperplaneFixingSubgroup l,
      (((ψ (_root_.Matrix.GeneralLinearGroup.det (s : GL r K)))⁻¹ : Oˣ) : O) •
        of O (GL r K) s := by
  simp [hyperplaneSum, subgroupCharSum_def]

/-- The augmentation of a hyperplane sum is the scalar sum `∑_s ψ(det s)⁻¹`. -/
theorem lift_one_hyperplaneSum (ψ : Kˣ →* Oˣ) (l : r → K) :
    lift O O (GL r K) ((Units.coeHom O).comp 1) (hyperplaneSum ψ l) =
      ∑ s : hyperplaneFixingSubgroup l,
        (((ψ (_root_.Matrix.GeneralLinearGroup.det (s : GL r K)))⁻¹ : Oˣ) : O) := by
  simp [hyperplaneSum_def]

end OnePlace

variable {ι O r : Type*} [Fintype ι] [DecidableEq ι] [CommRing O] [Fintype r] [DecidableEq r]

/-- The product over `i` of the hyperplane sums of `(ψ i, l i)` in `O[∏_i GL_r(K i)]`, where the
factors pushed from the different `GL_r(K i)` commute, written as one sum over the product of the
hyperplane-fixing subgroups. -/
noncomputable def piHyperplaneSum {K : ι → Type*} [∀ i, CommRing (K i)] [∀ i, Fintype (K i)]
    [∀ i, DecidableEq (K i)] (ψ : ∀ i, (K i)ˣ →* Oˣ) (l : ∀ i, r → K i) :
    MonoidAlgebra O (∀ i, GL r (K i)) :=
  ∑ s : ∀ i, hyperplaneFixingSubgroup (l i),
    (∏ i, (((ψ i (_root_.Matrix.GeneralLinearGroup.det (s i : GL r (K i))))⁻¹ : Oˣ) : O)) •
      of O _ fun i ↦ (s i : GL r (K i))

/-- `piHyperplaneSum ψ l` as a sum over the product of the hyperplane-fixing subgroups. -/
theorem piHyperplaneSum_def {K : ι → Type*} [∀ i, CommRing (K i)] [∀ i, Fintype (K i)]
    [∀ i, DecidableEq (K i)] (ψ : ∀ i, (K i)ˣ →* Oˣ) (l : ∀ i, r → K i) :
    piHyperplaneSum ψ l = ∑ s : ∀ i, hyperplaneFixingSubgroup (l i),
      (∏ i, (((ψ i (_root_.Matrix.GeneralLinearGroup.det (s i : GL r (K i))))⁻¹ : Oˣ) : O)) •
        of O _ fun i ↦ (s i : GL r (K i)) :=
  (rfl)

/-- `piHyperplaneSum ψ l` acts on the averaging idempotent `e_1` of `∏_i GL_r(K i)` by the
product of the augmentations `∑_s ψ_i(det s)⁻¹` of the hyperplane sums. -/
theorem piHyperplaneSum_mul_charIdempotent_one {K : ι → Type*} [∀ i, CommRing (K i)]
    [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)] (ψ : ∀ i, (K i)ˣ →* Oˣ)
    (l : ∀ i, r → K i) :
    piHyperplaneSum ψ l * charIdempotent (1 : (∀ i, GL r (K i)) →* Oˣ) =
      (∏ i, ∑ s : hyperplaneFixingSubgroup (l i),
        (((ψ i (_root_.Matrix.GeneralLinearGroup.det (s : GL r (K i))))⁻¹ : Oˣ) : O)) •
        charIdempotent 1 := by
  rw [mul_charIdempotent, Fintype.prod_sum]
  simp [piHyperplaneSum_def]

/-- **Hyperplane sums kill the averaging idempotent.** If the row `l i` is unimodular and the
character `ψ i` is nontrivial, then `piHyperplaneSum ψ l` kills the averaging idempotent `e_1` of
`∏_j GL_r(K j)`. -/
theorem piHyperplaneSum_mul_charIdempotent_one_eq_zero [IsDomain O] {K : ι → Type*}
    [∀ i, CommRing (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    (ψ : ∀ i, (K i)ˣ →* Oˣ) (l : ∀ i, r → K i) {i : ι}
    (hl : ∃ w : r → K i, l i ⬝ᵥ w = 1) (hψ : ψ i ≠ 1) :
    piHyperplaneSum ψ l * charIdempotent (1 : (∀ j, GL r (K j)) →* Oˣ) = 0 := by
  rw [piHyperplaneSum_mul_charIdempotent_one, Finset.prod_eq_zero (Finset.mem_univ i),
    zero_smul]
  have hψ' : (Units.coeHom O).comp (ψ i)⁻¹ ≠ 1 := fun h ↦ hψ <| MonoidHom.ext fun a ↦ by
    simpa using congr($h a⁻¹)
  simpa using sum_hom_det_hyperplaneFixingSubgroup_eq_zero hl hψ'

/-- **Hyperplane sums kill the averaging idempotent, over fields.** If the row `l i` is nonzero
and the character `ψ i` is nontrivial, then `piHyperplaneSum ψ l` kills the averaging idempotent
`e_1` of `∏_j GL_r(K j)`. -/
theorem piHyperplaneSum_mul_charIdempotent_one_eq_zero_of_ne_zero [IsDomain O] {K : ι → Type*}
    [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    (ψ : ∀ i, (K i)ˣ →* Oˣ) (l : ∀ i, r → K i) {i : ι} (hl : l i ≠ 0) (hψ : ψ i ≠ 1) :
    piHyperplaneSum ψ l * charIdempotent (1 : (∀ j, GL r (K j)) →* Oˣ) = 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hl
  refine piHyperplaneSum_mul_charIdempotent_one_eq_zero ψ l ⟨Pi.single a (l i a)⁻¹, ?_⟩ hψ
  rw [dotProduct_single]
  exact mul_inv_cancel₀ ha

end TauCeti
