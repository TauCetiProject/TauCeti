/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.MapDomain
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.HyperplaneSubgroup
public import TauCeti.RepresentationTheory.GroupAlgebra.CharIdempotent

/-!
# Determinant-weighted hyperplane sums

For a finite commutative ring `K`, a row `l : r → K` and a character `ψ : Kˣ →* Oˣ`, the invertible
matrices `s = 1 + v l` fix the hyperplane `{x | l ⬝ᵥ x = 0}` pointwise and form the subgroup
`TauCeti.Matrix.GeneralLinearGroup.hyperplaneFixingSubgroup l` of `GL_r(K)`. The **hyperplane
sum** `TauCeti.hyperplaneSum ψ l` is the element `∑_s ψ(det s)⁻¹ s` of `O[GL_r(K)]`. Its
augmentation `∑_s ψ(det s)⁻¹` vanishes when `l` is unimodular (over a field: nonzero) and `ψ` is
nontrivial.

For finite families `K i`, `l i`, `ψ i`, the hyperplane sums pushed to `O[∏_i GL_r(K i)]` along
`Pi.mulSingle` commute, and `TauCeti.piHyperplaneSum ψ l` is their product. Every element acts on
the averaging idempotent `e_1` by its augmentation, so `piHyperplaneSum ψ l` acts on `e_1` by the
product of the augmentations of the hyperplane sums, and kills `e_1` as soon as one of them
vanishes.

## Main definitions

* `TauCeti.hyperplaneSum ψ l`: the sum `∑_s ψ(det s)⁻¹ s` over the hyperplane-fixing subgroup
  of `l`.
* `TauCeti.piHyperplaneSum ψ l`: the product over `i` of the hyperplane sums of `(ψ i, l i)`,
  pushed to `O[∏_i GL_r(K i)]`.

## Main results

* `TauCeti.augmentation_hyperplaneSum_eq_zero`: the augmentation of a hyperplane sum vanishes for
  a unimodular row and a nontrivial character.
* `TauCeti.augmentation_piHyperplaneSum`: the augmentation of the product is the product of the
  augmentations.
* `TauCeti.piHyperplaneSum_mul_charIdempotent_one_eq_zero`: the product kills `e_1` as soon as one
  row is unimodular with a nontrivial character;
  `TauCeti.piHyperplaneSum_mul_charIdempotent_one_eq_zero_of_ne_zero` is the case of fields and a
  nonzero row.

## Provenance

* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
  Copyright 2026 Anthropic, PBC): the hyperplane sums of
  `New.DescentPair.HyperplaneSumsAnnihilate` in `grh/src/New/OneLift/FalseLifts/BottomOfTower.lean`,
  and the rank-one vanishing `New.Rows.hyperplaneSum_apply_eq_zero_of_rank_one` in
  `grh/src/New/OneLift/FalseLifts/PeriodsOfFalseLifts.lean`, generalised from `GL_1` over fields
  to `GL_r` over finite commutative rings with a unimodular row.
* Ports the approach of @sqrt-of-2,
  [Tau Ceti PR #50619](https://github.com/TauCetiProject/TauCeti/pull/50619).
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
@[simp]
theorem augmentation_hyperplaneSum (ψ : Kˣ →* Oˣ) (l : r → K) :
    augmentation O (GL r K) (hyperplaneSum ψ l) =
      ∑ s : hyperplaneFixingSubgroup l,
        (((ψ (_root_.Matrix.GeneralLinearGroup.det (s : GL r K)))⁻¹ : Oˣ) : O) := by
  simp [hyperplaneSum]

/-- The augmentation of the hyperplane sum of a unimodular row and a nontrivial character
vanishes. -/
theorem augmentation_hyperplaneSum_eq_zero [IsDomain O] {ψ : Kˣ →* Oˣ} {l : r → K}
    (hl : ∃ w : r → K, l ⬝ᵥ w = 1) (hψ : ψ ≠ 1) :
    augmentation O (GL r K) (hyperplaneSum ψ l) = 0 := by
  have hψ' : (Units.coeHom O).comp ψ⁻¹ ≠ 1 := fun h ↦ hψ <| MonoidHom.ext fun a ↦ by
    simpa using congr($h a⁻¹)
  simpa using sum_hom_det_hyperplaneFixingSubgroup_eq_zero hl hψ'

/-- Over a field, the augmentation of the hyperplane sum of a nonzero row and a nontrivial
character vanishes. -/
theorem augmentation_hyperplaneSum_eq_zero_of_ne_zero {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] [IsDomain O] {ψ : Kˣ →* Oˣ} {l : r → K} (hl : l ≠ 0) (hψ : ψ ≠ 1) :
    augmentation O (GL r K) (hyperplaneSum ψ l) = 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hl
  refine augmentation_hyperplaneSum_eq_zero ⟨Pi.single a (l a)⁻¹, ?_⟩ hψ
  rw [dotProduct_single]
  exact mul_inv_cancel₀ ha

end OnePlace

variable {ι O r : Type*} [Fintype ι] [DecidableEq ι] [CommRing O] [Fintype r] [DecidableEq r]
  {K : ι → Type*} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]

omit [Fintype ι] in
/-- The pushed-forward hyperplane sums at distinct places commute. -/
theorem pairwise_commute_mapDomain_hyperplaneSum [∀ i, CommRing (K i)]
    (ψ : ∀ i, (K i)ˣ →* Oˣ) (l : ∀ i, r → K i) (s : Finset ι) :
    (s : Set ι).Pairwise (Function.onFun Commute fun i ↦ mapDomainRingHom O
      (MonoidHom.mulSingle (fun i ↦ GL r (K i)) i) (hyperplaneSum (ψ i) (l i))) := by
  intro i _ j _ hij
  simpa [Function.onFun] using mapDomain_commute_mapDomain
    (Pi.mulSingle_commute (f := fun i ↦ GL r (K i)) hij)
    (hyperplaneSum (ψ i) (l i)) (hyperplaneSum (ψ j) (l j))

/-- The product over `i` of the hyperplane sums of `(ψ i, l i)`, pushed to `O[∏_i GL_r(K i)]`
along `Pi.mulSingle`, where they commute. -/
noncomputable def piHyperplaneSum [∀ i, CommRing (K i)] (ψ : ∀ i, (K i)ˣ →* Oˣ)
    (l : ∀ i, r → K i) : MonoidAlgebra O (∀ i, GL r (K i)) :=
  Finset.univ.noncommProd (fun i ↦ mapDomainRingHom O
      (MonoidHom.mulSingle (fun i ↦ GL r (K i)) i) (hyperplaneSum (ψ i) (l i)))
    (pairwise_commute_mapDomain_hyperplaneSum ψ l _)

/-- The augmentation of `piHyperplaneSum ψ l` is the product of the augmentations of the
hyperplane sums. -/
@[simp]
theorem augmentation_piHyperplaneSum [∀ i, CommRing (K i)] (ψ : ∀ i, (K i)ˣ →* Oˣ)
    (l : ∀ i, r → K i) :
    augmentation O _ (piHyperplaneSum ψ l) =
      ∏ i, augmentation O (GL r (K i)) (hyperplaneSum (ψ i) (l i)) := by
  rw [piHyperplaneSum, Finset.map_noncommProd, Finset.noncommProd_eq_prod]
  exact Finset.prod_congr rfl fun i _ ↦
    RingHom.congr_fun
      (augmentation_comp_mapDomainRingHom O (MonoidHom.mulSingle (fun i ↦ GL r (K i)) i)) _

/-- **Hyperplane sums kill the averaging idempotent.** If the row `l i` is unimodular and the
character `ψ i` is nontrivial, then `piHyperplaneSum ψ l` kills the averaging idempotent `e_1` of
`∏_j GL_r(K j)`. -/
theorem piHyperplaneSum_mul_charIdempotent_one_eq_zero [IsDomain O] [∀ i, CommRing (K i)]
    (ψ : ∀ i, (K i)ˣ →* Oˣ) (l : ∀ i, r → K i) {i : ι}
    (hl : ∃ w : r → K i, l i ⬝ᵥ w = 1) (hψ : ψ i ≠ 1) :
    piHyperplaneSum ψ l * charIdempotent (1 : (∀ j, GL r (K j)) →* Oˣ) = 0 := by
  rw [mul_charIdempotent_one, augmentation_piHyperplaneSum,
    Finset.prod_eq_zero (Finset.mem_univ i) (augmentation_hyperplaneSum_eq_zero hl hψ), zero_smul]

/-- **Hyperplane sums kill the averaging idempotent, over fields.** If the row `l i` is nonzero
and the character `ψ i` is nontrivial, then `piHyperplaneSum ψ l` kills the averaging idempotent
`e_1` of `∏_j GL_r(K j)`. -/
theorem piHyperplaneSum_mul_charIdempotent_one_eq_zero_of_ne_zero [IsDomain O]
    [∀ i, Field (K i)] (ψ : ∀ i, (K i)ˣ →* Oˣ) (l : ∀ i, r → K i) {i : ι} (hl : l i ≠ 0)
    (hψ : ψ i ≠ 1) :
    piHyperplaneSum ψ l * charIdempotent (1 : (∀ j, GL r (K j)) →* Oˣ) = 0 := by
  rw [mul_charIdempotent_one, augmentation_piHyperplaneSum, Finset.prod_eq_zero
    (Finset.mem_univ i) (augmentation_hyperplaneSum_eq_zero_of_ne_zero hl hψ), zero_smul]

end TauCeti
